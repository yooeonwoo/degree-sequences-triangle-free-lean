module

public import DegreeSequencesTriangleFree.Sequence
public import DegreeSequencesTriangleFree.Ranking
public import DegreeSequencesTriangleFree.Extremal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace SimpleGraph

open DegreeSequencesTriangleFree Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem theorem1 (G : SimpleGraph α) (h_conn: G.Connected) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (h₂ : degreeSequenceMultiplicity G = 2) :
    G.IsBipartite ∧ G.minDegree = 1 ∧ HasCompactdegreeSequence G := by
  classical
  let N := Fintype.card α
  have nh : 2 ≤ N := h₂ ▸ mult_le_card G
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp nh
  let b := N/2
  let t := N-b
  have size : b+t = N := by dsimp [b,t]; omega
  let e : Fin b ⊕ Fin t ≃ α := (finSumFinEquiv.trans (finCongr size)).trans (rankVertices G)
  let d := degreeAt G
  have dl (i : Fin b) : G.degree (e (.inl i)) = d i := by
    exact (degree_at_rank G _ (by change i.val < N; have := i.isLt; omega)).symm
  have dr (j : Fin t) : G.degree (e (.inr j)) = d (b+j.val) := by
    exact (degree_at_rank G _ (by change b+j.val < N; have := j.isLt; omega)).symm
  have lo : (∑ i : Fin b, G.degree (e (.inl i))) = slice d 0 b := by
    simp only [dl,slice,zero_add,← Fin.sum_univ_eq_sum_range]
  have hi : (∑ j : Fin t, G.degree (e (.inr j))) = slice d b t := by
    simp only [dr,slice,← Fin.sum_univ_eq_sum_range]
  have ident := cut_identity G e
  rw [lo, hi] at ident
  have cap := (high_free G e h₁).card_edgeFinset_le
  rw [Fintype.card_fin,turanNumber_two] at cap
  have step := rank_step G h₂
  have pos (i) (ih : i < N) : 0 < d i := by
    rw [show d i = _ from degree_at_rank G i ih]
    exact h_conn.preconnected.degree_pos_of_nontrivial _
  have ⟨mod4,tight,compact⟩ := sequence_extremal (N := N) d step
    (fun _ _ ↦ degreeAt_mono G) pos (show slice d b t ≤ slice d 0 b + 2*(t^2/4) by omega)
  have ⟨low,⟨g⟩⟩ := extremal_halves G e h₁ (by rw [lo,hi]; exact tight)
  have ⟨bip,bound⟩ := extend_bipartition G e h₁ low g
  refine ⟨bip,?_,compact⟩
  have hp := h_conn.preconnected.minDegree_pos_of_nontrivial
  let r := (b-1)/2
  have hir : 2*r < b := by dsimp [r,b]; omega
  have hu := bound ⟨2*r,hir⟩
  rw [dl] at hu
  change d (2*r) ≤ (t+1)/2 at hu
  have hl := stride step 0 r (by dsimp [N] at *; omega)
  rw [zero_add] at hl
  change d 0 + r ≤ d (2*r) at hl
  have hmin : G.minDegree ≤ d 0 := by
    rw [show d 0 = _ from degree_at_rank G 0 (by omega)]
    apply minDegree_le_degree
  have ht : (t+1)/2 ≤ r+1 := by dsimp [r,t,b]; omega
  omega

end SimpleGraph
