module

public import DegreeSequencesTriangleFree.Attach
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

variable {A : Type*} [Fintype A] {b t : ℕ}
variable (G : SimpleGraph A) [DecidableRel G.Adj] (e : Fin b ⊕ Fin t ≃ A)

abbrev lowPart := G.comap (fun i : Fin b ↦ e (.inl i))
abbrev highPart := G.comap (fun i : Fin t ↦ e (.inr i))

open scoped Classical in
theorem degree_partition (x : A) :
    G.degree x = tally (fun i : Fin b ↦ G.Adj x (e (.inl i))) +
      tally (fun j : Fin t ↦ G.Adj x (e (.inr j))) := by
  rw [degree_tally, ← tally_equiv e (fun u ↦ G.Adj x (e u)) _ (fun _ ↦ Iff.rfl), tally_sum]

open scoped Classical in
theorem cut_identity :
    (∑ j : Fin t, G.degree (e (.inr j))) + 2*(lowPart G e).edgeFinset.card =
    (∑ i : Fin b, G.degree (e (.inl i))) + 2*(highPart G e).edgeFinset.card := by
  classical
  let C := ∑ i : Fin b, tally (fun j : Fin t ↦ G.Adj (e (.inl i)) (e (.inr j)))
  have low (i : Fin b) : G.degree (e (.inl i)) =
      (lowPart G e).degree i + tally (fun j : Fin t ↦ G.Adj (e (.inl i)) (e (.inr j))) := by
    rw [degree_partition G e, degree_tally]
    exact congrArg₂ (· + ·) (tally_congr fun _ ↦ Iff.rfl) rfl
  have high (j : Fin t) : G.degree (e (.inr j)) =
      tally (fun i : Fin b ↦ G.Adj (e (.inl i)) (e (.inr j))) + (highPart G e).degree j := by
    rw [degree_partition G e, degree_tally]
    exact congrArg₂ (· + ·) (tally_congr fun _ ↦ G.adj_comm _ _) (tally_congr fun _ ↦ Iff.rfl)
  have swap : (∑ j : Fin t, tally (fun i : Fin b ↦ G.Adj (e (.inl i)) (e (.inr j)))) = C := by
    unfold C tally; rw [sum_comm]
  simp only [low, high, sum_add_distrib, sum_degrees_eq_twice_card_edges, swap]
  dsimp [C]; omega

omit [Fintype A] [DecidableRel G.Adj] in
theorem high_free (h : G.CliqueFree 3) : (highPart G e).CliqueFree 3 := by
  let f : Fin t ↪ A := ⟨fun i ↦ e (.inr i), e.injective.comp Sum.inr_injective⟩
  exact h.comap ⟨(SimpleGraph.Embedding.comap f G).toCopy⟩

open scoped Classical in
theorem extremal_halves (h : G.CliqueFree 3)
    (tight : (∑ j : Fin t, G.degree (e (.inr j))) =
      (∑ i : Fin b, G.degree (e (.inl i))) + 2*(t^2/4)) :
    lowPart G e = ⊥ ∧ Nonempty (highPart G e ≃g turanGraph t 2) := by
  classical
  have hcf := high_free G e h
  have bound := hcf.card_edgeFinset_le
  rw [Fintype.card_fin, turanNumber_two] at bound
  have bal := cut_identity G e
  rw [tight] at bal
  have hi : (highPart G e).edgeFinset.card = t^2/4 := by omega
  constructor
  · exact (lowPart G e).edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
  · have m : (highPart G e).IsTuranMaximal 2 := ⟨hcf, by
      intro J _ hJ
      have hj := hJ.card_edgeFinset_le
      simpa [hi, turanNumber_two] using hj⟩
    exact (congrArg (fun k ↦ Nonempty (highPart G e ≃g turanGraph k 2)) (Fintype.card_fin t)).mp m.nonempty_iso_turanGraph

end DegreeSequencesTriangleFree
