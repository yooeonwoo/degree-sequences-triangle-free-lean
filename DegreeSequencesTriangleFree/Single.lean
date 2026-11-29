module

public import DegreeSequencesTriangleFree.Attach

@[expose] public section

namespace SimpleGraph

open DegreeSequencesTriangleFree

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
lemma lemma4 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h₁ : G.CliqueFree 3) (v : α) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧
      H.degree (i v) = G.degree v + 1 ∧
      (∀ w ≠ v, H.degree (i w) = G.degree w) ∧
      let J := H.induce (Set.compl (Set.range i))
      degreeSequenceMultiplicity J = 3 ∧ J.minDegree ≥ 2 * Fintype.card α := by
  classical
  let A := ULift (Fin (Fintype.card α))
  let f : α ≃ A := (Fintype.equivFin α).trans Equiv.ulift.symm
  let K := G.map f
  let e : G ≃g K := Iso.map f G
  let n := 2 * Fintype.card α + 1
  let J := gadget n
  let z : Block n := (4, ⟨0, by dsimp [n]; omega⟩)
  let p (x : A) (b : Block n) := x = e v ∧ b = z
  let H := attachGraph K J p
  let i := (leftEmbedding K J p).comp e.toEmbedding
  letI localDec : DecidableRel H.Adj := Classical.decRel _
  refine ⟨_, inferInstance, H, inferInstance, i, ?_, ?_, ?_, ?_⟩
  · apply attach_free (h₁.comap ⟨e.symm.toCopy⟩) (bipartite_triangleFree (gadget_bipartite n))
    · intro a b x ha hb; exact ha.1.trans hb.1.symm
    · intro a b c hb hc; exact fun h ↦ h.ne (hb.2.trans hc.2.symm)
  · change H.degree (.inl (e v)) = _
    rw [attach_left_degree, e.degree_eq]
    simp [p, tally]
  · intro w hw
    change H.degree (.inl (e w)) = _
    rw [attach_left_degree, e.degree_eq]
    simp [p, tally, hw]
  · let R := H.induce (Set.compl (Set.range i))
    let g : J ≃g R := complementIso (J := J) e p
    have hn : 0 < n := by dsimp [n]; omega
    change R.degreeSequenceMultiplicity = 3 ∧ 2 * Fintype.card α ≤ R.minDegree
    constructor
    · calc
        R.degreeSequenceMultiplicity = J.degreeSequenceMultiplicity := (multiplicity_iso g).symm
        _ = 3 := gadget_mult hn
    · calc
        2 * Fintype.card α ≤ n + 1 := by dsimp [n]; omega
        _ = J.minDegree := (gadget_min hn).symm
        _ = R.minDegree := g.minDegree_eq

end SimpleGraph
