module

public import DegreeSequencesTriangleFree.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

variable {A B : Type*} [Fintype A] [Fintype B]

def tally (p : A → Prop) [DecidablePred p] : ℕ :=
  ∑ a, if p a then 1 else 0

theorem tally_eq_card (p : A → Prop) [DecidablePred p] :
    tally p = (univ.filter p).card := by simp [tally]

theorem tally_congr {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q x) : tally p = tally q := by simp [funext (fun x ↦ propext (h x))]

theorem tally_prod (p : A × B → Prop) [DecidablePred p] :
    tally p = ∑ a, tally (fun b ↦ p (a,b)) := by
  unfold tally
  exact Fintype.sum_prod_type _

theorem tally_equiv (e : A ≃ B) (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (e x)) : tally p = tally q :=
  Fintype.sum_equiv e _ _ (fun x ↦ by simp [h x])

theorem degree_tally (G : SimpleGraph A) [DecidableRel G.Adj] (x : A) :
    G.degree x = tally (G.Adj x) := by
  classical
  rw [tally_eq_card, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext; simp

theorem count_degree (G : SimpleGraph A) [DecidableRel G.Adj] (k : ℕ) :
    (G.degreeSequence).count k = tally (fun a ↦ G.degree a = k) := by
  classical
  rw [tally_eq_card, degreeSequence, ← Multiset.coe_count, Multiset.sort_eq,
    Multiset.count_map]
  simp [← Finset.filter_val, eq_comm]

theorem multiplicity_of_tally (G : SimpleGraph A) [DecidableRel G.Adj] {m : ℕ}
    (hp : 0 < m) (bound : ∀ k, tally (fun a ↦ G.degree a = k) ≤ m)
    (witness : ∃ k, tally (fun a ↦ G.degree a = k) = m) : G.degreeSequenceMultiplicity = m := by
  obtain ⟨k,hk⟩ := witness
  rw [← count_degree] at hk
  have hmem : k ∈ G.degreeSequence := List.count_pos_iff.mp (hk ▸ hp)
  have hh : (G.degreeSequence.map (fun d ↦ G.degreeSequence.count d)).max? = some m :=
    List.max?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨k,hmem,hk⟩, by
      intro b hb; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simpa only [count_degree] using bound j⟩
  simp [degreeSequenceMultiplicity, hh]

theorem degreeSeq_iso {G : SimpleGraph A} {H : SimpleGraph B}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.degreeSequence = H.degreeSequence := by
  unfold degreeSequence
  congr 1
  ext k
  simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  rw [← tally_eq_card, ← tally_eq_card]
  exact tally_equiv e.toEquiv _ _ fun x ↦ by change k = G.degree x ↔ k = H.degree (e x); rw [e.degree_eq]

theorem multiplicity_iso {G : SimpleGraph A} {H : SimpleGraph B}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.degreeSequenceMultiplicity = H.degreeSequenceMultiplicity := by
  simp only [degreeSequenceMultiplicity, degreeSeq_iso e]

end DegreeSequencesTriangleFree
