module

public import DegreeSequencesTriangleFree.Counts
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.GetD

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

variable {A : Type*} [Fintype A] (G : SimpleGraph A) [DecidableRel G.Adj]

noncomputable def rankVertices : Fin (Fintype.card A) ≃ A :=
  let e := (Fintype.equivFin A).symm
  (Tuple.sort ((fun x ↦ G.degree x) ∘ e)).trans e

theorem rank_mono : Monotone ((fun x ↦ G.degree x) ∘ rankVertices G) :=
  Tuple.monotone_sort ((fun x ↦ G.degree x) ∘ (Fintype.equivFin A).symm)

theorem sorted_ranks : G.degreeSequence = List.ofFn ((fun x ↦ G.degree x) ∘ rankVertices G) := by
  unfold degreeSequence
  have hh : (univ.val.map (fun x : A ↦ G.degree x)) = (List.ofFn ((fun x ↦ G.degree x) ∘ rankVertices G) : Multiset ℕ) := by
    rw [← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [hh, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (rank_mono G).sortedLE_ofFn.pairwise

noncomputable def degreeAt (k : ℕ) : ℕ := G.degreeSequence.getD k 0

theorem degree_at_rank (i : ℕ) (hi : i < Fintype.card A) :
    degreeAt G i = G.degree (rankVertices G ⟨i,hi⟩) := by
  rw [degreeAt, sorted_ranks, List.getD_eq_getElem _ _ (by simpa)]
  simp

theorem tally_le_mult (k : ℕ) :
    tally (fun a ↦ G.degree a = k) ≤ G.degreeSequenceMultiplicity := by
  rw [← count_degree]
  by_cases h : k ∈ G.degreeSequence
  · exact List.le_max?_getD_of_mem (List.mem_map.mpr ⟨k,h,rfl⟩)
  · simp [List.count_eq_zero_of_not_mem h]

theorem mult_le_card : G.degreeSequenceMultiplicity ≤ Fintype.card A := by
  let l := G.degreeSequence
  let f := l.map fun d ↦ l.count d
  change f.max?.getD 0 ≤ _
  cases h : f.max? with
  | none => simp
  | some k =>
    obtain ⟨d,_,he⟩ := List.mem_map.mp (show k ∈ f from List.max?_mem h)
    have hh : l.length = Fintype.card A := by simp [l, sorted_ranks]
    simpa [← he, ← hh] using (List.count_le_length (a := d) (l := l))

theorem degreeAt_mono {i j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card A) :
    degreeAt G i ≤ degreeAt G j := by
  rw [degree_at_rank _ i (by omega), degree_at_rank _ j hj]
  exact rank_mono G (show (⟨i, by omega⟩ : Fin _) ≤ ⟨j,hj⟩ from hij)

theorem rank_step (hm : G.degreeSequenceMultiplicity = 2) (k : ℕ) (hk : k+2 < Fintype.card A) :
    degreeAt G k + 1 ≤ degreeAt G (k+2) := by
  classical
  by_contra! bad
  have hmid := degreeAt_mono G (show k ≤ k+1 by omega) (by omega : k+1 < Fintype.card A)
  have hlst := degreeAt_mono G (show k+1 ≤ k+2 by omega) hk
  let a : Fin (Fintype.card A) := ⟨k,by omega⟩
  let b : Fin (Fintype.card A) := ⟨k+1,by omega⟩
  let c : Fin (Fintype.card A) := ⟨k+2,hk⟩
  let e := rankVertices G
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  let S := univ.filter fun x ↦ G.degree x = degreeAt G k
  have sub : {e a,e b,e c} ⊆ S := by
    have hh (i : Fin (Fintype.card A)) : G.degree (e i) = degreeAt G i := (degree_at_rank G _ i.isLt).symm
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [S, hh, a,b,c, show degreeAt G (k+1) = degreeAt G k by omega,
      show degreeAt G (k+2) = degreeAt G k by omega]
  have hc : ({e a,e b,e c} : Finset A).card = 3 := by simp [hab,hac,hbc]
  have bound := tally_le_mult G (degreeAt G k)
  rw [tally_eq_card, hm] at bound
  have hh := card_le_card sub
  change S.card ≤ 2 at bound
  omega

end DegreeSequencesTriangleFree
