module

public import DegreeSequencesTriangleFree.Counts
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

abbrev Block (n : ℕ) := Fin 8 × Fin n

def forward {n : ℕ} (x y : Block n) : Prop :=
  x.1.val < 4 ∧ 4 ≤ y.1.val ∧
    (if x.1.val + 4 = y.1.val then n ≤ x.2.val + y.2.val + 1
     else 2 ≤ x.1.val ∨ y.1.val = 7)

def gadget (n : ℕ) : SimpleGraph (Block n) where
  Adj x y := forward x y ∨ forward y x
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun x h ↦ by unfold forward at h; omega⟩

instance (n : ℕ) : DecidableRel (gadget n).Adj :=
  fun _ _ ↦ by unfold gadget forward; infer_instance

def band (i : Fin 8) : ℕ :=
  if i = 0 ∨ i = 1 ∨ i = 6 then 1 else if i = 4 ∨ i = 5 then 2 else 3

theorem gadget_bipartite (n : ℕ) : (gadget n).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ if x.1.val < 4 then (0 : Fin 2) else 1) ?_⟩
  intro x y h
  change forward x y ∨ forward y x at h
  unfold forward at h
  split_ifs <;> omega

theorem tally_threshold {n : ℕ} (j : Fin n) :
    tally (fun k : Fin n ↦ n ≤ j.val + k.val + 1) = j.val + 1 := by
  rw [tally_eq_card]
  have hs : univ.filter (fun k : Fin n ↦ n ≤ j.val + k.val + 1) = Ici j.rev := by
    ext k; simp [Fin.le_def, Fin.val_rev]; omega
  rw [hs, Fin.card_Ici, Fin.val_rev]
  omega

@[simp] theorem tally_true {A : Type*} [Fintype A] : tally (fun _ : A ↦ True) = Fintype.card A := by
  simp [tally]

@[simp] theorem tally_false {A : Type*} [Fintype A] : tally (fun _ : A ↦ False) = 0 := by
  simp [tally]

theorem gadget_degree {n : ℕ} (i : Fin 8) (j : Fin n) :
    (gadget n).degree (i,j) = band i * n + j.val + 1 := by
  rw [degree_tally, tally_prod]
  have hr : tally (fun k : Fin n ↦ n ≤ k.val + j.val + 1) = j.val + 1 := by
    simpa only [Nat.add_comm _ j.val] using tally_threshold j
  fin_cases i <;> simp [Fin.sum_univ_succ, gadget, forward, band, tally_threshold, hr] <;> omega

theorem tally_interval {n : ℕ} (c k : ℕ) :
    tally (fun j : Fin n ↦ c + j.val + 1 = k) = if c < k ∧ k ≤ c+n then 1 else 0 := by
  split_ifs with h
  · let x : Fin n := ⟨k - c - 1, by omega⟩
    rw [tally_congr (q := fun j ↦ j = x) (fun j ↦ by simp [Fin.ext_iff, x]; omega)]
    simp [tally]
  · rw [tally_congr (q := fun _ ↦ False) (fun j ↦ by simp; omega), tally_false]

theorem gadget_tally (n k : ℕ) :
    tally (fun x : Block n ↦ (gadget n).degree x = k) =
      (if n < k ∧ k ≤ 2*n then 3 else 0) +
      (if 2*n < k ∧ k ≤ 3*n then 2 else 0) +
      (if 3*n < k ∧ k ≤ 4*n then 3 else 0) := by
  rw [tally_prod]
  simp only [gadget_degree, tally_interval]
  simp only [Fin.sum_univ_succ]
  simp [band, show 2*n+n=3*n by omega, show 3*n+n=4*n by omega,
    show n+n=2*n by omega]; split_ifs <;> omega

theorem gadget_min {n : ℕ} (hn : 0 < n) : (gadget n).minDegree = n+1 := by
  let j : Fin n := ⟨0, hn⟩
  have : Nonempty (Block n) := ⟨(0,j)⟩
  apply le_antisymm
  · simpa [gadget_degree, band, j] using (gadget n).minDegree_le_degree (0,j)
  · apply (gadget n).le_minDegree_of_forall_le_degree
    rintro ⟨i,k⟩
    rw [gadget_degree]
    simp only [band]; split_ifs <;> omega

theorem gadget_mult {n : ℕ} (hn : 0 < n) : (gadget n).degreeSequenceMultiplicity = 3 := by
  apply multiplicity_of_tally _ (by decide)
  · intro k; rw [gadget_tally]; split_ifs <;> omega
  · refine ⟨n+1, ?_⟩; rw [gadget_tally]; split_ifs <;> omega

end DegreeSequencesTriangleFree

namespace SimpleGraph

open DegreeSequencesTriangleFree

lemma lemma3 (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph (Fin (8 * n))) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.minDegree = n + 1 ∧ degreeSequenceMultiplicity G = 3 := by
  classical
  let e := SimpleGraph.Iso.map (finProdFinEquiv : Block n ≃ Fin (8*n)) (gadget n)
  refine ⟨(gadget n).map (finProdFinEquiv : Block n ≃ Fin (8*n)), inferInstance, Colorable.of_hom e.symm.toHom (gadget_bipartite n), ?_, ?_⟩
  · exact e.minDegree_eq.symm.trans (gadget_min hn)
  · exact (multiplicity_iso e).symm.trans (gadget_mult hn)

end SimpleGraph
