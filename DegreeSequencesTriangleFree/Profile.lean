module

public import DegreeSequencesTriangleFree.Gadget

@[expose] public section

namespace DegreeSequencesTriangleFree

open Finset

def profile (n s : ℕ) (x : Block n) : ℕ :=
  band x.1 * n + x.2.val + 1 + if x.1 = 4 ∧ x.2.val < s then 1 else 0

private theorem one_fiber (n s k : ℕ) (hs : s < n) :
    tally (fun j : Fin n ↦ 2*n + j.val + 1 + (if j.val < s then 1 else 0) = k) ≤
      if 2*n < k ∧ k ≤ 3*n then 2 else 0 := by
  split_ifs with hk
  · let p (j : Fin n) := 2*n + j.val + 1 = k
    let q (j : Fin n) := (2*n+1) + j.val + 1 = k
    calc
      _ ≤ tally p + tally q := by
        unfold tally
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _
        dsimp [p,q]
        split_ifs <;> omega
      _ ≤ 2 := by
        dsimp [p,q]
        rw [tally_interval, tally_interval]; split_ifs <;> omega
  · rw [tally_congr (q := fun _ ↦ False) (fun j ↦ by simp; split_ifs <;> omega), tally_false]

private theorem profile_count (n s k : ℕ) :
    tally (fun x : Block n ↦ profile n s x = k) =
      (if n < k ∧ k ≤ 2*n then 3 else 0) +
      (if 2*n < k ∧ k ≤ 3*n then 1 else 0) +
      (if 3*n < k ∧ k ≤ 4*n then 3 else 0) +
      tally (fun j : Fin n ↦ 2*n + j.val + 1 + (if j.val < s then 1 else 0) = k) := by
  rw [tally_prod]
  simp only [Fin.sum_univ_succ]
  simp [profile, band, tally_interval, show n+n=2*n by omega, show 2*n+n=3*n by omega,
    show 3*n+n=4*n by omega]
  split_ifs <;> omega

theorem profile_bound {n s : ℕ} (hs : s < n) (k : ℕ) :
    tally (fun x : Block n ↦ profile n s x = k) ≤ 3 := by
  have := one_fiber n s k hs
  rw [profile_count]
  split_ifs at * <;> omega

theorem profile_witness {n s : ℕ} (hs : s < n) :
    tally (fun x : Block n ↦ profile n s x = n+1) = 3 := by
  have := one_fiber n s (n+1) hs
  rw [profile_count]
  split_ifs at * <;> omega

theorem profile_min {n s : ℕ} (x : Block n) : n < profile n s x := by
  unfold profile band
  split_ifs <;> omega

end DegreeSequencesTriangleFree
