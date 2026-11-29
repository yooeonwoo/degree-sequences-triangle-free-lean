module

public import DegreeSequencesTriangleFree.Counts

@[expose] public section

namespace DegreeSequencesTriangleFree

open Finset

def slice (d : ℕ → ℕ) (a l : ℕ) := ∑ i ∈ range l, d (a+i)

theorem slice_succ (d : ℕ → ℕ) (a l : ℕ) :
    slice d a (l+1) = slice d a l + d (a+l) := sum_range_succ _ _

theorem slice_head (d : ℕ → ℕ) (a l : ℕ) :
    slice d a (l+1) = slice d (a+1) l + d a := by
  simp only [slice, sum_range_succ' (fun i ↦ d (a+i)) l, add_zero]
  congr 1; apply sum_congr rfl; intro i _; congr 1; omega

theorem stride {d : ℕ → ℕ} {N : ℕ}
    (step : ∀ k, k+2 < N → d k + 1 ≤ d (k+2)) (i r : ℕ) (h : i+2*r < N) :
    d i + r ≤ d (i+2*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show i+2*(r+1) = (i+2*r)+2 by omega] at h ⊢
    have := ih (by omega)
    have := step _ h
    omega

private theorem block_shift {d : ℕ → ℕ} {N l r : ℕ}
    (step : ∀ k, k+2 < N → d k + 1 ≤ d (k+2))
    (size : l+2*r = N) :
    slice d 0 l + l*r ≤ slice d (2*r) l ∧
    (slice d 0 l + l*r = slice d (2*r) l → 0 < r → (2 ≤ l ∨ r = 1) →
      IsCompactSequenceOn d {k | k+2 < N}) := by
  have pt (i) (hi : i ∈ range l) : d i + r ≤ d (2*r+i) := by
    have := stride step i r (by have := mem_range.mp hi; omega)
    rwa [Nat.add_comm i] at this
  have total : (∑ i ∈ range l, (d i + r)) = slice d 0 l + l*r := by
    simp [slice, sum_add_distrib]
  constructor
  · rw [← total]; exact sum_le_sum pt
  · intro eq hr hl k hk
    change k+2 < N at hk
    have span : ∃ a t, a < l ∧ t < r ∧ k = a+2*t := by
      by_cases h₁ : k < l
      · exact ⟨k,0,h₁,hr,by omega⟩
      by_cases h₂ : 2*r ≤ k+2
      · exact ⟨k+2-2*r,r-1,by omega,by omega,by omega⟩
      · exact ⟨k%2,k/2,by omega,by omega,by omega⟩
    obtain ⟨a,t,ha,ht,hk'⟩ := span
    have capped := (sum_eq_sum_iff_of_le pt).mp (total.trans eq) a (mem_range.mpr ha)
    have first := stride step a t (by omega)
    have last := stride step (k+2) (r-t-1) (by omega)
    rw [show k+2+2*(r-t-1) = 2*r+a by omega] at last
    rw [← hk'] at first
    have := step k hk
    omega

theorem sequence_extremal {N : ℕ} (d : ℕ → ℕ)
    (step : ∀ k, k+2 < N → d k + 1 ≤ d (k+2))
    (mono : ∀ i j, i ≤ j → j < N → d i ≤ d j)
    (pos : ∀ i, i < N → 0 < d i)
    (h : slice d (N/2) (N-N/2) ≤ slice d 0 (N/2) + 2*((N-N/2)^2/4)) :
    N%4 ≠ 1 ∧ slice d (N/2) (N-N/2) = slice d 0 (N/2) + 2*((N-N/2)^2/4) ∧
    IsCompactSequenceOn d {k | k+2 < N} := by
  let q := N/4
  have modBound := Nat.mod_lt N (by decide : 0 < 4)
  have heven (k : ℕ) : (2*k)^2/4 = k*k := by rw [show (2*k)^2 = (k*k)*4 by ring]; simp
  have hodd (k : ℕ) : (2*k+1)^2/4 = k*k+k := by
    rw [show (2*k+1)^2 = 1+(k*k+k)*4 by ring, Nat.add_mul_div_right] <;> simp
  have Nq : N = 4*q + N%4 := by dsimp [q]; omega
  rcases (show N%4=0 ∨ N%4=1 ∨ N%4=2 ∨ N%4=3 by omega) with h₀|h₁|h₂|h₃
  · have b : N/2 = 2*q := by omega
    have t : N-N/2 = 2*q := by omega
    refine ⟨by omega, ?_⟩
    rw [t,b,heven] at h ⊢
    have ⟨bound,sat⟩ := block_shift (l := 2*q) (r := q) step (by omega)
    have eq : slice d 0 (2*q) + 2*q*q = slice d (2*q) (2*q) := by nlinarith
    constructor
    · nlinarith
    · by_cases hp : q = 0
      · intro k hk; change k+2 < N at hk; omega
      · exact sat eq (by omega) (Or.inl (by omega))
  · have b : N/2 = 2*q := by omega
    have t : N-N/2 = 2*q+1 := by omega
    rw [t,b,hodd,slice_succ] at h
    have bounds : slice d 0 (2*q) + (2*q)*q ≤ slice d (2*q) (2*q) := by
      unfold slice
      simp only [zero_add]
      have pt (i) (hi : i ∈ range (2*q)) : d i + q ≤ d (2*q+i) := by
        simpa [Nat.add_comm i] using stride step i q (by have := mem_range.mp hi; omega)
      simpa [sum_add_distrib] using sum_le_sum pt
    have up := stride step 0 (2*q) (by omega)
    rw [show 0+2*(2*q) = 2*q+2*q by omega] at up
    have := pos 0 (by omega)
    exfalso; nlinarith
  · have b : N/2 = 2*q+1 := by omega
    have t : N-N/2 = 2*q+1 := by omega
    refine ⟨by omega, ?_⟩
    rw [t,b,hodd, slice_head d (2*q+1), slice_succ d 0, zero_add] at h ⊢
    have ⟨bound,sat⟩ := block_shift (l := 2*q) (r := q+1) step (by omega)
    rw [show 2*(q+1) = 2*q+1+1 by omega] at bound sat
    have := mono (2*q) (2*q+1) (by omega) (by omega)
    constructor
    · nlinarith
    · apply sat _ (by omega) (by omega)
      nlinarith
  · have b : N/2 = 2*q+1 := by omega
    have t : N-N/2 = 2*(q+1) := by omega
    refine ⟨by omega, ?_⟩
    rw [t,b,heven,show 2*(q+1) = (2*q+1)+1 by omega, slice_head d (2*q+1)] at h ⊢
    have ⟨bound,sat⟩ := block_shift (l := 2*q+1) (r := q+1) step (by omega)
    rw [show 2*(q+1) = 2*q+1+1 by omega] at bound sat
    have up := stride step 1 q (by omega)
    rw [Nat.add_comm 1] at up
    have := pos 1 (by omega)
    constructor
    · nlinarith
    · apply sat _ (by omega) (by omega)
      nlinarith

end DegreeSequencesTriangleFree
