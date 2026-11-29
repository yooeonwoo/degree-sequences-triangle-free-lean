module

public import DegreeSequencesTriangleFree.Ports

@[expose] public section

namespace SimpleGraph

open DegreeSequencesTriangleFree Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem theorem2 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h : G.CliqueFree 3) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  classical
  let m := Fintype.card α
  let A := ULift (Fin m)
  let f : α ≃ A := (Fintype.equivFin α).trans Equiv.ulift.symm
  let K := G.map f
  let e : G ≃g K := Iso.map f G
  let d (a : A) := m + a.down.val
  let w (a : A) := d a - K.degree a
  let s := Fintype.card (Σ a, Fin (w a))
  let n := s + 2*m + 1
  have hs : s < n := by dsimp [n]; omega
  let t := Fintype.equivFin (Σ a, Fin (w a))
  let p := ports hs w t
  let H := attachGraph K (gadget n) p
  letI localDec : DecidableRel H.Adj := Classical.decRel _
  refine ⟨_, inferInstance, H, inferInstance, (leftEmbedding _ _ _).comp e.toEmbedding,
    attach_free (h.comap ⟨e.symm.toCopy⟩) (bipartite_triangleFree (gadget_bipartite n))
      (ports_owner hs w t) (ports_indep hs w t), ?_⟩
  have left (a : A) : H.degree (.inl a) = d a := by
    have ha : K.degree a < m := by simpa [A] using K.degree_lt_card_verts a
    rw [attach_left_degree, ports_width]
    dsimp [w,d]; omega
  have right (b : Block n) : H.degree (.inr b) = profile n s b := by
    rcases b with ⟨i,j⟩
    rw [attach_right_degree, ports_used, gadget_degree, Nat.add_comm]
    rfl
  have counts (k : ℕ) : tally (fun x ↦ H.degree x = k) =
      tally (fun a ↦ d a = k) + tally (fun b ↦ profile n s b = k) := by
    rw [tally_sum]
    exact congrArg₂ (· + ·) (tally_congr fun a ↦ by rw [left]) (tally_congr fun b ↦ by rw [right])
  have small (a : A) : d a ≤ n := by
    have := a.down.isLt; dsimp [d,n]; omega
  have inj : Function.Injective d := by
    intro a b hh
    apply ULift.ext
    exact Fin.ext (Nat.add_left_cancel hh)
  apply multiplicity_of_tally _ (by decide)
  · intro k
    rw [counts]
    by_cases hk : k ≤ n
    · rw [tally_congr (q := fun _ ↦ False) (fun (b : Block n) ↦ by have := profile_min (s := s) b; simp; omega),
        tally_false, add_zero, tally_eq_card]
      have hh : (univ.filter (fun a ↦ d a = k)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        exact inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      omega
    · rw [tally_congr (q := fun _ ↦ False) (fun a ↦ by have := small a; simp; omega), tally_false,
        zero_add]
      exact profile_bound hs k
  · refine ⟨n+1,?_⟩
    rw [counts, profile_witness hs, tally_congr (q := fun _ ↦ False)
      (fun a ↦ by have := small a; simp; omega), tally_false]

end SimpleGraph
