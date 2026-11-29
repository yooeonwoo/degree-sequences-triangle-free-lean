module

public import DegreeSequencesTriangleFree.Attach
public import DegreeSequencesTriangleFree.Profile

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

variable {A : Type*} [Fintype A] {n s : ℕ} (hs : s < n) (w : A → ℕ)
variable (e : (Σ a, Fin (w a)) ≃ Fin s)

def slot (t : Σ a, Fin (w a)) : Block n := (4, (e t).castLE hs.le)

def ports (a : A) (b : Block n) : Prop := ∃ j : Fin (w a), slot hs w e ⟨a,j⟩ = b

omit [Fintype A] in
theorem slot_inj : Function.Injective (slot hs w e) := by
  intro x y h
  apply e.injective
  exact Fin.ext (congrArg (fun b : Block n ↦ b.2.val) h)

theorem ports_owner {x y b} (hx : ports hs w e x b) (hy : ports hs w e y b) : x = y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact congrArg Sigma.fst (slot_inj hs w e (hi.trans hj.symm))

omit [Fintype A] in
theorem ports_indep {x b c} (hb : ports hs w e x b) (hc : ports hs w e x c) :
    ¬ (gadget n).Adj b c := by
  obtain ⟨i,rfl⟩ := hb
  obtain ⟨j,rfl⟩ := hc
  simp [gadget, forward, slot]

open scoped Classical in
theorem ports_width (a : A) : tally (ports hs w e a) = w a := by
  classical
  rw [tally_eq_card]
  have h : univ.filter (ports hs w e a) = univ.image (fun j : Fin (w a) ↦ slot hs w e ⟨a,j⟩) := by
    ext b; simp [ports]
  rw [h, card_image_of_injective]
  · simp
  · intro i j hij
    simpa using slot_inj hs w e hij

open scoped Classical in
theorem ports_used (b : Block n) :
    tally (fun a ↦ ports hs w e a b) = if b.1 = 4 ∧ b.2.val < s then 1 else 0 := by
  classical
  split_ifs with h
  · let t := e.symm ⟨b.2.val,h.2⟩
    have ht : slot hs w e t = b := by
      apply Prod.ext h.1.symm
      apply Fin.ext; simp [slot,t]
    have howner : ports hs w e t.1 b := ⟨t.2,ht⟩
    rw [tally_congr (q := fun a ↦ a = t.1)
      (fun a ↦ ⟨fun ha ↦ ports_owner hs w e ha howner, fun hh ↦ hh ▸ howner⟩)]
    simp [tally]
  · rw [tally_congr (q := fun _ ↦ False) (fun a ↦ ⟨?_,False.elim⟩), tally_false]
    rintro ⟨j,rfl⟩
    exact h ⟨rfl, (e ⟨a,j⟩).isLt⟩

end DegreeSequencesTriangleFree
