module

public import DegreeSequencesTriangleFree.Gadget

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

variable {A B : Type*}

def attachGraph (G : SimpleGraph A) (J : SimpleGraph B) (p : A → B → Prop) :
    SimpleGraph (A ⊕ B) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => J.Adj x y
    | .inl x, .inr y | .inr y, .inl x => p x y
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> first | exact G.adj_symm | exact J.adj_symm | exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> first | exact G.loopless.irrefl _ | exact J.loopless.irrefl _⟩

def leftEmbedding (G : SimpleGraph A) (J : SimpleGraph B) (p : A → B → Prop) :
    G ↪g attachGraph G J p where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

theorem tally_sum [Fintype A] [Fintype B] (p : A ⊕ B → Prop) [DecidablePred p] :
    tally p = tally (fun x ↦ p (.inl x)) + tally (fun y ↦ p (.inr y)) := by
  exact Fintype.sum_sum_type _

section
variable [Fintype A] [Fintype B] (G : SimpleGraph A) (J : SimpleGraph B)
variable (p : A → B → Prop) [DecidableRel G.Adj] [DecidableRel J.Adj]
variable [DecidableRel (attachGraph G J p).Adj]

omit [DecidableRel J.Adj] in
open scoped Classical in
theorem attach_left_degree (x : A) :
    (attachGraph G J p).degree (.inl x) = G.degree x + tally (p x) := by
  rw [degree_tally, tally_sum, degree_tally]
  exact congrArg₂ (· + ·) (tally_congr fun _ ↦ Iff.rfl) (tally_congr fun _ ↦ Iff.rfl)

omit [DecidableRel G.Adj] in
open scoped Classical in
theorem attach_right_degree (y : B) :
    (attachGraph G J p).degree (.inr y) = tally (fun x ↦ p x y) + J.degree y := by
  rw [degree_tally, tally_sum, degree_tally]
  exact congrArg₂ (· + ·) (tally_congr fun _ ↦ Iff.rfl) (tally_congr fun _ ↦ Iff.rfl)

end

theorem noTriangle {G : SimpleGraph A} :
    G.CliqueFree 3 ↔ ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False := by
  classical
  constructor
  · intro h x y z a b c
    exact h _ (is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  · intro h S hS
    obtain ⟨x,y,z,a,b,c,_⟩ := is3Clique_iff.mp hS
    exact h x y z a b c

theorem bipartite_triangleFree {G : SimpleGraph A} (h : G.IsBipartite) : G.CliqueFree 3 := by
  obtain ⟨c⟩ := h
  apply noTriangle.mpr
  intro x y z hxy hxz hyz
  have := c.valid hxy
  have := c.valid hxz
  have := c.valid hyz
  omega

theorem attach_free {G : SimpleGraph A} {J : SimpleGraph B} {p : A → B → Prop}
    (hG : G.CliqueFree 3) (hJ : J.CliqueFree 3)
    (hu : ∀ {a a' b}, p a b → p a' b → a = a')
    (hi : ∀ {a b b'}, p a b → p a b' → ¬ J.Adj b b') : (attachGraph G J p).CliqueFree 3 := by
  apply noTriangle.mpr
  intro x y z
  cases x <;> cases y <;> cases z <;> simp only [attachGraph] <;> intro h₁ h₂ h₃
  all_goals first
    | exact noTriangle.mp hG _ _ _ h₁ h₂ h₃
    | exact noTriangle.mp hJ _ _ _ h₁ h₂ h₃
    | exact hi h₁ h₂ h₃
    | exact hi h₁ h₃ h₂
    | exact hi h₂ h₃ h₁
    | exact h₁.ne (hu h₂ h₃)
    | exact h₂.ne (hu h₁ h₃)
    | exact h₃.ne (hu h₁ h₂)

def complementIso {G : SimpleGraph A} {J : SimpleGraph B} {C : Type*} {F : SimpleGraph C}
    (e : F ≃g G) (p : A → B → Prop) :
    J ≃g (attachGraph G J p).induce (Set.range ((leftEmbedding G J p).comp e.toEmbedding))ᶜ := by
  let i := (leftEmbedding G J p).comp e.toEmbedding
  have h : ∀ b : B, Sum.inr b ∈ (Set.range i)ᶜ := fun b ⟨a,hb⟩ ↦ by change Sum.inl (e a) = Sum.inr b at hb; contradiction
  refine { toFun := fun b ↦ ⟨Sum.inr b,h b⟩
           invFun := ?_
           left_inv := ?_
           right_inv := ?_
           map_rel_iff' := Iff.rfl }
  · rintro ⟨v,hv⟩
    cases v with
    | inl a => exact False.elim (hv ⟨e.symm a, by change Sum.inl (e (e.symm a)) = _; simp⟩)
    | inr b => exact b
  · intro b; rfl
  · rintro ⟨a|b,hab⟩
    · exact False.elim (hab ⟨e.symm a, by change Sum.inl (e (e.symm a)) = _; simp⟩)
    · rfl

end DegreeSequencesTriangleFree
