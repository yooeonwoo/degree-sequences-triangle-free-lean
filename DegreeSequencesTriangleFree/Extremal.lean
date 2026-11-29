module

public import DegreeSequencesTriangleFree.Cut

@[expose] public section

namespace DegreeSequencesTriangleFree

open SimpleGraph Finset

theorem extend_bipartition {A : Type*} [Fintype A] {b t : ℕ}
    (G : SimpleGraph A) [DecidableRel G.Adj] (e : Fin b ⊕ Fin t ≃ A)
    (h : G.CliqueFree 3) (low : lowPart G e = ⊥) (g : highPart G e ≃g turanGraph t 2) :
    G.IsBipartite ∧ ∀ i : Fin b, G.degree (e (.inl i)) ≤ (t+1)/2 := by
  classical
  let c (j : Fin t) : Fin 2 := ⟨(g j).val % 2, Nat.mod_lt _ (by decide)⟩
  have low_ind (i j : Fin b) : ¬G.Adj (e (.inl i)) (e (.inl j)) := by
    change ¬ (lowPart G e).Adj i j
    rw [low]; simp
  have cross (j k : Fin t) : G.Adj (e (.inr j)) (e (.inr k)) ↔ c j ≠ c k := by
    change (highPart G e).Adj j k ↔ _
    rw [← g.map_adj_iff, turanGraph_adj]
    simp [c,Fin.ext_iff]
  let p (i : Fin b) (j : Fin t) := G.Adj (e (.inl i)) (e (.inr j))
  have same {i j k} (hj : p i j) (hk : p i k) : c j = c k := by
    by_contra ne
    exact noTriangle.mp h _ _ _ hj hk ((cross _ _).mpr ne)
  let l (i : Fin b) : Fin 2 := if hh : ∃ j, p i j then (c hh.choose).rev else 0
  have diff {i j} (hj : p i j) : l i ≠ c j := by
    have hex : ∃ j, p i j := ⟨j,hj⟩
    simp only [l, dite_eq_left hex]
    rw [same hex.choose_spec hj]
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_rev] at this
    omega
  constructor
  · apply Colorable.of_hom (Iso.comap e G).symm.toHom
    refine ⟨Coloring.mk (Sum.elim l c) ?_⟩
    rintro (i|j) (i'|j') ha
    · exact (low_ind i i' ha).elim
    · exact diff ha
    · exact (diff (G.adj_symm ha)).symm
    · exact (cross _ _).mp ha
  · intro i
    rw [degree_partition G e, tally_congr (p := fun j : Fin b ↦ G.Adj (e (.inl i)) (e (.inl j)))
      (q := fun _ ↦ False) (fun j ↦ iff_false_intro (low_ind i j)), tally_false, zero_add,
      tally_eq_card]
    let slot (j : Fin t) : Fin ((t+1)/2) := ⟨(g j).val/2,by have := (g j).isLt; omega⟩
    let S := univ.filter (p i)
    have inj : (S : Set (Fin t)).InjOn slot := by
      intro j hj k hk he
      have colors := congrArg Fin.val (same (mem_filter.mp hj).2 (mem_filter.mp hk).2)
      have halves := congrArg Fin.val he
      dsimp [c] at colors
      dsimp [slot] at halves
      apply g.injective
      apply Fin.ext
      omega
    simpa [S,p] using card_le_card_of_injOn slot (t := univ) (fun _ _ ↦ mem_univ _) inj

end DegreeSequencesTriangleFree
