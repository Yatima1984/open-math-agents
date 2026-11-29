import OMAStatements.S_mo_58014
import Mathlib

/-!
# Proof of MO 58014 (`mo-58014`)

For any finite partial order `P`:
1. Fixing any bijection `e : P ≃ Fin (Fintype.card P)`, the principal-ideal map
   `x ↦ {i | e.symm i ≤ x}` is an order embedding `P ↪o Set (Fin (Fintype.card P))`.
2. For any `k : ℕ`:
   - (`→`) Given an order embedding `f : P ↪o Set (Fin k)`, define `color i x := if i ∈ f x then 1 else 2`
     (using classical decidability). Then `¬ x ≤ y ↔ ¬ (f x ⊆ f y) ↔ ∃ i, color i x = 1 ∧ color i y = 2`.
   - (`←`) Given `color : Fin k → P → Fin 3` with `¬ x ≤ y ↔ ∃ i, color i x = 1 ∧ color i y = 2`,
     define `f x := {i : Fin k | ∃ z ≤ x, color i z = 1}`. Clearly `x ≤ y → f x ⊆ f y`.
     Conversely, if `¬ x ≤ y`, there is `i` with `color i x = 1` and `color i y = 2`; then `i ∈ f x`,
     and `i ∉ f y` since any `z ≤ y` with `color i z = 1` would give `¬ z ≤ y`, a contradiction.
     Hence `x ≤ y ↔ f x ⊆ f y`, and antisymmetry yields an order embedding `P ↪o Set (Fin k)`.
-/

namespace OMAP_mo_58014

private theorem main_proof : ∀ (P : Type*) [PartialOrder P] [Fintype P],
    Nonempty (P ↪o Set (Fin (Fintype.card P))) ∧ ∀ k : ℕ,
    (Nonempty (P ↪o Set (Fin k)) ↔
      ∃ color : Fin k → P → Fin 3, ∀ x y : P,
        ¬ x ≤ y ↔ ∃ i, color i x = 1 ∧ color i y = 2) := by
  classical
  intro P _ _
  constructor
  · obtain ⟨e⟩ := Fintype.truncEquivFin P
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => {i : Fin (Fintype.card P) | e.symm i ≤ x}) ?_⟩
    intro x y
    constructor
    · intro hxy
      have hx : e x ∈ {i : Fin (Fintype.card P) | e.symm i ≤ x} := by simp
      have hy := hxy hx
      simpa using hy
    · intro hxy i hi
      exact le_trans hi hxy
  · intro k
    constructor
    · rintro ⟨f⟩
      refine ⟨fun i x => if i ∈ f x then 1 else 2, ?_⟩
      intro x y
      rw [← f.le_iff_le]
      change ¬ (f x ⊆ f y) ↔ _
      rw [Set.not_subset]
      constructor
      · rintro ⟨i, hix, hiy⟩
        exact ⟨i, by simp [hix], by simp [hiy]⟩
      · rintro ⟨i, h1, h2⟩
        have hix : i ∈ f x := by
          by_contra h
          simp [h] at h1
        have hiy : i ∉ f y := by
          intro h
          simp [h] at h2
        exact ⟨i, hix, hiy⟩
    · rintro ⟨color, hcol⟩
      refine ⟨OrderEmbedding.ofMapLEIff (fun x => {i : Fin k | ∃ z ≤ x, color i z = 1}) ?_⟩
      intro x y
      constructor
      · intro hsub
        by_contra hnot
        rcases (hcol x y).mp hnot with ⟨i, hix, hiy⟩
        have hmem : i ∈ {j : Fin k | ∃ z ≤ x, color j z = 1} := ⟨x, le_refl x, hix⟩
        rcases hsub hmem with ⟨z, hzy, hiz⟩
        exact (hcol z y).mpr ⟨i, hiz, hiy⟩ hzy
      · intro hxy i ⟨z, hzx, hiz⟩
        exact ⟨z, le_trans hzx hxy, hiz⟩

end OMAP_mo_58014

theorem OMA.solution : type_of% @OMA.S_mo_58014.main :=
  OMAP_mo_58014.main_proof
