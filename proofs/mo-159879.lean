import OMAStatements.S_mo_159879
import Mathlib

/-!
# Proof of MO 159879 (`mo-159879`)

1. Taking `n = 0`, `B = 0`, and `S = ∅`, `B` is positive semidefinite and `coefficient B ∅ = 0`.
2. Taking `n = 2`, `B = !![1, -1; -1, 1]`, and `S = Finset.univ`, `B` is positive semidefinite
   (as `xᵀ B x = (x 0 - x 1)^2 ≥ 0`) while `coefficient B Finset.univ = -2 < 0`.
-/

namespace OMAP_mo_159879

open OMA.S_mo_159879 Matrix

private lemma part1 :
    ¬ ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef →
      ∀ S : Finset (Fin n), coefficient B S ≠ 0 := by
  intro h
  have h0 := h 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) Matrix.PosSemidef.zero ∅
  apply h0
  simp [coefficient]

private lemma part2 :
    ¬ ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef →
      ∀ S : Finset (Fin n), 0 ≤ coefficient B S := by
  intro h
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  have hpsd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    · intro x
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, B, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 0 - x 1)]
  have hnonneg := h 2 B hpsd Finset.univ
  have hval : coefficient B Finset.univ = -2 := by
    unfold coefficient
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun b => (b 0, b 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun b => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      (signVector ![p.1, p.2] ⬝ᵥ (B *ᵥ signVector ![p.1, p.2])) *
        ∏ i : Fin 2, sign (![p.1, p.2] i))]
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, dotProduct, mulVec,
        Fin.sum_univ_two, Fin.prod_univ_two, signVector, sign, B,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    · intro b
      have hb : ![b 0, b 1] = b := by ext i; fin_cases i <;> rfl
      simp [e, hb]
  linarith

end OMAP_mo_159879

theorem OMA.solution : type_of% @OMA.S_mo_159879.main :=
  ⟨OMAP_mo_159879.part1, OMAP_mo_159879.part2⟩
