import OMAStatements.S_mo_334424
import Mathlib

/-!
# Proof of MO 334424 (`mo-334424`)

1. For any `d, m, X` and `Q, R : Fin m → MvPolynomial (Fin d) ℤ`, setting `t = 0` gives
   `rationalValue Q R x 0 = 0 = (0 : ℤ)` for every `x ∈ base d X`, so `base d X ×ˢ {0} ⊆ hits`.
   Since `(interval X).card = 2 * X + 1`, we obtain `(2 * X + 1)^d ≤ (hits ... X).card`.
2. For `exampleDen d = X 0 ^ 2 + 1`:
   - It is nonconstant, since evaluating at `0` gives `1` and at `fun _ => 1` gives `2`.
   - Over `ℝ`, its value at `x` is `(x 0)^2 + 1 > 0`.
   - When `Q = R = fun _ => exampleDen d`, the quotient `(eval x Q : ℝ) / (eval x R : ℝ)` is `1`
     for every `x : Fin (d + 1) → ℤ`, so `rationalValue ... x t = (t : ℝ)` is always an integer.
     Hence every point of `base (d + 1) X ×ˢ interval X` is a hit, giving cardinality
     `(2 * X + 1)^(d + 1) * (2 * X + 1) = (2 * X + 1)^(d + 2)`.
-/

namespace OMAP_mo_334424

open OMA.S_mo_334424

private lemma card_interval (X : ℕ) : (interval X).card = 2 * X + 1 := by
  unfold interval
  rw [Int.card_Icc]
  omega

private lemma card_base (d X : ℕ) : (base d X).card = (2 * X + 1) ^ d := by
  unfold base
  rw [Fintype.card_piFinset]
  simp [card_interval]

private lemma zero_mem_interval (X : ℕ) : (0 : ℤ) ∈ interval X := by
  unfold interval
  rw [Finset.mem_Icc]
  omega

private lemma part1 (d m X : ℕ) (Q R : Fin m → MvPolynomial (Fin d) ℤ) :
    (2 * X + 1) ^ d ≤ (hits (rationalValue Q R) X).card := by
  classical
  have hsub : base d X ×ˢ ({0} : Finset ℤ) ⊆ hits (rationalValue Q R) X := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    rcases p with ⟨x, t⟩
    rcases hp with ⟨hx, rfl⟩
    unfold hits
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hx, zero_mem_interval X⟩, ⟨0, ?_⟩⟩
    unfold rationalValue
    simp
  calc (2 * X + 1) ^ d = (base d X).card := (card_base d X).symm
    _ = (base d X ×ˢ ({0} : Finset ℤ)).card := by simp
    _ ≤ (hits (rationalValue Q R) X).card := Finset.card_le_card hsub

private lemma part2 (d : ℕ) :
    (∀ c : ℤ, exampleDen d ≠ MvPolynomial.C c) ∧
    (∀ x : Fin (d + 1) → ℝ, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (exampleDen d)) ∧
    ∀ X : ℕ, (hits (rationalValue (fun _ : Fin 1 => exampleDen d)
      (fun _ : Fin 1 => exampleDen d)) X).card = (2 * X + 1) ^ (d + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have h0 : (MvPolynomial.eval (fun _ : Fin (d + 1) => (0 : ℤ))) (exampleDen d) =
        (MvPolynomial.eval (fun _ : Fin (d + 1) => (0 : ℤ))) (MvPolynomial.C c) :=
      congrArg _ hc
    have h1 : (MvPolynomial.eval (fun _ : Fin (d + 1) => (1 : ℤ))) (exampleDen d) =
        (MvPolynomial.eval (fun _ : Fin (d + 1) => (1 : ℤ))) (MvPolynomial.C c) :=
      congrArg _ hc
    simp only [exampleDen, map_add, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
    omega
  · intro x
    unfold exampleDen
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_one,
      MvPolynomial.eval₂_X]
    positivity
  · intro X
    have heq : hits (rationalValue (fun _ : Fin 1 => exampleDen d)
        (fun _ : Fin 1 => exampleDen d)) X = base (d + 1) X ×ˢ interval X := by
      unfold hits
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      refine ⟨p.2, ?_⟩
      unfold rationalValue exampleDen
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, map_add, map_pow, map_one,
        MvPolynomial.eval_X]
      push_cast
      have hne : ((p.1 0 : ℤ) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [heq, Finset.card_product, card_base, card_interval]
    ring

end OMAP_mo_334424

theorem OMA.solution : type_of% @OMA.S_mo_334424.main :=
  ⟨OMAP_mo_334424.part1, OMAP_mo_334424.part2⟩
