import OMAStatements.S_mo_313194
import Mathlib

/-!
# Proof of MO 313194 (`mo-313194`)

1. Energy bound: using `|sin u| ≤ |u|`, we get
   `energy (step k p) = sin(k(y+x))^2 + sin(k(y-x))^2 ≤ k^2(y+x)^2 + k^2(y-x)^2 = 2 k^2 energy p`,
   and induction on `n` gives `energy ((step k)^[n] p) ≤ (2 * k^2)^n * energy p`.
2. Period-8 orbit when `1 < 2 * k^2`:
   Let `h x = sin (2 * k * sin (k * x)) - x`. Then `h 0 = 0` and `h'(0) = 2 * k^2 - 1 > 0`,
   so `h ε > 0` for some `ε ∈ (0, 1)`. Meanwhile `h 1 = sin (2 * k * sin k) - 1 ≤ 0`.
   By the intermediate value theorem on `[ε, 1]`, there exists `x ∈ [ε, 1] ⊆ (0, 1]` with
   `sin (2 * k * sin (k * x)) = x`. Letting `y = sin (k * x)` (which is nonzero since `x > 0`),
   direct computation shows the orbit of `(x, 0)` under `step k` is
   `(x, 0) ↦ (y, -y) ↦ (0, -x) ↦ (-y, -y) ↦ (-x, 0) ↦ (-y, y) ↦ (0, x) ↦ (y, y) ↦ (x, 0)`,
   all 8 points distinct, so `Function.minimalPeriod (step k) (x, 0) = 8`.
-/

namespace OMAP_mo_313194

open OMA.S_mo_313194

private lemma energy_step_le (k : ℝ) (p : ℝ × ℝ) :
    energy (step k p) ≤ 2 * k ^ 2 * energy p := by
  unfold energy step
  have h1 : Real.sin (k * (p.2 + p.1)) ^ 2 ≤ (k * (p.2 + p.1)) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (k * (p.2 + p.1))]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have h2 : Real.sin (k * (p.2 - p.1)) ^ 2 ≤ (k * (p.2 - p.1)) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (k * (p.2 - p.1))]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

private lemma energy_iterate_le (k : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    energy ((step k)^[n] p) ≤ (2 * k ^ 2) ^ n * energy p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    calc energy ((step k)^[n] (step k p))
        ≤ (2 * k ^ 2) ^ n * energy (step k p) := ih (step k p)
      _ ≤ (2 * k ^ 2) ^ n * (2 * k ^ 2 * energy p) := by
          apply mul_le_mul_of_nonneg_left (energy_step_le k p) (by positivity)
      _ = 2 * k ^ 2 * (2 * k ^ 2) ^ n * energy p := by ring

private lemma exists_period8 (k : ℝ) (hk : 1 < 2 * k ^ 2) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ Function.minimalPeriod (step k) (x, 0) = 8 := by
  let h : ℝ → ℝ := fun x => Real.sin (2 * k * Real.sin (k * x)) - x
  have h0 : h 0 = 0 := by simp [h]
  have hderiv : HasDerivAt h (2 * k ^ 2 - 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => k * x) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (k * x)) k 0 := by
      simpa using h1.sin
    have h3 : HasDerivAt (fun x : ℝ => 2 * k * Real.sin (k * x)) (2 * k ^ 2) 0 := by
      have hmul := h2.const_mul (2 * k)
      have heq : 2 * k * k = 2 * k ^ 2 := by ring
      rwa [heq] at hmul
    have h4 : HasDerivAt (fun x : ℝ => Real.sin (2 * k * Real.sin (k * x))) (2 * k ^ 2) 0 := by
      simpa using h3.sin
    exact h4.sub (hasDerivAt_id 0)
  have htend := hderiv.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < t⁻¹ • (h (0 + t) - h 0) :=
    htend.eventually (lt_mem_nhds (by linarith))
  have hlt1 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), t < (1 : ℝ) :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hgt0 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
  rcases (hpos.and (hlt1.and hgt0)).exists with ⟨ε, hεpos, hε1, hε0⟩
  rw [zero_add, h0, sub_zero, smul_eq_mul] at hεpos
  have hε_gt : 0 < h ε := by
    by_contra hle
    push Not at hle
    have : ε⁻¹ * h ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε0.le) hle
    linarith
  have h1_le : h 1 ≤ 0 := by
    dsimp only [h]
    linarith [Real.sin_le_one (2 * k * Real.sin (k * 1))]
  have hcont : ContinuousOn h (Set.Icc ε 1) := by
    have : Continuous h := by
      dsimp only [h]
      fun_prop
    exact this.continuousOn
  have h0mem : (0 : ℝ) ∈ Set.Icc (h 1) (h ε) := ⟨h1_le, hε_gt.le⟩
  rcases intermediate_value_Icc' hε1.le hcont h0mem with ⟨x, ⟨hxε, hx1⟩, hxeq⟩
  have hxpos : 0 < x := lt_of_lt_of_le hε0 hxε
  have hsin2 : Real.sin (2 * k * Real.sin (k * x)) = x := by
    dsimp only [h] at hxeq
    linarith
  set y : ℝ := Real.sin (k * x) with hy_def
  have hyne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hsin2
    simp at hsin2
    linarith
  have hs1 : step k (x, 0) = (y, -y) := by
    unfold step
    simp only [zero_add, zero_sub, mul_neg, Real.sin_neg, hy_def]
  have hs2 : step k (y, -y) = (0, -x) := by
    unfold step
    have h1 : k * (-y + y) = 0 := by ring
    have h2 : k * (-y - y) = -(2 * k * y) := by ring
    rw [h1, h2, Real.sin_zero, Real.sin_neg, hsin2]
  have hs3 : step k (0, -x) = (-y, -y) := by
    unfold step
    have h1 : k * (-x + 0) = -(k * x) := by ring
    have h2 : k * (-x - 0) = -(k * x) := by ring
    rw [h1, h2, Real.sin_neg, hy_def]
  have hs4 : step k (-y, -y) = (-x, 0) := by
    unfold step
    have h1 : k * (-y + -y) = -(2 * k * y) := by ring
    have h2 : k * (-y - -y) = 0 := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_zero, hsin2]
  have hs5 : step k (-x, 0) = (-y, y) := by
    unfold step
    have h1 : k * (0 + -x) = -(k * x) := by ring
    have h2 : k * (0 - -x) = k * x := by ring
    rw [h1, h2, Real.sin_neg, hy_def]
  have hs6 : step k (-y, y) = (0, x) := by
    unfold step
    have h1 : k * (y + -y) = 0 := by ring
    have h2 : k * (y - -y) = 2 * k * y := by ring
    rw [h1, h2, Real.sin_zero, hsin2]
  have hs7 : step k (0, x) = (y, y) := by
    unfold step
    have h1 : k * (x + 0) = k * x := by ring
    have h2 : k * (x - 0) = k * x := by ring
    rw [h1, h2, hy_def]
  have hs8 : step k (y, y) = (x, 0) := by
    unfold step
    have h1 : k * (y + y) = 2 * k * y := by ring
    have h2 : k * (y - y) = 0 := by ring
    rw [h1, h2, Real.sin_zero, hsin2]
  have hper8 : Function.IsPeriodicPt (step k) 8 (x, 0) := by
    change (step k)^[8] (x, 0) = (x, 0)
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  refine ⟨x, hxpos, hx1, ?_⟩
  have hdvd : Function.minimalPeriod (step k) (x, 0) ∣ 8 := hper8.minimalPeriod_dvd
  have hpos_p : 0 < Function.minimalPeriod (step k) (x, 0) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨8, by omega, hper8⟩
  have hle8 : Function.minimalPeriod (step k) (x, 0) ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  have hper_p : (step k)^[Function.minimalPeriod (step k) (x, 0)] (x, 0) = (x, 0) :=
    Function.isPeriodicPt_minimalPeriod (step k) (x, 0)
  set m := Function.minimalPeriod (step k) (x, 0)
  interval_cases m
  · simp only [Function.iterate_one, hs1, Prod.mk.injEq] at hper_p
    exact absurd (by linarith : y = 0) hyne
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, Prod.mk.injEq] at hper_p
    linarith
  · norm_num at hdvd
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, hs3, hs4, Prod.mk.injEq] at hper_p
    linarith
  · norm_num at hdvd
  · norm_num at hdvd
  · norm_num at hdvd
  · rfl

end OMAP_mo_313194

theorem OMA.solution : type_of% @OMA.S_mo_313194.main := fun k =>
  ⟨OMAP_mo_313194.energy_iterate_le k, OMAP_mo_313194.exists_period8 k⟩
