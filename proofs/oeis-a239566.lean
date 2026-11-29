import OMAStatements.S_oeis_a239566
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
Proof of `oeis-a239566`: for every `n ≥ 2`, all complex roots of
`z ^ n - ∑ i ∈ Finset.range n, z ^ i = 0` other than the positive real `n`-bonacci constant
`nbonacci n` satisfy `‖z‖ < 1`.

Method:
1. Show that `g(x) = ∑ i ∈ range n, (x⁻¹) ^ (i + 1)` is strictly decreasing on `(0, ∞)` with
   `g(1) = n > 1` and `g(2) = 1 - 2⁻ⁿ < 1`, so `c = nbonacci n` is the unique positive real root
   and satisfies `1 < c < 2` and `∑ i ∈ range n, (c⁻¹) ^ (i + 1) = 1`.
2. Factor `z ^ n - ∑ i ∈ range n, z ^ i = (z - c) * Q(z)` where
   `Q(z) = ∑ k ∈ range n, a_k * z ^ k` and `a_k = ∑ m ∈ range (k + 1), (c⁻¹) ^ (m + 1)`.
   For any root `z ≠ c`, `Q(z) = 0`, hence `(1 - z) * Q(z) = 0`, which simplifies to
   `z ^ n = ∑ k ∈ range n, (c⁻¹) ^ (k + 1) * z ^ k`.
3. If `‖z‖ > 1`, the triangle inequality gives `‖z‖ ^ n < (∑ k, (c⁻¹) ^ (k + 1)) * ‖z‖ ^ n = ‖z‖ ^ n`,
   contradiction. If `‖z‖ = 1`, then `(z - 1) * P(z) = 0` gives `z ^ n * (2 - z) = 1`, so
   `‖2 - z‖ = 1`, forcing `z = 1`, which contradicts `P(1) = 1 - n ≠ 0`.
-/

namespace OeisA239566Proof

open Finset

private noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (x⁻¹) ^ (i + 1)

private lemma g_eq_one_iff {n : ℕ} {x : ℝ} (hx : 0 < x) :
    x ^ n = ∑ i ∈ range n, x ^ i ↔ g n x = 1 := by
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx.ne'
  have hmul : x ^ n * g n x = ∑ i ∈ range n, x ^ i := by
    unfold g
    rw [mul_sum]
    have hterm : ∀ i ∈ range n, x ^ n * (x⁻¹) ^ (i + 1) = x ^ (n - 1 - i) := by
      intro i hi
      have hlt : i < n := mem_range.mp hi
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hx.ne'), ← pow_add]
      congr 1; omega
    rw [sum_congr rfl hterm]
    exact sum_range_reflect (fun i => x ^ i) n
  constructor
  · intro h
    apply mul_left_cancel₀ hxn
    rw [hmul, mul_one, h]
  · intro h
    rw [← hmul, h, mul_one]

private lemma g_strictAntiOn (n : ℕ) (hn : 1 ≤ n) :
    StrictAntiOn (g n) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  unfold g
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
  intro i _
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  exact pow_lt_pow_left₀ hinv (inv_nonneg.mpr hy.le) (Nat.succ_ne_zero i)

private lemma g_one (n : ℕ) : g n 1 = (n : ℝ) := by
  simp [g]

private lemma g_two (n : ℕ) : g n 2 = 1 - (2⁻¹ : ℝ) ^ n := by
  unfold g
  have h1 : ∀ i ∈ range n, ((2 : ℝ)⁻¹) ^ (i + 1) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
    intro i _; rw [pow_succ']
  rw [sum_congr rfl h1, ← mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  ring

private lemma nbonacci_spec (n : ℕ) (hn : 2 ≤ n) :
    1 < OMA.S_oeis_a239566.nbonacci n ∧
    OMA.S_oeis_a239566.nbonacci n < 2 ∧
    g n (OMA.S_oeis_a239566.nbonacci n) = 1 := by
  have hcont : ContinuousOn (g n) (Set.Icc (1 : ℝ) 2) := by
    unfold g
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)).pow _
  have h1 : (1 : ℝ) ≤ g n 1 := by
    rw [g_one]; exact_mod_cast (show 1 ≤ n by omega)
  have h2 : g n 2 ≤ 1 := by
    rw [g_two]
    have : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    linarith
  obtain ⟨r, ⟨hr1, hr2⟩, hgr⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h2, h1⟩
  have hr1_lt : 1 < r := by
    rcases eq_or_lt_of_le hr1 with rfl | hlt
    · rw [g_one] at hgr
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · exact hlt
  have hr2_lt : r < 2 := by
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · rw [g_two] at hgr
      have : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
      linarith
    · exact hlt
  have hset : {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ range n, x ^ i} = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxeq⟩
      have hgx : g n x = 1 := (g_eq_one_iff hx).mp hxeq
      exact (g_strictAntiOn n (by omega)).injOn hx (show (0 : ℝ) < r by linarith) (hgx.trans hgr.symm)
    · rintro rfl
      exact ⟨by linarith, (g_eq_one_iff (by linarith)).mpr hgr⟩
  have hnb : OMA.S_oeis_a239566.nbonacci n = r := by
    unfold OMA.S_oeis_a239566.nbonacci
    rw [hset, csSup_singleton]
  rw [hnb]
  exact ⟨hr1_lt, hr2_lt, hgr⟩

private noncomputable def a (c : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), (c⁻¹) ^ (m + 1)

private lemma a_zero (c : ℝ) : a c 0 = c⁻¹ := by
  simp [a]

private lemma a_succ (c : ℝ) (k : ℕ) : a c (k + 1) = a c k + (c⁻¹) ^ (k + 2) := by
  simp [a, sum_range_succ]

private lemma c_mul_a_succ {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    c * a c (k + 1) = 1 + a c k := by
  unfold a
  rw [mul_sum, sum_range_succ', add_comm]
  congr 1
  · simp [mul_inv_cancel₀ hc]
  · apply sum_congr rfl
    intro m _
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma factor_identity {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) (hgc : g n c = 1) (z : ℂ) :
    (z - (c : ℂ)) * (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      z ^ n - ∑ k ∈ range n, z ^ k := by
  have han1 : a c (n - 1) = 1 := by
    unfold a g at *
    rwa [Nat.sub_add_cancel hn]
  have h1 : z * (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      z ^ n + ∑ k ∈ range (n - 1), (a c k : ℂ) * z ^ (k + 1) := by
    rw [mul_sum]
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ]
    rw [add_comm]
    congr 1
    · rw [han1, Complex.ofReal_one, one_mul, ← pow_succ', Nat.sub_add_cancel hn]
    · apply sum_congr rfl
      intro k _; ring
  have h2 : (c : ℂ) * (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      1 + ∑ k ∈ range (n - 1), (1 + (a c k : ℂ)) * z ^ (k + 1) := by
    rw [mul_sum]
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ']
    rw [add_comm]
    congr 1
    · rw [a_zero, pow_zero, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one]
    · apply sum_congr rfl
      intro k _
      rw [← mul_assoc, ← Complex.ofReal_mul, c_mul_a_succ hc k]
      push_cast; rfl
  have h3 : ∑ k ∈ range n, z ^ k = 1 + ∑ k ∈ range (n - 1), z ^ (k + 1) := by
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ']
    simp [add_comm]
  rw [sub_mul, h1, h2, h3]
  have hsub : (∑ k ∈ range (n - 1), (a c k : ℂ) * z ^ (k + 1)) -
      (∑ k ∈ range (n - 1), (1 + (a c k : ℂ)) * z ^ (k + 1)) =
      - ∑ k ∈ range (n - 1), z ^ (k + 1) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _; ring
  linear_combination hsub

private lemma ek_identity {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hgc : g n c = 1) (z : ℂ) :
    (1 - z) * (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      (∑ k ∈ range n, ((c⁻¹ : ℝ) ^ (k + 1) : ℂ) * z ^ k) - z ^ n := by
  have han1 : a c (n - 1) = 1 := by
    unfold a g at *
    rwa [Nat.sub_add_cancel hn]
  have h1 : (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      (c⁻¹ : ℂ) + ∑ k ∈ range (n - 1), (a c (k + 1) : ℂ) * z ^ (k + 1) := by
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ']
    rw [a_zero, pow_zero, mul_one, add_comm]
    push_cast; rfl
  have h2 : z * (∑ k ∈ range n, (a c k : ℂ) * z ^ k) =
      z ^ n + ∑ k ∈ range (n - 1), (a c k : ℂ) * z ^ (k + 1) := by
    rw [mul_sum]
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ]
    rw [add_comm]
    congr 1
    · rw [han1, Complex.ofReal_one, one_mul, ← pow_succ', Nat.sub_add_cancel hn]
    · apply sum_congr rfl
      intro k _; ring
  have h3 : (∑ k ∈ range n, ((c⁻¹ : ℝ) ^ (k + 1) : ℂ) * z ^ k) =
      (c⁻¹ : ℂ) + ∑ k ∈ range (n - 1), ((c⁻¹ : ℝ) ^ (k + 2) : ℂ) * z ^ (k + 1) := by
    have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hsplit, sum_range_succ']
    rw [pow_zero, mul_one, zero_add, pow_one, add_comm]
    push_cast
    rfl
  rw [sub_mul, one_mul, h2, h1, h3]
  have hsub : (∑ k ∈ range (n - 1), (a c (k + 1) : ℂ) * z ^ (k + 1)) -
      (∑ k ∈ range (n - 1), (a c k : ℂ) * z ^ (k + 1)) =
      ∑ k ∈ range (n - 1), ((c⁻¹ : ℝ) ^ (k + 2) : ℂ) * z ^ (k + 1) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [a_succ]
    push_cast
    ring
  linear_combination hsub

private lemma not_norm_eq_one {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hroot : z ^ n - ∑ i ∈ range n, z ^ i = 0) (hnorm : ‖z‖ = 1) : False := by
  have hmul : z ^ n * (2 - z) = 1 := by
    have hgeom : (z - 1) * ∑ i ∈ range n, z ^ i = z ^ n - 1 := by
      simpa [mul_comm] using geom_sum_mul z n
    have h0 : (z - 1) * (z ^ n - ∑ i ∈ range n, z ^ i) = 0 := by rw [hroot, mul_zero]
    rw [mul_sub, hgeom] at h0
    linear_combination -h0
  have h2z : ‖2 - z‖ = 1 := by
    have h1 := congrArg norm hmul
    rw [norm_mul, norm_pow, hnorm, one_pow, one_mul, norm_one] at h1
    exact h1
  have hsq1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (fun t : ℝ => t ^ 2) hnorm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hsq2 : (2 - z.re) ^ 2 + (-z.im) ^ 2 = 1 := by
    have := congrArg (fun t : ℝ => t ^ 2) h2z
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hre : z.re = 1 := by nlinarith
  have him : z.im = 0 := by nlinarith
  have hz1 : z = 1 := Complex.ext hre him
  rw [hz1] at hroot
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hroot
  have hne : (1 : ℂ) - (n : ℂ) ≠ 0 := by
    intro h
    have h1 : (n : ℂ) = 1 := by linear_combination -h
    have h2 : (n : ℕ) = 1 := by exact_mod_cast h1
    omega
  exact hne hroot

end OeisA239566Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a239566.main := by
  open OeisA239566Proof Finset in
  intro n hn z hroot hne
  obtain ⟨hc1, hc2, hgc⟩ := nbonacci_spec n hn
  set c := OMA.S_oeis_a239566.nbonacci n
  have hc_pos : 0 < c := by linarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hnorm1 | hgt1
  · exact not_norm_eq_one hn hroot hnorm1.symm
  · have hQ0 : ∑ k ∈ range n, (a c k : ℂ) * z ^ k = 0 := by
      have hfac := factor_identity (by omega) hc_pos.ne' hgc z
      rw [hroot] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    have hzn : z ^ n = ∑ k ∈ range n, ((c⁻¹ : ℝ) ^ (k + 1) : ℂ) * z ^ k := by
      have hek := ek_identity (by omega) hgc z
      rw [hQ0, mul_zero] at hek
      exact (sub_eq_zero.mp hek.symm).symm
    have hle : ‖z‖ ^ n ≤ ∑ k ∈ range n, (c⁻¹) ^ (k + 1) * ‖z‖ ^ k := by
      calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖∑ k ∈ range n, ((c⁻¹ : ℝ) ^ (k + 1) : ℂ) * z ^ k‖ := by rw [hzn]
        _ ≤ ∑ k ∈ range n, ‖((c⁻¹ : ℝ) ^ (k + 1) : ℂ) * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ range n, (c⁻¹) ^ (k + 1) * ‖z‖ ^ k := by
            apply sum_congr rfl
            intro k _
            rw [norm_mul, norm_pow, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    have hlt : ∑ k ∈ range n, (c⁻¹) ^ (k + 1) * ‖z‖ ^ k <
        ∑ k ∈ range n, (c⁻¹) ^ (k + 1) * ‖z‖ ^ n := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      intro k hk
      have hkn : k < n := mem_range.mp hk
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hgt1 hkn) (pow_pos (inv_pos.mpr hc_pos) _)
    rw [← sum_mul] at hlt
    have hgc' : ∑ k ∈ range n, (c⁻¹) ^ (k + 1) = 1 := hgc
    rw [hgc', one_mul] at hlt
    linarith
