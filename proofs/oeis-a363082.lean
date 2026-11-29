import OMAStatements.S_oeis_a363082
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
Proof of `oeis-a363082`: every `k` satisfying `InA363082 k` (`0 < k`, `¬ Squarefree k`,
`¬ IsPrimePow k`, `k < q k * rad k`) is even and satisfies
`2 * k ≤ unitarySum k + sqfreeDivSum k`.
-/

namespace OeisA363082Proof

open Finset OMA.S_oeis_a363082

private def primes_7_73 : List Nat := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
private def primes_11_149 : List Nat := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
private def primes_13_233 : List Nat := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]
private def primes_47_2791 : List Nat := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791]

-- ============================================================================
-- Section 1: Basic properties of q, rad, D, and Even k
-- ============================================================================

private lemma q_spec {k : ℕ} (hk : 0 < k) :
    (q k).Prime ∧ ¬ q k ∣ k ∧ ∀ p : ℕ, p.Prime → p < q k → p ∣ k := by
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ k := by
    obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (k + 1)
    exact ⟨p, hp, fun hd => by have := Nat.le_of_dvd hk hd; omega⟩
  have hmem : q k ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ k} := Nat.sInf_mem hex
  refine ⟨hmem.1, hmem.2, fun p hp hlt => ?_⟩
  by_contra hndvd
  have hle : q k ≤ p := Nat.sInf_le ⟨hp, hndvd⟩
  omega

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_dvd {k : ℕ} (hk : 0 < k) : rad k ∣ k := by
  rw [← Nat.factorization_le_iff_dvd (rad_pos k).ne' hk.ne']
  unfold rad
  intro p
  by_cases hp : p ∈ k.primeFactors
  · have hrad_fac : (∏ q ∈ k.primeFactors, q).factorization p = 1 := by
      rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single p]
      · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hnot; exact absurd hp hnot
    rw [hrad_fac]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
  · have hrad_fac : (∏ q ∈ k.primeFactors, q).factorization p = 0 := by
      rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hne)]
    omega

private lemma rad_squarefree (k : ℕ) : Squarefree (rad k) := by
  rw [Nat.squarefree_iff_factorization_le_one (rad_pos k).ne']
  unfold rad
  intro p
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  by_cases hp : p ∈ k.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · intro hnot; exact absurd hp hnot
  · rw [Finset.sum_eq_zero]
    · omega
    · intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hne)]

private lemma div_rad_gt_one {k : ℕ} (hk : 0 < k) (hnsq : ¬ Squarefree k) : 1 < k / rad k := by
  have hdvd := rad_dvd hk
  have hmul : k / rad k * rad k = k := Nat.div_mul_cancel hdvd
  have hpos : 0 < k / rad k := Nat.div_pos (Nat.le_of_dvd hk hdvd) (rad_pos k)
  by_contra hle
  have h1 : k / rad k = 1 := by omega
  rw [h1, one_mul] at hmul
  exact hnsq (hmul ▸ rad_squarefree k)

private lemma even_of_inA363082 {k : ℕ} (h : InA363082 k) : Even k := by
  obtain ⟨hk, hnsq, _, hlt⟩ := h
  have hD1 : 1 < k / rad k := div_rad_gt_one hk hnsq
  have hDlt : k / rad k < q k := by
    have hmul : k / rad k * rad k = k := Nat.div_mul_cancel (rad_dvd hk)
    nlinarith [rad_pos k]
  have h2dvd : 2 ∣ k := (q_spec hk).2.2 2 Nat.prime_two (by omega)
  exact even_iff_two_dvd.mpr h2dvd

-- ============================================================================
-- Section 2: Product formulas for unitarySum and sqfreeDivSum
-- ============================================================================

private lemma unitarySum_eq_prod {k : ℕ} (hk : 0 < k) :
    unitarySum k = ∏ p ∈ k.primeFactors, (p ^ k.factorization p + 1) := by
  unfold unitarySum
  rw [Finset.prod_add]
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ k.factorization p) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hprod_dvd : ∏ p ∈ S, p ^ k.factorization p ∣ k := by
      have hpos : 0 < ∏ p ∈ S, p ^ k.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
      rw [← Nat.factorization_le_iff_dvd hpos.ne' hk.ne']
      intro q
      rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)]
      simp only [Finsupp.finset_sum_apply]
      by_cases hqS : q ∈ S
      · rw [Finset.sum_eq_single q]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hqS)).factorization_self, mul_one]
        · intro p hp hpq
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hp)).factorization, Finsupp.single_eq_of_ne (Ne.symm hpq), mul_zero]
        · intro hnot; exact absurd hqS hnot
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro p hp
          have hpq : p ≠ q := fun h => hqS (h ▸ hp)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hp)).factorization, Finsupp.single_eq_of_ne (Ne.symm hpq), mul_zero]
    refine ⟨⟨hprod_dvd, hk.ne'⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hpos_g : 0 < Nat.gcd (∏ p ∈ S, p ^ k.factorization p) (k / ∏ p ∈ S, p ^ k.factorization p) :=
      Nat.gcd_pos_of_pos_left _ (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _)
    let r := (Nat.gcd (∏ p ∈ S, p ^ k.factorization p) (k / ∏ p ∈ S, p ^ k.factorization p)).minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hr1 : r ∣ ∏ p ∈ S, p ^ k.factorization p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hr2 : r ∣ k / ∏ p ∈ S, p ^ k.factorization p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨p, hpS, hrp_dvd⟩ := hrp.prime.exists_mem_finset_dvd hr1
    have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrp (Nat.prime_of_mem_primeFactors (hS hpS))).mp (hrp.dvd_of_dvd_pow hrp_dvd)
    subst hr_eq
    have hfac_div : (k / ∏ p ∈ S, p ^ k.factorization p).factorization r = 0 := by
      rw [Nat.factorization_div hprod_dvd, Finsupp.tsub_apply]
      have hfac_prod : (∏ p ∈ S, p ^ k.factorization p).factorization r = k.factorization r := by
        rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)]
        simp only [Finsupp.finset_sum_apply]
        rw [Finset.sum_eq_single r]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hrp.factorization_self, mul_one]
        · intro p hp hpr
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hp)).factorization, Finsupp.single_eq_of_ne (Ne.symm hpr), mul_zero]
        · intro hnot; exact absurd hpS hnot
      rw [hfac_prod, Nat.sub_self]
    have hpos_div : 0 < k / ∏ p ∈ S, p ^ k.factorization p :=
      Nat.div_pos (Nat.le_of_dvd hk hprod_dvd)
        (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _)
    have hfac_pos : 0 < (k / ∏ p ∈ S, p ^ k.factorization p).factorization r :=
      hrp.factorization_pos_of_dvd hpos_div.ne' hr2
    omega
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_powerset] at hS1 hS2
    ext p
    have hfac := congrArg (fun n => n.factorization p) heq
    have hcalc : ∀ S ⊆ k.primeFactors, (∏ q ∈ S, q ^ k.factorization q).factorization p =
        if p ∈ S then k.factorization p else 0 := by
      intro S hS
      rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero)]
      simp only [Finsupp.finset_sum_apply]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS, Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hpS)).factorization_self, mul_one]
        · intro q hq hqp
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (hS hq)).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
        · intro hnot; exact absurd hpS hnot
      · rw [if_neg hpS, Finset.sum_eq_zero]
        intro q hq
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors (hS hq)).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
    rw [hcalc S1 hS1, hcalc S2 hS2] at hfac
    constructor
    · intro hp1
      rw [if_pos hp1] at hfac
      by_contra hp2
      rw [if_neg hp2] at hfac
      have hpos : 0 < k.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hS1 hp1))
      omega
    · intro hp2
      rw [if_pos hp2] at hfac
      by_contra hp1
      rw [if_neg hp1] at hfac
      have hpos : 0 < k.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hS2 hp2))
      omega
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd_dvd, _⟩, hcop⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hk.ne'), ?_⟩
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod]
    simp only [Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    have hkd : (k / d).factorization p = 0 := by
      by_contra hne
      have hpos_kd : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_kd : p ∣ k / d := (hp_prime.dvd_iff_one_le_factorization hpos_kd.ne').mpr (by omega)
      have hp_gcd : p ∣ Nat.gcd d (k / d) := Nat.dvd_gcd hp_dvd_d hp_dvd_kd
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hp_gcd
      have := Nat.le_of_dvd (by decide) hp_gcd
      have := hp_prime.two_le; omega
    have hsub := congrArg (fun f => f p) (Nat.factorization_div hd_dvd)
    simp only [Finsupp.tsub_apply] at hsub
    have hle : d.factorization p ≤ k.factorization p :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' hk.ne').mpr hd_dvd p
    omega
  · intro S _
    simp

private lemma sqfreeDivSum_eq_prod {k : ℕ} (hk : 0 < k) :
    sqfreeDivSum k = ∏ p ∈ k.primeFactors, (p + 1) := by
  unfold sqfreeDivSum
  rw [Finset.prod_add]
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hprod_dvd : ∏ p ∈ S, p ∣ rad k := Finset.prod_dvd_prod_of_subset S k.primeFactors id hS
    have hsq : Squarefree (∏ p ∈ S, p) := (rad_squarefree k).squarefree_of_dvd hprod_dvd
    exact ⟨⟨dvd_trans hprod_dvd (rad_dvd hk), hk.ne'⟩, hsq⟩
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_powerset] at hS1 hS2
    ext p
    have hfac := congrArg (fun n => n.factorization p) heq
    have hcalc : ∀ S ⊆ k.primeFactors, (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
      intro S hS
      rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero)]
      simp only [Finsupp.finset_sum_apply]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS, Finset.sum_eq_single p]
        · exact (Nat.prime_of_mem_primeFactors (hS hpS)).factorization_self
        · intro q hq hqp
          rw [(Nat.prime_of_mem_primeFactors (hS hq)).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
        · intro hnot; exact absurd hpS hnot
      · rw [if_neg hpS, Finset.sum_eq_zero]
        intro q hq
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        rw [(Nat.prime_of_mem_primeFactors (hS hq)).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    rw [hcalc S1 hS1, hcalc S2 hS2] at hfac
    split_ifs at hfac <;> simp_all
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd_dvd, _⟩, hsq⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hk.ne'), ?_⟩
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod]
    simp only [Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    have hle1 : d.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hd_pos.ne').mp hsq p
    have hpos1 : 0 < d.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have heq1 : d.factorization p = 1 := by omega
    rw [heq1, pow_one]
  · intro S _
    simp

-- ============================================================================
-- Section 3: Real ratio bounds and reduction to D and primes < q
-- ============================================================================

private lemma unitary_ratio_eq {k : ℕ} (hk : 0 < k) :
    (unitarySum k : ℝ) / (k : ℝ) =
      ∏ p ∈ k.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ k.factorization p)) := by
  rw [unitarySum_eq_prod hk]
  have hk_eq : (k : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) ^ k.factorization p) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hk.ne']
    rw [Finsupp.prod]
    simp only [Nat.support_factorization]
    push_cast; rfl
  rw [hk_eq, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : (0 : ℝ) < (p : ℝ) ^ k.factorization p :=
    pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
  push_cast
  field_simp

private lemma sqfree_ratio_eq {k : ℕ} (hk : 0 < k) :
    (sqfreeDivSum k : ℝ) / (k : ℝ) =
      (1 : ℝ) / ((k / rad k : ℕ) : ℝ) * ∏ p ∈ k.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := by
  rw [sqfreeDivSum_eq_prod hk]
  have hmul : (k : ℝ) = ((k / rad k : ℕ) : ℝ) * (rad k : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (rad_dvd hk)).symm
  have hrad_eq : (rad k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
    unfold rad; push_cast; rfl
  rw [hmul, hrad_eq, Nat.cast_prod]
  have hdiv : (∏ p ∈ k.primeFactors, ((p + 1 : ℕ) : ℝ)) /
      (((k / rad k : ℕ) : ℝ) * ∏ p ∈ k.primeFactors, (p : ℝ)) =
      (1 : ℝ) / ((k / rad k : ℕ) : ℝ) *
      ((∏ p ∈ k.primeFactors, ((p + 1 : ℕ) : ℝ)) / ∏ p ∈ k.primeFactors, (p : ℝ)) := by ring
  rw [hdiv]
  congr 1
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  push_cast
  field_simp

private lemma factorization_eq_D_add_one {k p : ℕ} (hk : 0 < k) (hp : p ∈ k.primeFactors) :
    k.factorization p = (k / rad k).factorization p + 1 := by
  have hdvd := rad_dvd hk
  have hDpos : 0 < k / rad k := Nat.div_pos (Nat.le_of_dvd hk hdvd) (rad_pos k)
  have hmul : k / rad k * rad k = k := Nat.div_mul_cancel hdvd
  have hfac : k.factorization p = (k / rad k).factorization p + (rad k).factorization p := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul hDpos.ne' (rad_pos k).ne', Finsupp.add_apply]
  have hrad1 : (rad k).factorization p = 1 := by
    unfold rad
    rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · intro hnot; exact absurd hp hnot
  omega

private lemma prod_one_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_ge_subset {S T : Finset ℕ} {f : ℕ → ℝ} (hST : S ⊆ T)
    (hf : ∀ x ∈ T, 1 ≤ f x) : ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  have h1 : ∏ x ∈ T, f x = (∏ x ∈ S, f x) * ∏ x ∈ T \ S, f x := by
    rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  rw [h1]
  have hge1 : 1 ≤ ∏ x ∈ T \ S, f x := prod_one_le fun x hx => hf x (Finset.sdiff_subset hx)
  have hpos : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hST hx))
  nlinarith

private lemma primes_lt_q_subset {k : ℕ} (hk : 0 < k) :
    (Finset.range (q k)).filter Nat.Prime ⊆ k.primeFactors := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  exact Nat.mem_primeFactors.mpr ⟨hp.2, (q_spec hk).2.2 p hp.2 hp.1, hk.ne'⟩

private lemma prod_sdiff_eq_div {A B : Finset ℕ} (hBA : B ⊆ A) {f : ℕ → ℝ}
    (hf : ∀ x ∈ B, f x ≠ 0) :
    ∏ x ∈ A \ B, f x = (∏ x ∈ A, f x) / ∏ x ∈ B, f x := by
  have hne : ∏ x ∈ B, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  rw [eq_div_iff hne, ← Finset.prod_union disjoint_sdiff.symm, Finset.sdiff_union_of_subset hBA]

private lemma unitary_ratio_ge_sdiff {k : ℕ} (hk : 0 < k) :
    (∏ p ∈ ((Finset.range (q k)).filter Nat.Prime) \ (k / rad k).primeFactors, (1 + (1 : ℝ) / (p : ℝ))) ≤
      (unitarySum k : ℝ) / (k : ℝ) := by
  rw [unitary_ratio_eq hk]
  have hsub : ((Finset.range (q k)).filter Nat.Prime) \ (k / rad k).primeFactors ⊆ k.primeFactors :=
    Finset.Subset.trans Finset.sdiff_subset (primes_lt_q_subset hk)
  have hge1 : ∀ p ∈ k.primeFactors, (1 : ℝ) ≤ 1 + (1 : ℝ) / ((p : ℝ) ^ k.factorization p) := by
    intro p hp
    have : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ k.factorization p) := by positivity
    linarith
  calc ∏ p ∈ ((Finset.range (q k)).filter Nat.Prime) \ (k / rad k).primeFactors, (1 + (1 : ℝ) / (p : ℝ))
      = ∏ p ∈ ((Finset.range (q k)).filter Nat.Prime) \ (k / rad k).primeFactors,
          (1 + (1 : ℝ) / ((p : ℝ) ^ k.factorization p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hnotD : p ∉ (k / rad k).primeFactors := (Finset.mem_sdiff.mp hp).2
        have hDfac0 : (k / rad k).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnotD)
        rw [factorization_eq_D_add_one hk (hsub hp), hDfac0, zero_add, pow_one]
    _ ≤ ∏ p ∈ k.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ k.factorization p)) :=
        prod_ge_subset hsub hge1

-- ============================================================================
-- Section 4: Ordering of prime sets (comparison with Nat.nth Nat.Prime)
-- ============================================================================

private lemma nth_prime_succ_le {i p : ℕ} (hp : p.Prime) (hlt : Nat.nth Nat.Prime i < p) :
    Nat.nth Nat.Prime (i + 1) ≤ p := by
  have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hilt : i < Nat.count Nat.Prime p := by
    by_contra hge
    have hle : Nat.count Nat.Prime p ≤ i := Nat.not_lt.mp hge
    have hmono : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime i :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
    omega
  have hle1 : i + 1 ≤ Nat.count Nat.Prime p := by omega
  calc Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle1
    _ = p := hcnt

private lemma nth_prime_le_sort {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∀ i (hi : i < (A.sort (· ≤ ·)).length),
      Nat.nth Nat.Prime i ≤ (A.sort (· ≤ ·))[i] := by
  have hpw_le : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : (A.sort (· ≤ ·)).Nodup := A.sort_nodup (· ≤ ·)
  intro i hi
  induction i with
  | zero =>
    have hp0 : (A.sort (· ≤ ·))[0].Prime := hA _ ((A.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    rw [h2]; exact hp0.two_le
  | succ i ih =>
    have hi' : i < (A.sort (· ≤ ·)).length := by omega
    have hprev := ih hi'
    have hle : (A.sort (· ≤ ·))[i] ≤ (A.sort (· ≤ ·))[i + 1] :=
      List.pairwise_iff_getElem.mp hpw_le i (i + 1) hi' hi (by omega)
    have hne : (A.sort (· ≤ ·))[i] ≠ (A.sort (· ≤ ·))[i + 1] :=
      List.pairwise_iff_getElem.mp hnd i (i + 1) hi' hi (by omega)
    have hstep : (A.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[i + 1] := lt_of_le_of_ne hle hne
    have hp : (A.sort (· ≤ ·))[i + 1].Prime := hA _ ((A.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    exact nth_prime_succ_le hp (lt_of_le_of_lt hprev hstep)

private lemma list_prod_le_nat (l : List ℕ) (f : ℕ → ℕ)
    (hle : ∀ i (hi : i < l.length), f i ≤ l[i]) :
    ∏ i ∈ Finset.range l.length, f i ≤ l.prod := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, Finset.prod_range_succ']
    rw [mul_comm]
    apply Nat.mul_le_mul (hle 0 (by simp))
    exact ih (fun i => f (i + 1)) (fun i hi => by
      have h := hle (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ] using h)

private lemma list_prod_le_real (l : List ℕ) (g : ℕ → ℝ) (f : ℕ → ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ g x)
    (hle : ∀ i (hi : i < l.length), g l[i] ≤ f i) :
    (l.map g).prod ≤ ∏ i ∈ Finset.range l.length, f i := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Finset.prod_range_succ']
    rw [mul_comm (∏ i ∈ Finset.range l.length, f (i + 1)) (f 0)]
    have h0 := hle 0 (by simp)
    have hrec := ih (fun i => f (i + 1)) (fun x hx => hnn x (List.mem_cons_of_mem a hx))
      (fun i hi => by
        have h := hle (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using h)
    have hnn0 : 0 ≤ g a := hnn a List.mem_cons_self
    have hnnl : 0 ≤ (l.map g).prod := List.prod_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hnn x (List.mem_cons_of_mem a hx)
    exact mul_le_mul h0 hrec hnnl (le_trans hnn0 h0)

private lemma finset_prod_eq_sort_prod {α : Type*} [CommMonoid α] (A : Finset ℕ) (g : ℕ → α) :
    ∏ p ∈ A, g p = ((A.sort (· ≤ ·)).map g).prod := by
  have hms : (A.sort (· ≤ ·) : Multiset ℕ) = A.val := A.sort_eq (· ≤ ·)
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hms]
  rfl

private lemma prod_nth_prime_le {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∏ i ∈ Finset.range A.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ A, p := by
  have hlen : (A.sort (· ≤ ·)).length = A.card := A.length_sort (· ≤ ·)
  have hprodA : ∏ p ∈ A, p = (A.sort (· ≤ ·)).prod := by
    simpa using finset_prod_eq_sort_prod A id
  rw [hprodA, ← hlen]
  exact list_prod_le_nat (A.sort (· ≤ ·)) (Nat.nth Nat.Prime) (nth_prime_le_sort hA)

private lemma prod_one_add_inv_le_nth {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ)) ≤
      ∏ i ∈ Finset.range A.card, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
  have hlen : (A.sort (· ≤ ·)).length = A.card := A.length_sort (· ≤ ·)
  rw [finset_prod_eq_sort_prod, ← hlen]
  apply list_prod_le_real (A.sort (· ≤ ·)) (fun p => 1 + (1 : ℝ) / (p : ℝ))
    (fun i => 1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
  · intro x _; positivity
  · intro i hi
    have hle : (Nat.nth Nat.Prime i : ℝ) ≤ ((A.sort (· ≤ ·))[i] : ℝ) := by
      exact_mod_cast nth_prime_le_sort hA i hi
    have hpos : (0 : ℝ) < (Nat.nth Nat.Prime i : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime i).pos
    have hdiv : (1 : ℝ) / ((A.sort (· ≤ ·))[i] : ℝ) ≤ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) :=
      one_div_le_one_div_of_le hpos hle
    linarith

private lemma prod_one_add_inv_mono_card {r1 r2 : ℕ} (hr : r1 ≤ r2) :
    ∏ i ∈ Finset.range r1, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) ≤
      ∏ i ∈ Finset.range r2, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
  apply prod_ge_subset (Finset.range_mono hr)
  intro i _
  have : 0 ≤ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) := by positivity
  linarith

-- ============================================================================
-- Section 5: Finite kernel checks (q <= 73 and prime list products)
-- ============================================================================

private def checkPrimeListProdGe2 (l : List Nat) : Bool :=
  let num := l.foldl (fun acc p => acc * (p + 1)) 1
  let den := l.foldl (fun acc p => acc * p) 1
  (2 * den).ble num

private lemma list_prod_ge_two_of_check {l : List Nat}
    (hl_pos : ∀ p ∈ l, 0 < p) (hcheck : checkPrimeListProdGe2 l = true) :
    (2 : ℝ) ≤ (l.map (fun p : Nat => (1 + (1 : ℝ) / (p : ℝ)))).prod := by
  unfold checkPrimeListProdGe2 at hcheck
  have hle : 2 * l.foldl (fun acc p => acc * p) 1 ≤ l.foldl (fun acc p => acc * (p + 1)) 1 :=
    Nat.ble_eq.mp hcheck
  have hfold_mul : ∀ (f : Nat → Nat) (acc : Nat) (xs : List Nat),
      xs.foldl (fun a x => a * f x) acc = acc * (xs.map f).prod := by
    intro f acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [ih, mul_assoc]
  rw [hfold_mul (fun p => p) 1 l, hfold_mul (fun p => p + 1) 1 l, one_mul, one_mul, List.map_id'] at hle
  have hden_pos : (0 : ℝ) < (l.prod : ℝ) := by
    have : 0 < l.prod := List.prod_pos fun p hp => hl_pos p hp
    exact_mod_cast this
  have hprod_eq : ∀ xs : List Nat, (∀ p ∈ xs, 0 < p) →
      (xs.map (fun p : Nat => (1 + (1 : ℝ) / (p : ℝ)))).prod =
        (((xs.map (fun p : Nat => p + 1)).prod : Nat) : ℝ) / ((xs.prod : Nat) : ℝ) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hxs p List.mem_cons_self
      have ih' := ih (fun x hx => hxs x (List.mem_cons_of_mem p hx))
      simp only [List.map_cons, List.prod_cons] at ih' ⊢
      rw [ih']
      push_cast
      field_simp
  rw [hprod_eq l hl_pos, le_div_iff₀ hden_pos]
  have hleR : (2 : ℝ) * (l.prod : ℝ) ≤ (((l.map (fun p : Nat => p + 1)).prod : Nat) : ℝ) := by
    exact_mod_cast hle
  exact hleR

private def smallPrimes53 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def isPrimeB (n : Nat) : Bool :=
  if n.ble 1 then false
  else if smallPrimes53.any (fun p => n.beq p) then true
  else smallPrimes53.all (fun p => !(n % p).beq 0)

private lemma smallPrimes53_prime : ∀ p ∈ smallPrimes53, p.Prime := by
  intro p hp
  simp only [smallPrimes53, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma smallPrimes53_cover : ∀ p, p.Prime → p ≤ 53 → p ∈ smallPrimes53 := by
  intro p hp hle
  interval_cases p <;> first | decide | (exfalso; exact absurd hp (by decide))

private lemma isPrimeB_iff {n : Nat} (hn : n ≤ 2800) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases hn1 : n ≤ 1
  · rw [Nat.ble_eq.mpr hn1, if_pos rfl]
    constructor
    · intro h; contradiction
    · intro hp; have := hp.two_le; omega
  · have hb : n.ble 1 = false := by
      cases h : n.ble 1
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hn1
    rw [hb, if_neg Bool.false_ne_true]
    by_cases hmem : smallPrimes53.any (fun p => n.beq p) = true
    · rw [if_pos hmem]
      simp only [true_iff]
      rw [List.any_eq_true] at hmem
      obtain ⟨p, hp, heq⟩ := hmem
      rw [Nat.eq_of_beq_eq_true heq]
      exact smallPrimes53_prime p hp
    · have hf : smallPrimes53.any (fun p => n.beq p) = false := Bool.eq_false_iff.mpr hmem
      rw [hf, if_neg Bool.false_ne_true, List.all_eq_true]
      constructor
      · intro hall
        by_contra hnp
        have hminp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmindvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hminsq : n.minFac * n.minFac ≤ n := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hmin53 : n.minFac ≤ 53 := by nlinarith
        have hminmem : n.minFac ∈ smallPrimes53 := smallPrimes53_cover n.minFac hminp hmin53
        have hne := hall n.minFac hminmem
        simp only [Bool.not_eq_true'] at hne
        rw [Nat.mod_eq_zero_of_dvd hmindvd] at hne
        simp at hne
      · intro hp p hpmem
        simp only [Bool.not_eq_true']
        by_contra hzero
        have hmod0 : n % p = 0 := Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hzero)
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod0
        have heq : p = n := (Nat.prime_dvd_prime_iff_eq (smallPrimes53_prime p hpmem) hp).mp hdvd
        apply hmem
        rw [List.any_eq_true]
        exact ⟨p, hpmem, Nat.beq_eq.mpr heq.symm⟩

private def isSortedLt : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a + 1).ble b && isSortedLt (b :: rest)

private lemma isSortedLt_pairwise (l : List Nat) (h : isSortedLt l = true) : l.Pairwise (· < ·) := by
  match l with
  | [] => exact List.Pairwise.nil
  | [_] => simp
  | a :: b :: rest =>
    simp only [isSortedLt, Bool.and_eq_true] at h
    have hab : a < b := Nat.ble_eq.mp h.1
    have hpw := isSortedLt_pairwise (b :: rest) h.2
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact lt_trans hab (hpw.1 x hx')

private lemma isSortedLt_nodup {l : List Nat} (h : isSortedLt l = true) : l.Nodup :=
  (isSortedLt_pairwise l h).imp fun hlt => ne_of_lt hlt

private def checkPrimeListSpec (lo hi : Nat) (l : List Nat) : Bool :=
  isSortedLt l && l.all (fun p => lo.ble p && p.ble hi && isPrimeB p)

private lemma checkPrimeListSpec_sound {lo hi : Nat} {l : List Nat} (hhi : hi ≤ 2800)
    (h : checkPrimeListSpec lo hi l = true) :
    l.Nodup ∧ ∀ p ∈ l, p.Prime ∧ lo ≤ p ∧ p ≤ hi := by
  unfold checkPrimeListSpec at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨isSortedLt_nodup h.1, fun p hp => ?_⟩
  have h1 := h.2 p hp
  have hlo : lo ≤ p := Nat.ble_eq.mp h1.1.1
  have hle : p ≤ hi := Nat.ble_eq.mp h1.1.2
  exact ⟨(isPrimeB_iff (by omega)).mp h1.2, hlo, hle⟩

private lemma check_7_73 : checkPrimeListProdGe2 primes_7_73 = true := by decide +kernel
private lemma check_11_149 : checkPrimeListProdGe2 primes_11_149 = true := by decide +kernel
private lemma check_13_233 : checkPrimeListProdGe2 primes_13_233 = true := by decide +kernel
private lemma check_47_2791 : checkPrimeListProdGe2 primes_47_2791 = true := by decide +kernel

private lemma primes_7_73_spec_b : checkPrimeListSpec 7 73 primes_7_73 = true := by decide +kernel
private lemma primes_11_149_spec_b : checkPrimeListSpec 11 149 primes_11_149 = true := by decide +kernel
private lemma primes_13_233_spec_b : checkPrimeListSpec 13 233 primes_13_233 = true := by decide +kernel
private lemma primes_47_2791_spec_b : checkPrimeListSpec 47 2791 primes_47_2791 = true := by decide +kernel

private lemma primes_7_73_spec : primes_7_73.Nodup ∧ (∀ p ∈ primes_7_73, p.Prime ∧ 7 ≤ p ∧ p ≤ 73) :=
  checkPrimeListSpec_sound (by omega) primes_7_73_spec_b
private lemma primes_11_149_spec : primes_11_149.Nodup ∧ (∀ p ∈ primes_11_149, p.Prime ∧ 11 ≤ p ∧ p ≤ 149) :=
  checkPrimeListSpec_sound (by omega) primes_11_149_spec_b
private lemma primes_13_233_spec : primes_13_233.Nodup ∧ (∀ p ∈ primes_13_233, p.Prime ∧ 13 ≤ p ∧ p ≤ 233) :=
  checkPrimeListSpec_sound (by omega) primes_13_233_spec_b
private lemma primes_47_2791_spec : primes_47_2791.Nodup ∧ (∀ p ∈ primes_47_2791, p.Prime ∧ 47 ≤ p ∧ p ≤ 2791) :=
  checkPrimeListSpec_sound (by omega) primes_47_2791_spec_b

private lemma ratio_ge_two_of_list {k : ℕ} {l : List Nat} {r0 : ℕ} (hk : 0 < k)
    (hDlt : k / rad k < q k)
    (hr : (k / rad k).primeFactors.card ≤ r0)
    (hl_nd : l.Nodup)
    (hl_mem : ∀ p ∈ l, p.Prime ∧ p < q k ∧ ∀ i < r0, Nat.nth Nat.Prime i < p)
    (hl_ge2 : checkPrimeListProdGe2 l = true) :
    (2 : ℝ) ≤ (unitarySum k : ℝ) / (k : ℝ) := by
  set D := k / rad k
  set A := (Finset.range (q k)).filter Nat.Prime
  set B := D.primeFactors
  set P := (Finset.range r0).image (Nat.nth Nat.Prime)
  set L := l.toFinset
  have hBA : B ⊆ A := by
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hDpos : 0 < D := Nat.pos_of_ne_zero fun h0 => by simp [B, h0] at hp
    have hple : p ≤ D := Nat.le_of_dvd hDpos (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_p⟩
  have hPL_disj : Disjoint P L := by
    rw [Finset.disjoint_left]
    intro p hpP hpL
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpP
    have hlt := (hl_mem _ (List.mem_toFinset.mp hpL)).2.2 i (Finset.mem_range.mp hi)
    omega
  have hPA : P ⊆ A := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hpi_p : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hpi_lt : Nat.nth Nat.Prime i < q k := by
      cases l with
      | nil =>
        simp [checkPrimeListProdGe2] at hl_ge2
      | cons x xs =>
        have hx := hl_mem x List.mem_cons_self
        exact lt_trans (hx.2.2 i (Finset.mem_range.mp hi)) hx.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpi_lt, hpi_p⟩
  have hLA : L ⊆ A := by
    intro p hp
    have h := hl_mem p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, h.1⟩
  have hP_prod : ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) =
      ∏ i ∈ Finset.range r0, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact Nat.nth_injective Nat.infinite_setOf_prime hij
  have hB_le_P : ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [hP_prod]
    exact le_trans (prod_one_add_inv_le_nth fun p hp => Nat.prime_of_mem_primeFactors hp)
      (prod_one_add_inv_mono_card hr)
  have hB_pos : (0 : ℝ) < ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p hp => by positivity
  have hPL_le_A : (∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ))) * (∏ p ∈ L, (1 + (1 : ℝ) / (p : ℝ))) ≤
      ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.prod_union hPL_disj]
    exact prod_ge_subset (Finset.union_subset hPA hLA) fun p _ => by
      have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      linarith
  have hL_ge2 : (2 : ℝ) ≤ ∏ p ∈ L, (1 + (1 : ℝ) / (p : ℝ)) := by
    have h1 := list_prod_ge_two_of_check (fun p hp => (hl_mem p hp).1.pos) hl_ge2
    have h2 : ∏ p ∈ L, (1 + (1 : ℝ) / (p : ℝ)) = (l.map (fun p : Nat => (1 + (1 : ℝ) / (p : ℝ)))).prod := by
      simp only [L, List.prod_toFinset _ hl_nd]
    rw [h2]; exact h1
  have hsdiff : ∏ p ∈ A \ B, (1 + (1 : ℝ) / (p : ℝ)) =
      (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ))) / ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) :=
    prod_sdiff_eq_div hBA fun p _ => by positivity
  have hdiv_ge : (2 : ℝ) ≤ ∏ p ∈ A \ B, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [hsdiff, le_div_iff₀ hB_pos]
    calc (2 : ℝ) * ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ))
        ≤ (∏ p ∈ L, (1 + (1 : ℝ) / (p : ℝ))) * ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul hL_ge2 hB_le_P hB_pos.le (by linarith)
      _ = (∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ))) * ∏ p ∈ L, (1 + (1 : ℝ) / (p : ℝ)) := mul_comm _ _
      _ ≤ ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ)) := hPL_le_A
  exact le_trans hdiv_ge (unitary_ratio_ge_sdiff hk)

-- Small regime q <= 73, 2 <= D < q
private def vPow (p n : Nat) : Nat :=
  let rec go (fuel cur acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if (cur % p).beq 0 then go fuel (cur / p) (acc * p) else acc
  go 10 n p

private def checkSmallPair (q D : Nat) : Bool :=
  let ps := (List.range q).filter isPrimeB
  let u := ps.foldl (fun acc p => acc * (vPow p D + 1)) 1
  let s := ps.foldl (fun acc p => acc * (p + 1)) 1
  let pProd := ps.foldl (fun acc p => acc * p) 1
  (2 * D * pProd).ble (u + s)

private def checkAllSmall : Bool :=
  ((List.range 74).filter isPrimeB).all fun q =>
    if q.ble 2 then true
    else ((List.range q).drop 2).all fun D => checkSmallPair q D

private lemma all_small_ok : checkAllSmall = true := by decide +kernel

private lemma isPrimeB_iff_prime {n : Nat} (hn : n < 74) : isPrimeB n = true ↔ n.Prime :=
  isPrimeB_iff (by omega)

private lemma vPow_eq {p D : Nat} (hp : p.Prime) (hp74 : p < 74) (hD0 : 0 < D) (hD74 : D < 74) :
    vPow p D = p ^ (D.factorization p + 1) := by
  -- Both p and D are < 74, so just check for all p, D < 74!
  -- Wait: D.factorization is noncomputable, so prove by induction on fuel for D < 2^10 = 1024!
  have hgo : ∀ (fuel cur acc : Nat), 0 < cur → cur < 2 ^ fuel →
      vPow.go p fuel cur acc = acc * p ^ cur.factorization p := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur acc hpos hlt
      have h1 : cur = 1 := by omega
      subst h1; simp [vPow.go]
    | succ fuel ih =>
      intro cur acc hpos hlt
      unfold vPow.go
      by_cases hdvd : cur % p = 0
      · have hbeq : (cur % p).beq 0 = true := Nat.beq_eq.mpr hdvd
        rw [if_pos hbeq]
        have hp_dvd : p ∣ cur := Nat.dvd_of_mod_eq_zero hdvd
        have hcur_div_pos : 0 < cur / p := Nat.div_pos (Nat.le_of_dvd hpos hp_dvd) hp.pos
        have hcur_div_lt : cur / p < 2 ^ fuel := by
          have h2 : 2 ≤ p := hp.two_le
          have hmul : cur / p * p = cur := Nat.div_mul_cancel hp_dvd
          have : cur / p * 2 ≤ cur := by nlinarith
          rw [pow_succ] at hlt; omega
        rw [ih (cur / p) (acc * p) hcur_div_pos hcur_div_lt]
        have hfac : cur.factorization p = (cur / p).factorization p + 1 := by
          have hmul : cur = p * (cur / p) := (Nat.mul_div_cancel' hp_dvd).symm
          conv_lhs => rw [hmul]
          rw [Nat.factorization_mul hp.ne_zero hcur_div_pos.ne', Finsupp.add_apply, hp.factorization_self, add_comm]
        rw [hfac, pow_succ']; ring
      · have hbeq : (cur % p).beq 0 = false := by
          cases h : (cur % p).beq 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hdvd
        rw [if_neg (by rw [hbeq]; exact Bool.false_ne_true)]
        have hndvd : ¬ p ∣ cur := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        have hfac0 : cur.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hfac0, pow_zero, mul_one]
  unfold vPow
  rw [hgo 10 D p hD0 (by omega), pow_succ']

private lemma small_q_case {k : ℕ} (hk : 0 < k) (hD1 : 1 < k / rad k)
    (hDlt : k / rad k < q k) (hq73 : q k ≤ 73) :
    (2 : ℝ) ≤ (unitarySum k : ℝ) / (k : ℝ) + (sqfreeDivSum k : ℝ) / (k : ℝ) := by
  set D := k / rad k
  set qk := q k
  have hqk_p : qk.Prime := (q_spec hk).1
  have hq3 : 3 ≤ qk := by omega
  have hpair : checkSmallPair qk D = true := by
    have h1 := List.all_eq_true.mp all_small_ok qk (by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), (isPrimeB_iff_prime (by omega)).mpr hqk_p⟩)
    have hq2 : qk.ble 2 = false := by
      cases h : qk.ble 2
      · rfl
      · have := Nat.ble_eq.mp h; omega
    rw [hq2, if_neg Bool.false_ne_true] at h1
    apply List.all_eq_true.mp h1 D
    rw [List.mem_drop_iff_getElem]
    refine ⟨D - 2, by simp; omega, by simp; omega⟩
  unfold checkSmallPair at hpair
  set ps := (List.range qk).filter isPrimeB
  have hfold_mul : ∀ (f : Nat → Nat) (acc : Nat) (xs : List Nat),
      xs.foldl (fun a x => a * f x) acc = acc * (xs.map f).prod := by
    intro f acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [ih, mul_assoc]
  have hle_nat : 2 * D * (ps.map id).prod ≤
      (ps.map fun p => vPow p D + 1).prod + (ps.map fun p => p + 1).prod := by
    have h := Nat.ble_eq.mp hpair
    rw [hfold_mul (fun p => p) 1 ps, hfold_mul (fun p => vPow p D + 1) 1 ps,
        hfold_mul (fun p => p + 1) 1 ps, one_mul, one_mul, one_mul] at h
    exact h
  set A := (Finset.range qk).filter Nat.Prime
  have hps_nd : ps.Nodup := (List.nodup_range).filter _
  have hps_toFinset : ps.toFinset = A := by
    ext p
    simp only [ps, A, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨hlt, (isPrimeB_iff_prime (by omega)).mp hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨hlt, (isPrimeB_iff_prime (by omega)).mpr hp⟩
  have hprod_p : (ps.map id).prod = ∏ p ∈ A, p := by
    rw [← hps_toFinset, ← List.prod_toFinset _ hps_nd]; simp
  have hprod_s : (ps.map fun p => p + 1).prod = ∏ p ∈ A, (p + 1) := by
    rw [← hps_toFinset, ← List.prod_toFinset _ hps_nd]
  have hprod_u : (ps.map fun p => vPow p D + 1).prod = ∏ p ∈ A, (p ^ (D.factorization p + 1) + 1) := by
    rw [← hps_toFinset, ← List.prod_toFinset _ hps_nd]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hps_toFinset] at hp
    have hpm := Finset.mem_filter.mp hp
    rw [vPow_eq hpm.2 (by have := Finset.mem_range.mp hpm.1; omega) (by omega) (by omega)]
  have hD_prod : ∏ p ∈ A, p ^ (D.factorization p + 1) = D * ∏ p ∈ A, p := by
    have h1 : ∏ p ∈ A, p ^ (D.factorization p + 1) = (∏ p ∈ A, p ^ D.factorization p) * ∏ p ∈ A, p := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [pow_succ]
    rw [h1]
    congr 1
    have hDsub : D.primeFactors ⊆ A := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ D := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    rw [← Finset.prod_subset hDsub (fun p _ hpD => by
      have h0 : D.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpD)
      rw [h0, pow_zero])]
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (show D ≠ 0 by omega)]
    rw [Finsupp.prod]; simp [Nat.support_factorization]
  have hU_ge : ((∏ p ∈ A, (p ^ (D.factorization p + 1) + 1) : ℕ) : ℝ) / ((D * ∏ p ∈ A, p : ℕ) : ℝ) ≤
      (unitarySum k : ℝ) / (k : ℝ) := by
    rw [unitary_ratio_eq hk, ← hD_prod]
    have hAsub : A ⊆ k.primeFactors := primes_lt_q_subset hk
    have hratio : ((∏ p ∈ A, (p ^ (D.factorization p + 1) + 1) : ℕ) : ℝ) /
        ((∏ p ∈ A, p ^ (D.factorization p + 1) : ℕ) : ℝ) =
        ∏ p ∈ A, (1 + (1 : ℝ) / ((p : ℝ) ^ (D.factorization p + 1))) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : (0 : ℝ) < (p : ℝ) ^ (D.factorization p + 1) :=
        pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
      field_simp
    rw [hratio]
    have heq : ∏ p ∈ A, (1 + (1 : ℝ) / ((p : ℝ) ^ (D.factorization p + 1))) =
        ∏ p ∈ A, (1 + (1 : ℝ) / ((p : ℝ) ^ k.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [factorization_eq_D_add_one hk (hAsub hp)]
    rw [heq]
    exact prod_ge_subset hAsub fun p _ => by
      have : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ k.factorization p) := by positivity
      linarith
  have hS_ge : ((∏ p ∈ A, (p + 1) : ℕ) : ℝ) / ((D * ∏ p ∈ A, p : ℕ) : ℝ) ≤
      (sqfreeDivSum k : ℝ) / (k : ℝ) := by
    rw [sqfree_ratio_eq hk]
    have hAsub : A ⊆ k.primeFactors := primes_lt_q_subset hk
    have hratio : ((∏ p ∈ A, (p + 1) : ℕ) : ℝ) / ((D * ∏ p ∈ A, p : ℕ) : ℝ) =
        (1 : ℝ) / (D : ℝ) * ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ)) := by
      push_cast
      have hdiv : (∏ p ∈ A, ((p : ℝ) + 1)) / ((D : ℝ) * ∏ p ∈ A, (p : ℝ)) =
          (1 : ℝ) / (D : ℝ) * ((∏ p ∈ A, ((p : ℝ) + 1)) / ∏ p ∈ A, (p : ℝ)) := by ring
      rw [hdiv]
      congr 1
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      field_simp
    rw [hratio]
    exact mul_le_mul_of_nonneg_left (prod_ge_subset hAsub fun p _ => by
      have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      linarith) (by positivity)
  have hden_pos : (0 : ℝ) < ((D * ∏ p ∈ A, p : ℕ) : ℝ) := by
    have : 0 < D * ∏ p ∈ A, p := Nat.mul_pos (by omega)
      (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
    exact_mod_cast this
  rw [hprod_p, hprod_u, hprod_s] at hle_nat
  have hsum_ge2 : (2 : ℝ) ≤
      ((∏ p ∈ A, (p ^ (D.factorization p + 1) + 1) : ℕ) : ℝ) / ((D * ∏ p ∈ A, p : ℕ) : ℝ) +
      ((∏ p ∈ A, (p + 1) : ℕ) : ℝ) / ((D * ∏ p ∈ A, p : ℕ) : ℝ) := by
    rw [← add_div, le_div_iff₀ hden_pos]
    have hR : (2 : ℝ) * ((D * ∏ p ∈ A, p : ℕ) : ℝ) ≤
        ((∏ p ∈ A, (p ^ (D.factorization p + 1) + 1) : ℕ) : ℝ) + ((∏ p ∈ A, (p + 1) : ℕ) : ℝ) := by
      have h1 : 2 * (D * ∏ p ∈ A, p) ≤ (∏ p ∈ A, (p ^ (D.factorization p + 1) + 1)) + ∏ p ∈ A, (p + 1) := by
        linarith
      exact_mod_cast h1
    exact hR
  linarith

-- ============================================================================
-- Section 6: Large regime r >= 15 (harmonic series + squarefree decomposition)
-- ============================================================================

private lemma harmonic_pow_two_ge (m : ℕ) :
    ((m : ℝ) + 1) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ m + 1), (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (m + 1) + 1) =
        Finset.Ico (1 : ℕ) (2 ^ m + 1) ∪ Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico]
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ m + 1)) (Finset.Ico (2 ^ m + 1) (2 ^ (m + 1) + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhalf : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ m + 1 : ℕ) (2 ^ (m + 1) + 1), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico (2 ^ m + 1 : ℕ) (2 ^ (m + 1) + 1),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        simp only [Finset.mem_Ico] at hn
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast (show n ≤ 2 ^ (m + 1) by omega))
      calc (1 : ℝ) / 2
          = ((Finset.Ico (2 ^ m + 1 : ℕ) (2 ^ (m + 1) + 1)).card : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            rw [Nat.card_Ico]
            have hsub : 2 ^ (m + 1) + 1 - (2 ^ m + 1) = 2 ^ m := by rw [pow_succ]; omega
            rw [hsub]; push_cast; rw [pow_succ]; field_simp
        _ = ∑ _ ∈ Finset.Ico (2 ^ m + 1 : ℕ) (2 ^ (m + 1) + 1), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ m + 1 : ℕ) (2 ^ (m + 1) + 1), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ b ∈ Finset.Ico (1 : ℕ) (N + 1), (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ M =>
    have htel : ∀ K : ℕ, 1 ≤ K →
        ∑ b ∈ Finset.Ico (1 : ℕ) (K + 1), (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 2 - (1 : ℝ) / (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => norm_num
      | succ K hK ihK =>
        have hsplit : Finset.Ico (1 : ℕ) (K + 1 + 1) = Finset.Ico (1 : ℕ) (K + 1) ∪ {K + 1} := by
          ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
        have hdisj : Disjoint (Finset.Ico (1 : ℕ) (K + 1)) {K + 1} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        have hstep : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) - (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hKpos.ne' (by linarith)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have h1 := htel (M + 1) (by omega)
    have hpos : (0 : ℝ) < (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma harmonic_le_prod_mul_sq (N : ℕ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) (N + 1), (1 : ℝ) / (n : ℝ) ≤
      (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + (1 : ℝ) / (p : ℝ))) *
      (∑ b ∈ Finset.Ico (1 : ℕ) (N + 1), (1 : ℝ) / ((b : ℝ) ^ 2)) := by
  set P := (Finset.range (N + 1)).filter Nat.Prime
  have hprod_expand : ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) =
      ∑ S ∈ P.powerset, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have hcomm : ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) = ∏ p ∈ P, ((1 : ℝ) / (p : ℝ) + 1) := by
      apply Finset.prod_congr rfl; intro p _; ring
    rw [hcomm, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Finset.prod_const_one, mul_one, one_div, Finset.prod_inv_distrib, Nat.cast_prod]
  rw [hprod_expand, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  -- Map each n ∈ Ico 1 (N+1) to (S, b) where S = odd-exponent prime factors, b = sqrt part
  let f : ℕ → Finset ℕ × ℕ := fun n =>
    (n.primeFactors.filter (fun p => Odd (n.factorization p)),
     ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2))
  have hf_eq : ∀ n, 0 < n → (∏ p ∈ (f n).1, p) * ((f n).2) ^ 2 = n := by
    intro n hn
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [f]
    rw [← Finset.prod_pow]
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p =
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      rcases Nat.even_or_odd (n.factorization p) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hnot : ¬ Odd (n.factorization p) := by rw [ht]; exact Nat.not_odd_iff_even.mpr ⟨t, rfl⟩
        rw [if_neg hnot, show n.factorization p % 2 = 0 by omega, pow_zero]
      · have hodd : Odd (n.factorization p) := ⟨t, ht⟩
        rw [if_pos hodd, show n.factorization p % 2 = 1 by omega, pow_one]
    rw [h1, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hf_mem : ∀ n ∈ Finset.Ico 1 (N + 1), f n ∈ P.powerset ×ˢ Finset.Ico 1 (N + 1) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_Ico]
    have hpos : 0 < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hpm := (Finset.mem_filter.mp hp).1
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hple : p ≤ n := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    · have hprod_eq := hf_eq n hpos
      have hs_pos : 0 < ∏ p ∈ (f n).1, p :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hb_le : (f n).2 ≤ (f n).2 ^ 2 := Nat.le_self_pow (by decide) _
      have hb2_le : (f n).2 ^ 2 ≤ n := by nlinarith
      omega
  have hf_inj : Set.InjOn f (Finset.Ico 1 (N + 1) : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 : 0 < n1 := (Finset.mem_Ico.mp hn1).1
    have h2 : 0 < n2 := (Finset.mem_Ico.mp hn2).1
    rw [← hf_eq n1 h1, ← hf_eq n2 h2, heq]
  calc ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((∏ p ∈ (f n).1, p : ℕ) : ℝ) * ((1 : ℝ) / (((f n).2 : ℝ) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hpos : 0 < n := (Finset.mem_Ico.mp hn).1
        have hmul : (n : ℝ) = ((∏ p ∈ (f n).1, p : ℕ) : ℝ) * (((f n).2 : ℝ) ^ 2) := by
          exact_mod_cast (hf_eq n hpos).symm
        rw [hmul, one_div_mul_one_div]
    _ = ∑ x ∈ (Finset.Ico 1 (N + 1)).image f,
          (1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ) * ((1 : ℝ) / ((x.2 : ℝ) ^ 2)) := by
        rw [Finset.sum_image hf_inj]
    _ ≤ ∑ x ∈ P.powerset ×ˢ Finset.Ico 1 (N + 1),
          (1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ) * ((1 : ℝ) / ((x.2 : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
          exact hf_mem n hn
        · intro x _ _; positivity

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have hcnt : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]; decide
  rw [← hcnt]
  exact Nat.nth_count (by decide)

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have hcnt : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_eq_card_filter_range]; decide
  rw [← hcnt]
  exact Nat.nth_count (by decide)

private lemma nth_prime_ge_linear : ∀ i : ℕ, 4 ≤ i → 2 * i + 3 ≤ Nat.nth Nat.Prime i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    rw [nth_prime_four]
  | succ i hi ih =>
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hp1 : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
    have hp2 : (Nat.nth Nat.Prime (i + 1)).Prime := Nat.prime_nth_prime (i + 1)
    obtain ⟨k1, hk1⟩ := hp1.odd_of_ne_two (by omega)
    obtain ⟨k2, hk2⟩ := hp2.odd_of_ne_two (by omega)
    omega

private lemma prod_nth_ge_pow_two : ∀ r : ℕ, 15 ≤ r → 2 ^ (3 * r) ≤ ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have hsplit : ∏ i ∈ Finset.range 15, Nat.nth Nat.Prime i =
        (∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i) * ∏ i ∈ Finset.Ico 4 15, Nat.nth Nat.Prime i := by
      have hunion : Finset.range 15 = Finset.range 4 ∪ Finset.Ico 4 15 := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hunion, Finset.prod_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)]
    rw [hsplit]
    have h4 : 210 ≤ ∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_zero, one_mul,
          Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, nth_prime_three]
      decide
    have h11 : 11 ^ 11 ≤ ∏ i ∈ Finset.Ico 4 15, Nat.nth Nat.Prime i := by
      calc 11 ^ 11 = ∏ _ ∈ Finset.Ico 4 15, 11 := by simp
        _ ≤ ∏ i ∈ Finset.Ico 4 15, Nat.nth Nat.Prime i := by
          apply Finset.prod_le_prod'
          intro i hi
          have hi4 : 4 ≤ i := (Finset.mem_Ico.mp hi).1
          have hge := nth_prime_ge_linear i hi4
          omega
    calc 2 ^ (3 * 15) ≤ 210 * 11 ^ 11 := by decide
      _ ≤ (∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i) * ∏ i ∈ Finset.Ico 4 15, Nat.nth Nat.Prime i :=
        Nat.mul_le_mul h4 h11
  | succ r hr ih =>
    rw [Finset.prod_range_succ, show 3 * (r + 1) = 3 * r + 3 by omega, pow_add]
    have hp : 2 ^ 3 ≤ Nat.nth Nat.Prime r := by
      have := nth_prime_ge_linear r (by omega); omega
    exact Nat.mul_le_mul ih hp

private lemma denom_sq_le : ∀ r : ℕ, 5 ≤ r →
    (∏ i ∈ Finset.range r, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))) ^ 2 ≤ 2 * ((r : ℝ) + 1) := by
  intro r hr
  have hbase : (∏ i ∈ Finset.range 4, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))) ^ 2 ≤ (96 / 35 : ℝ) ^ 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero, one_mul,
        Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, nth_prime_three]
    norm_num
  have htel : ∀ r : ℕ, 4 ≤ r →
      (∏ i ∈ Finset.range r, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))) ^ 2 ≤
        (96 / 35 : ℝ) ^ 2 * (((r : ℝ) + 1) / 5) := by
    intro r hr4
    induction r, hr4 using Nat.le_induction with
    | base =>
      have h1 : (((4 : ℕ) : ℝ) + 1) / 5 = 1 := by norm_num
      rw [h1, mul_one]; exact hbase
    | succ r hr4 ih =>
      rw [Finset.prod_range_succ, mul_pow]
      have hpr : (2 * r + 3 : ℝ) ≤ (Nat.nth Nat.Prime r : ℝ) := by
        exact_mod_cast nth_prime_ge_linear r hr4
      have hinv : (1 : ℝ) / (Nat.nth Nat.Prime r : ℝ) ≤ (1 : ℝ) / (2 * r + 3 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hpr
      have hstep : (1 + (1 : ℝ) / (Nat.nth Nat.Prime r : ℝ)) ^ 2 ≤ ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
        have h1 : (1 + (1 : ℝ) / (Nat.nth Nat.Prime r : ℝ)) ^ 2 ≤ (1 + (1 : ℝ) / (2 * r + 3 : ℝ)) ^ 2 := by
          have hnn : 0 ≤ 1 + (1 : ℝ) / (Nat.nth Nat.Prime r : ℝ) := by positivity
          nlinarith
        have h2 : (1 + (1 : ℝ) / (2 * r + 3 : ℝ)) ^ 2 ≤ ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
          have hpos1 : (0 : ℝ) < 2 * (r : ℝ) + 3 := by positivity
          have hpos2 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          rw [show 1 + (1 : ℝ) / (2 * r + 3 : ℝ) = (2 * (r : ℝ) + 4) / (2 * (r : ℝ) + 3) by field_simp; ring]
          rw [div_pow, div_le_div_iff₀ (by positivity) hpos2]
          nlinarith
        exact le_trans h1 h2
      calc (∏ i ∈ Finset.range r, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))) ^ 2 *
              (1 + (1 : ℝ) / (Nat.nth Nat.Prime r : ℝ)) ^ 2
          ≤ ((96 / 35 : ℝ) ^ 2 * (((r : ℝ) + 1) / 5)) * (((r : ℝ) + 2) / ((r : ℝ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (96 / 35 : ℝ) ^ 2 * ((((r + 1 : ℕ) : ℝ) + 1) / 5) := by
            push_cast; field_simp; ring
  have h1 := htel r (by omega)
  have hcoef : (96 / 35 : ℝ) ^ 2 / 5 ≤ 2 := by norm_num
  have hrpos : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  nlinarith

private lemma large_r_case {k : ℕ} (hk : 0 < k) (hDlt : k / rad k < q k)
    (hr15 : 15 ≤ (k / rad k).primeFactors.card) :
    (2 : ℝ) ≤ (unitarySum k : ℝ) / (k : ℝ) := by
  set D := k / rad k
  set r := D.primeFactors.card
  set A := (Finset.range (q k)).filter Nat.Prime
  set B := D.primeFactors
  have hD_ge : 2 ^ (3 * r) ≤ D := by
    have h1 := prod_nth_ge_pow_two r hr15
    have h2 : ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i ≤ ∏ p ∈ D.primeFactors, p :=
      prod_nth_prime_le fun p hp => Nat.prime_of_mem_primeFactors hp
    have hDpos : 0 < D := Nat.pos_of_ne_zero fun h0 => by simp [r, D, h0] at hr15
    have h3 : ∏ p ∈ D.primeFactors, p ≤ D := Nat.le_of_dvd hDpos (rad_dvd hDpos)
    omega
  have hq_gt : 2 ^ (3 * r) + 1 ≤ q k := by omega
  have hA_ge : ((3 * (r : ℝ) + 1) / 4) ≤ ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ)) := by
    have hsub : (Finset.range (2 ^ (3 * r) + 1)).filter Nat.Prime ⊆ A :=
      Finset.filter_subset_filter _ (Finset.range_mono hq_gt)
    have h1 := harmonic_pow_two_ge (3 * r)
    have h2 := harmonic_le_prod_mul_sq (2 ^ (3 * r))
    have h3 := sum_inv_sq_le_two (2 ^ (3 * r))
    have hprod_nn : 0 ≤ ∏ p ∈ (Finset.range (2 ^ (3 * r) + 1)).filter Nat.Prime, (1 + (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have h4 : ((3 * (r : ℝ) + 1) / 2) ≤
        (∏ p ∈ (Finset.range (2 ^ (3 * r) + 1)).filter Nat.Prime, (1 + (1 : ℝ) / (p : ℝ))) * 2 := by
      have h1' : (3 * (r : ℝ) + 1) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ (3 * r) + 1), (1 : ℝ) / (n : ℝ) := by
        simpa [Nat.cast_mul] using h1
      nlinarith
    have h5 : (3 * (r : ℝ) + 1) / 4 ≤
        ∏ p ∈ (Finset.range (2 ^ (3 * r) + 1)).filter Nat.Prime, (1 + (1 : ℝ) / (p : ℝ)) := by linarith
    exact le_trans h5 (prod_ge_subset hsub fun p _ => by
      have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      linarith)
  have hB_sq : (∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ))) ^ 2 ≤ 2 * ((r : ℝ) + 1) := by
    have h1 : ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ i ∈ Finset.range r, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) :=
      prod_one_add_inv_le_nth fun p hp => Nat.prime_of_mem_primeFactors hp
    have h2 := denom_sq_le r (by omega)
    have hnn : 0 ≤ ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) := Finset.prod_nonneg fun p _ => by positivity
    nlinarith
  have hBA : B ⊆ A := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hDpos : 0 < D := Nat.pos_of_ne_zero fun h0 => by simp [r, D, h0] at hr15
    have hple : p ≤ D := Nat.le_of_dvd hDpos (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
  have hB_pos : (0 : ℝ) < ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p _ => by positivity
  have hsdiff : ∏ p ∈ A \ B, (1 + (1 : ℝ) / (p : ℝ)) =
      (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ))) / ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ)) :=
    prod_sdiff_eq_div hBA fun p _ => by positivity
  have hdiv_ge : (2 : ℝ) ≤ ∏ p ∈ A \ B, (1 + (1 : ℝ) / (p : ℝ)) := by
    rw [hsdiff, le_div_iff₀ hB_pos]
    have hrR : (15 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr15
    have hsq : (2 * ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ))) ^ 2 ≤ ((3 * (r : ℝ) + 1) / 4) ^ 2 := by
      have h1 : (2 * ∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ))) ^ 2 ≤ 8 * ((r : ℝ) + 1) := by nlinarith
      nlinarith
    have hA_nn : 0 ≤ (3 * (r : ℝ) + 1) / 4 := by positivity
    nlinarith
  exact le_trans hdiv_ge (unitary_ratio_ge_sdiff hk)

private lemma nth_prime_lt_of_count {i p : ℕ} (hp : p.Prime) (hi : i < Nat.count Nat.Prime p) :
    Nat.nth Nat.Prime i < p := by
  have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  rw [← hcnt]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hi

private lemma nth_prime_le_43 (i : ℕ) (hi : i < 14) : Nat.nth Nat.Prime i < 47 := by
  have hcount : Nat.count Nat.Prime 47 = 14 := by
    rw [Nat.count_eq_card_filter_range]; decide
  exact nth_prime_lt_of_count (by decide) (by omega)

private lemma nth_prime_le_11 (i : ℕ) (hi : i < 5) : Nat.nth Nat.Prime i < 13 := by
  have hcount : Nat.count Nat.Prime 13 = 5 := by
    rw [Nat.count_eq_card_filter_range]; decide
  exact nth_prime_lt_of_count (by decide) (by omega)

private lemma nth_prime_le_7 (i : ℕ) (hi : i < 4) : Nat.nth Nat.Prime i < 11 := by
  have hcount : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_eq_card_filter_range]; decide
  exact nth_prime_lt_of_count (by decide) (by omega)

private lemma nth_prime_le_5 (i : ℕ) (hi : i < 3) : Nat.nth Nat.Prime i < 7 := by
  have hcount : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]; decide
  exact nth_prime_lt_of_count (by decide) (by omega)

private lemma primorial_4 : 210 ≤ ∏ i ∈ Finset.range 4, Nat.nth Nat.Prime i := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, nth_prime_three]
  decide

private lemma primorial_5 : 2310 ≤ ∏ i ∈ Finset.range 5, Nat.nth Nat.Prime i := by
  rw [Finset.prod_range_succ]
  have h4 := nth_prime_ge_linear 4 (le_refl 4)
  exact Nat.mul_le_mul primorial_4 (by omega)

private lemma primorial_6 : 30030 ≤ ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i := by
  rw [Finset.prod_range_succ]
  have h5 := nth_prime_ge_linear 5 (by omega)
  exact Nat.mul_le_mul primorial_5 (by omega)

private lemma ineq_of_inA363082 {k : ℕ} (h : InA363082 k) :
    2 * k ≤ unitarySum k + sqfreeDivSum k := by
  obtain ⟨hk, hnsq, _, hlt⟩ := h
  set D := k / rad k
  have hD1 : 1 < D := div_rad_gt_one hk hnsq
  have hDlt : D < q k := by
    have hmul : D * rad k = k := Nat.div_mul_cancel (rad_dvd hk)
    nlinarith [rad_pos k]
  have hreal : (2 : ℝ) ≤ (unitarySum k : ℝ) / (k : ℝ) + (sqfreeDivSum k : ℝ) / (k : ℝ) := by
    by_cases hq73 : q k ≤ 73
    · exact small_q_case hk hD1 hDlt hq73
    · have hS_nn : (0 : ℝ) ≤ (sqfreeDivSum k : ℝ) / (k : ℝ) := by positivity
      suffices hu : (2 : ℝ) ≤ (unitarySum k : ℝ) / (k : ℝ) by linarith
      set r := D.primeFactors.card
      have hD_ge_prod : ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i ≤ D := by
        have h1 := prod_nth_prime_le (A := D.primeFactors) fun p hp => Nat.prime_of_mem_primeFactors hp
        have h2 : ∏ p ∈ D.primeFactors, p ≤ D := Nat.le_of_dvd (by omega) (rad_dvd (by omega))
        exact le_trans h1 h2
      by_cases hr3 : r ≤ 3
      · exact ratio_ge_two_of_list hk hDlt hr3 primes_7_73_spec.1
          (fun p hp => by
            have hs := primes_7_73_spec.2 p hp
            exact ⟨hs.1, by omega, fun i hi => lt_of_lt_of_le (nth_prime_le_5 i hi) hs.2.1⟩)
          check_7_73
      · by_cases hr4 : r ≤ 4
        · have hD210 : 210 ≤ D := le_trans (le_trans primorial_4 (by
            have hr4eq : r = 4 := by omega
            rw [hr4eq])) hD_ge_prod
          exact ratio_ge_two_of_list hk hDlt hr4 primes_11_149_spec.1
            (fun p hp => by
              have hs := primes_11_149_spec.2 p hp
              exact ⟨hs.1, by omega, fun i hi => lt_of_lt_of_le (nth_prime_le_7 i hi) hs.2.1⟩)
            check_11_149
        · by_cases hr5 : r ≤ 5
          · have hD2310 : 2310 ≤ D := le_trans (le_trans primorial_5 (by
              have hr5eq : r = 5 := by omega
              rw [hr5eq])) hD_ge_prod
            exact ratio_ge_two_of_list hk hDlt hr5 primes_13_233_spec.1
              (fun p hp => by
                have hs := primes_13_233_spec.2 p hp
                exact ⟨hs.1, by omega, fun i hi => lt_of_lt_of_le (nth_prime_le_11 i hi) hs.2.1⟩)
              check_13_233
          · by_cases hr14 : r ≤ 14
            · have hD30030 : 30030 ≤ D := by
                have hmono : ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i ≤
                    ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i := by
                  have hsub : Finset.range 6 ⊆ Finset.range r := Finset.range_mono (by omega)
                  have h1 : ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i =
                      (∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i) *
                      ∏ i ∈ Finset.range r \ Finset.range 6, Nat.nth Nat.Prime i := by
                    rw [← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
                  rw [h1]
                  have hpos : 1 ≤ ∏ i ∈ Finset.range r \ Finset.range 6, Nat.nth Nat.Prime i :=
                    Finset.one_le_prod' fun i _ => (Nat.prime_nth_prime i).pos
                  exact Nat.le_mul_of_pos_right _ hpos
                exact le_trans primorial_6 (le_trans hmono hD_ge_prod)
              exact ratio_ge_two_of_list hk hDlt hr14 primes_47_2791_spec.1
                (fun p hp => by
                  have hs := primes_47_2791_spec.2 p hp
                  exact ⟨hs.1, by omega, fun i hi => lt_of_lt_of_le (nth_prime_le_43 i hi) hs.2.1⟩)
                check_47_2791
            · exact large_r_case hk hDlt (show 15 ≤ r by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← add_div, le_div_iff₀ hk_pos] at hreal
  have hnat : (2 * k : ℕ) ≤ unitarySum k + sqfreeDivSum k := by
    exact_mod_cast hreal
  exact hnat

end OeisA363082Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363082.main := by
  intro k hk
  exact ⟨OeisA363082Proof.even_of_inA363082 hk, hk.2.1, OeisA363082Proof.ineq_of_inA363082 hk⟩
