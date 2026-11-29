import OMAStatements.S_oeis_a308828
import Mathlib

namespace OMA.P_oeis_a308828

open OMA.S_oeis_a308828

private def geom (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => a * geom a i + 1

private lemma geom_step (a k : ℕ) : a * geom a k + 1 = geom a k + a ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    change a * (a * geom a k + 1) + 1 = (a * geom a k + 1) + a ^ (k + 1)
    conv_lhs => rw [ih]
    rw [pow_succ']
    ring

private lemma geom_add (a i j : ℕ) : geom a (i + j) = geom a i + a ^ i * geom a j := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    rw [← Nat.add_assoc]
    change a * geom a (i + j) + 1 = geom a i + a ^ i * (a * geom a j + 1)
    rw [ih]
    linarith [geom_step a i]

private lemma geom_mul (a p m : ℕ) : geom a (p * m) = geom a p * geom (a ^ p) m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [Nat.mul_succ, geom_add, ih]
    change geom a p * geom (a ^ p) m + a ^ (p * m) * geom a p =
      geom a p * (a ^ p * geom (a ^ p) m + 1)
    rw [geom_step (a ^ p) m, mul_add, pow_mul]
    ring

private lemma geom_sum (a m : ℕ) : geom a m = ∑ j ∈ Finset.range m, a ^ j := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact geom_step a m

private lemma geom_mod_of_modeq_one {p a : ℕ} (ha : a ≡ 1 [MOD p]) (k : ℕ) :
    geom a k ≡ k [MOD p] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [geom]
    calc a * geom a k + 1 ≡ 1 * k + 1 [MOD p] := (ha.mul ih).add_right 1
      _ = k + 1 := by ring

private lemma lcg_eq_mod (n a c i : ℕ) : lcg n a c i = (c * geom a i) % n := by
  induction i with
  | zero => simp [lcg, geom]
  | succ i ih =>
    rw [lcg, ih, geom]
    calc (a * ((c * geom a i) % n) + c) % n
        = (a * (c * geom a i) + c) % n := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (c * (a * geom a i + 1)) % n := by ring_nf

private lemma lcg_mod_dvd {d n a c : ℕ} (hd : d ∣ n) (i : ℕ) :
    lcg n a c i % d = lcg d a c i := by
  rw [lcg_eq_mod, lcg_eq_mod, Nat.mod_mod_of_dvd _ hd]

private def IsFull (n a c : ℕ) : Prop :=
  ∀ r < n, ∃ i ∈ Finset.Icc 1 n, lcg n a c i = r

private def IsHD (n a c : ℕ) : Prop :=
  Nat.Coprime c n ∧ (∀ p ∈ n.primeFactors, a ≡ 1 [MOD p]) ∧ (4 ∣ n → a ≡ 1 [MOD 4])

private lemma coprime_of_isFull {n a c : ℕ} (hn : 1 ≤ n) (hf : IsFull n a c) :
    Nat.Coprime c n := by
  by_cases hn1 : n = 1
  · subst hn1; exact Nat.coprime_one_right c
  · obtain ⟨i, _, hi⟩ := hf 1 (by omega)
    rw [lcg_eq_mod] at hi
    set d := Nat.gcd c n
    have hdc : d ∣ c := Nat.gcd_dvd_left c n
    have hdn : d ∣ n := Nat.gcd_dvd_right c n
    have hd1 : d ∣ (c * geom a i) % n :=
      (Nat.dvd_mod_iff hdn).mpr (dvd_mul_of_dvd_left hdc _)
    rw [hi] at hd1
    exact Nat.eq_one_of_dvd_one hd1

private lemma lcg_periodic_of_isFull {n a c : ℕ} (hn : 1 ≤ n) (hf : IsFull n a c) :
    lcg n a c n = 0 := by
  have hcard : ((Finset.Icc 1 n).image (lcg n a c)).card = n := by
    have hsub : Finset.range n ⊆ (Finset.Icc 1 n).image (lcg n a c) := by
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨i, hi, hir⟩ := hf r hr
      exact Finset.mem_image.mpr ⟨i, hi, hir⟩
    have hsub2 : (Finset.Icc 1 n).image (lcg n a c) ⊆ Finset.range n := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      cases i with
      | zero => omega
      | succ k =>
        rw [Finset.mem_range, lcg]
        exact Nat.mod_lt _ (by omega)
    have heq : (Finset.Icc 1 n).image (lcg n a c) = Finset.range n :=
      Finset.Subset.antisymm hsub2 hsub
    rw [heq, Finset.card_range]
  have hinj : Set.InjOn (lcg n a c) (Finset.Icc 1 n : Set ℕ) := by
    apply Finset.injOn_of_card_image_eq
    rw [hcard, Nat.card_Icc]
    omega
  obtain ⟨i, hi, hi0⟩ := hf 0 (by omega)
  rw [Finset.mem_Icc] at hi
  by_contra hne
  have hilt : i < n := by
    by_contra hge
    have : i = n := by omega
    rw [this] at hi0
    exact hne hi0
  have hi1 : i + 1 ∈ (Finset.Icc 1 n : Set ℕ) := by
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 n : Set ℕ) := by
    simp only [Finset.coe_Icc, Set.mem_Icc]; omega
  have heq : lcg n a c (i + 1) = lcg n a c 1 := by
    rw [lcg, hi0, lcg, lcg]
  have := hinj hi1 h1mem heq
  omega

private lemma lcg_add_n_of_zero {n a c : ℕ} (h0 : lcg n a c n = 0) (k : ℕ) :
    lcg n a c (n + k) = lcg n a c k := by
  induction k with
  | zero => simpa [lcg] using h0
  | succ k ih =>
    rw [← Nat.add_assoc, lcg, lcg, ih]

private lemma modeq_prime_of_isFull {n a c p : ℕ} (hn : 1 ≤ n) (hf : IsFull n a c)
    (hp : p ∈ n.primeFactors) : a ≡ 1 [MOD p] := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hne
  have ha1 : (a : ZMod p) ≠ 1 := by
    intro h
    apply hne
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    simpa using h
  have hsub : (a : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr ha1
  let x0 : ZMod p := -(c : ZMod p) * ((a : ZMod p) - 1)⁻¹
  have hfix : (a : ZMod p) * x0 + (c : ZMod p) = x0 := by
    have hmul : ((a : ZMod p) - 1) * x0 = -(c : ZMod p) := by
      dsimp [x0]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hsub, mul_one]
    linear_combination hmul
  have hlcg_step : ∀ k : ℕ, (lcg n a c (k + 1) : ZMod p) =
      (a : ZMod p) * (lcg n a c k : ZMod p) + (c : ZMod p) := by
    intro k
    have h1 : lcg n a c (k + 1) % p = (a * lcg n a c k + c) % p := by
      rw [lcg, Nat.mod_mod_of_dvd _ hp_dvd]
    have h2 := congrArg (Nat.cast : ℕ → ZMod p) h1
    simp only [ZMod.natCast_mod] at h2
    push_cast at h2
    exact h2
  have hx0lt : x0.val < n := lt_of_lt_of_le (ZMod.val_lt x0) (Nat.le_of_dvd (by omega) hp_dvd)
  obtain ⟨i, hi, hix⟩ := hf x0.val hx0lt
  have hix_mod : (lcg n a c i : ZMod p) = x0 := by
    rw [hix, ZMod.natCast_zmod_val]
  have hconst : ∀ j : ℕ, (lcg n a c (i + j) : ZMod p) = x0 := by
    intro j
    induction j with
    | zero => simpa using hix_mod
    | succ j ih =>
      rw [← Nat.add_assoc, hlcg_step, ih, hfix]
  let y0 : ZMod p := x0 + 1
  have hy0lt : y0.val < n := lt_of_lt_of_le (ZMod.val_lt y0) (Nat.le_of_dvd (by omega) hp_dvd)
  obtain ⟨j, hj, hjy⟩ := hf y0.val hy0lt
  rw [Finset.mem_Icc] at hi hj
  have hper := lcg_periodic_of_isFull hn hf
  have hshift : lcg n a c (n + j) = lcg n a c j := lcg_add_n_of_zero hper j
  have hle : i ≤ n + j := by omega
  have hconst_j : (lcg n a c (n + j) : ZMod p) = x0 := by
    have := hconst (n + j - i)
    rwa [Nat.add_sub_cancel' hle] at this
  rw [hshift, hjy, ZMod.natCast_zmod_val] at hconst_j
  have : (1 : ZMod p) = 0 := by
    dsimp [y0] at hconst_j
    linear_combination hconst_j
  exact one_ne_zero this

private lemma modeq_four_of_isFull {n a c : ℕ} (hn : 1 ≤ n) (hf : IsFull n a c)
    (h4 : 4 ∣ n) : a ≡ 1 [MOD 4] := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, by omega⟩
  have ha2 : a ≡ 1 [MOD 2] := modeq_prime_of_isFull hn hf h2mem
  have hcop : Nat.Coprime c n := coprime_of_isFull hn hf
  by_contra hne
  have ha3 : a % 4 = 3 := by
    rw [Nat.ModEq] at ha2 hne
    omega
  have hlcg4 : ∀ k : ℕ, lcg 4 a c k = 0 ∨ lcg 4 a c k = c % 4 := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rcases ih with h0 | hc
      · right; rw [lcg, h0]; simp
      · left; rw [lcg, hc]
        have : (a * (c % 4) + c) % 4 = ((a % 4) * (c % 4) + (c % 4)) % 4 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          simp [Nat.add_mod]
        rw [this, ha3]
        omega
  have h2lt : 2 < n := lt_of_lt_of_le (by omega) (Nat.le_of_dvd (by omega) h4)
  obtain ⟨i, _, hi⟩ := hf 2 h2lt
  have hmod : lcg 4 a c i = 2 := by
    rw [← lcg_mod_dvd h4 i, hi]
  rcases hlcg4 i with h0 | hc
  · omega
  · have hc2 : c % 4 = 2 := by omega
    have h2c : 2 ∣ c := by omega
    have h2n : 2 ∣ n := (by decide : 2 ∣ 4).trans h4
    have h21 : 2 ∣ 1 := by
      have := Nat.dvd_gcd h2c h2n
      rwa [hcop] at this
    exact absurd (Nat.le_of_dvd (by omega) h21) (by omega)

private lemma isHD_of_isFull {n a c : ℕ} (hn : 1 ≤ n) (hf : IsFull n a c) :
    IsHD n a c :=
  ⟨coprime_of_isFull hn hf,
   fun p hp => modeq_prime_of_isFull hn hf hp,
   fun h4 => modeq_four_of_isFull hn hf h4⟩

/-- For odd prime `p` and `a ≡ 1 [MOD p]`, `geom a p ≡ p [MOD p^2]`. -/
private lemma geom_prime_mod_sq {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : a ≡ 1 [MOD p]) :
    geom a p ≡ p [MOD p ^ 2] := by
  have ha_mod : a % p = 1 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at ha
    exact ha
  have ha_eq : a = 1 + p * (a / p) := by
    have := Nat.div_add_mod a p
    omega
  set t := a / p
  have hpow : ∀ j : ℕ, a ^ j ≡ 1 + j * p * t [MOD p ^ 2] := by
    intro j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      calc a ^ (j + 1)
          = a ^ j * a := pow_succ a j
        _ = a ^ j * (1 + p * t) := by rw [ha_eq]
        _ ≡ (1 + j * p * t) * (1 + p * t) [MOD p ^ 2] := ih.mul_right _
        _ = 1 + (j + 1) * p * t + j * t ^ 2 * p ^ 2 := by ring
        _ ≡ 1 + (j + 1) * p * t [MOD p ^ 2] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  rw [geom_sum a p]
  have hsum_mod : (∑ j ∈ Finset.range p, a ^ j) ≡
      (∑ j ∈ Finset.range p, (1 + j * p * t)) [MOD p ^ 2] := by
    have : ∀ s : Finset ℕ, (∑ j ∈ s, a ^ j) ≡ (∑ j ∈ s, (1 + j * p * t)) [MOD p ^ 2] := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (hpow x).add ih
    exact this (Finset.range p)
  have hsum_eval : ∑ j ∈ Finset.range p, (1 + j * p * t) =
      p + (∑ j ∈ Finset.range p, j) * p * t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.sum_mul, ← Finset.sum_mul]
  have htri : p ∣ ∑ j ∈ Finset.range p, j := by
    have h2 : 2 * ∑ j ∈ Finset.range p, j = p * (p - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have hodd : ¬ (2 ∣ p) := by
      intro h2p
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      omega
    have h2sub : 2 ∣ p - 1 := by omega
    rcases h2sub with ⟨q, hq⟩
    have h2' : 2 * ∑ j ∈ Finset.range p, j = 2 * (p * q) := by
      rw [h2, hq]; ring
    exact ⟨q, by omega⟩
  rcases htri with ⟨q, hq⟩
  rw [hsum_eval, hq] at hsum_mod
  have hsq : p + p * q * p * t = p + q * t * p ^ 2 := by ring
  rw [hsq] at hsum_mod
  exact hsum_mod.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])

/-- Key lifting lemma: if `a ≡ 1 [MOD p]` (and `a ≡ 1 [MOD 4]` when `p = 2, e ≥ 2`),
then `p ^ e ∣ geom a k → p ^ e ∣ k`. -/
private lemma prime_pow_dvd_of_dvd_geom {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, 1 ≤ e → ∀ a k : ℕ,
      a ≡ 1 [MOD p] → (p = 2 → 2 ≤ e → a ≡ 1 [MOD 4]) →
      p ^ e ∣ geom a k → p ^ e ∣ k := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro _ a k ha ha4 hdvd
    by_cases he0 : e = 0
    · subst he0
      simp only [zero_add, pow_one] at hdvd ⊢
      have hgeom_mod := geom_mod_of_modeq_one ha k
      exact Nat.dvd_iff_mod_eq_zero.mpr (by
        rw [← hgeom_mod]
        exact Nat.dvd_iff_mod_eq_zero.mp hdvd)
    · have he1 : 1 ≤ e := by omega
      have hdvd_p : p ∣ geom a k := (dvd_pow_self p (by omega)).trans hdvd
      have hp_dvd_k : p ∣ k := by
        have hgeom_mod := geom_mod_of_modeq_one ha k
        exact Nat.dvd_iff_mod_eq_zero.mpr (by
          rw [← hgeom_mod]
          exact Nat.dvd_iff_mod_eq_zero.mp hdvd_p)
      rcases hp_dvd_k with ⟨m, rfl⟩
      rw [geom_mul] at hdvd
      have hgp_mod : geom a p ≡ p [MOD p ^ 2] := by
        by_cases hp2 : p = 2
        · subst hp2
          have h4 := ha4 rfl (by omega)
          change (a * (a * 0 + 1) + 1) ≡ 2 [MOD 2 ^ 2]
          simp only [mul_zero, zero_add, mul_one]
          exact h4.add_right 1
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          exact geom_prime_mod_sq hp hp3 ha
      have hgp_dvd : p ∣ geom a p := by
        have h1 : p ∣ p ^ 2 := by rw [sq]; exact dvd_mul_right p p
        have h2 : geom a p ≡ p [MOD p] := hgp_mod.of_dvd h1
        exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [h2, Nat.mod_self])
      rcases hgp_dvd with ⟨u, hu⟩
      have hu_ndvd : ¬ (p ∣ u) := by
        intro hpu
        rcases hpu with ⟨v, rfl⟩
        have hsq : p ^ 2 ∣ geom a p := ⟨v, by rw [hu]; ring⟩
        have h0 : p % p ^ 2 = 0 := by
          rw [← hgp_mod]
          exact Nat.dvd_iff_mod_eq_zero.mp hsq
        have hlt : p < p ^ 2 := by
          have := hp.one_lt
          nlinarith
        rw [Nat.mod_eq_of_lt hlt] at h0
        exact hp.ne_zero h0
      have hu_cop : Nat.Coprime u (p ^ e) :=
        ((hp.coprime_iff_not_dvd.mpr hu_ndvd).symm).pow_right e
      rw [hu, pow_succ'] at hdvd
      have hdvd' : p ^ e ∣ u * geom (a ^ p) m :=
        Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [mul_assoc] at hdvd)
      have hdvd_m : p ^ e ∣ geom (a ^ p) m := hu_cop.symm.dvd_of_dvd_mul_left hdvd'
      have hap : a ^ p ≡ 1 [MOD p] := by simpa using ha.pow p
      have hap4 : p = 2 → 2 ≤ e → a ^ p ≡ 1 [MOD 4] := by
        intro hp2 _
        simpa using (ha4 hp2 (by omega)).pow p
      have hpe_m : p ^ e ∣ m := ih he1 (a ^ p) m hap hap4 hdvd_m
      rw [pow_succ']
      exact mul_dvd_mul_left p hpe_m

private lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ s, f p ∣ k) :
    (∏ p ∈ s, f p) ∣ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h1 : f p ∣ k := hdvd p (Finset.mem_insert_self p s)
    have h2 : (∏ q ∈ s, f q) ∣ k :=
      ih (fun q hq r hr hqr =>
        hcop q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr) hqr)
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hc : Nat.Coprime (f p) (∏ q ∈ s, f q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hcop p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private lemma isFull_of_isHD {n a c : ℕ} (hn : 1 ≤ n) (hhd : IsHD n a c) :
    IsFull n a c := by
  rcases hhd with ⟨hcop_c, hmod_p, hmod_4⟩
  have hcop_a : Nat.Coprime a n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := hp_dvd.trans (Nat.gcd_dvd_left a n)
    have hpn : p ∣ n := hp_dvd.trans (Nat.gcd_dvd_right a n)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, by omega⟩
    have ha1 : a ≡ 1 [MOD p] := hmod_p p hpmem
    have h0 : 1 % p = 0 := by
      rw [← ha1]
      exact Nat.dvd_iff_mod_eq_zero.mp hpa
    rw [Nat.mod_eq_of_lt hp_prime.one_lt] at h0
    omega
  have hdvd_imp : ∀ k : ℕ, n ∣ geom a k → n ∣ k := by
    intro k hk
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (by omega)
    rw [← hprod]
    apply prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      set e := n.factorization p
      have he1 : 1 ≤ e :=
        (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega : n ≠ 0)).mp
          (Nat.dvd_of_mem_primeFactors hp)
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have h4imp : p = 2 → 2 ≤ e → a ≡ 1 [MOD 4] := by
        intro hp2 he2
        apply hmod_4
        have : 4 ∣ p ^ e := by
          rw [hp2]
          exact Nat.pow_dvd_pow 2 he2
        exact this.trans hpe_dvd
      exact prime_pow_dvd_of_dvd_geom hp_prime e he1 a k (hmod_p p hp) h4imp (hpe_dvd.trans hk)
  have hinj : Set.InjOn (lcg n a c) (Finset.Icc 1 n : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    by_contra hne
    have hlt : i < j := by omega
    rw [lcg_eq_mod, lcg_eq_mod] at hij
    have hmod_c : c * geom a i ≡ c * geom a j [MOD n] := hij
    have hmod_g : geom a i ≡ geom a j [MOD n] :=
      Nat.ModEq.cancel_left_of_coprime hcop_c.symm hmod_c
    have hadd : geom a j = geom a i + a ^ i * geom a (j - i) := by
      rw [← geom_add, Nat.add_sub_cancel' hle]
    rw [hadd] at hmod_g
    have h0 : 0 ≡ a ^ i * geom a (j - i) [MOD n] := by
      have h1 : geom a i + 0 ≡ geom a i + a ^ i * geom a (j - i) [MOD n] := by
        simpa using hmod_g
      exact Nat.ModEq.add_left_cancel' (geom a i) h1
    have hndvd_prod : n ∣ a ^ i * geom a (j - i) :=
      Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using h0.symm)
    have hndvd_g : n ∣ geom a (j - i) := (hcop_a.pow_left i).symm.dvd_of_dvd_mul_left hndvd_prod
    have hndvd_diff : n ∣ j - i := hdvd_imp (j - i) hndvd_g
    have hle_diff : n ≤ j - i := Nat.le_of_dvd (by omega) hndvd_diff
    omega
  have hsub : (Finset.Icc 1 n).image (lcg n a c) ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    cases i with
    | zero => omega
    | succ k => rw [Finset.mem_range, lcg]; exact Nat.mod_lt _ (by omega)
  have hcard : ((Finset.Icc 1 n).image (lcg n a c)).card = (Finset.range n).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range]
    omega
  have heq : (Finset.Icc 1 n).image (lcg n a c) = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r hr
  have : r ∈ (Finset.Icc 1 n).image (lcg n a c) := by
    rw [heq, Finset.mem_range]; exact hr
  exact Finset.mem_image.mp this

private def M (n : ℕ) : ℕ :=
  if 4 ∣ n then 2 * ∏ p ∈ n.primeFactors, p else ∏ p ∈ n.primeFactors, p

private lemma M_pos {n : ℕ} : 0 < M n := by
  unfold M
  have hprod : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> omega

private lemma M_dvd {n : ℕ} (hn : 1 ≤ n) : M n ∣ n := by
  unfold M
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  split_ifs with h4
  · conv_rhs => rw [← hprod_eq]
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, by omega⟩
    have h2e : 2 ≤ n.factorization 2 := by
      have h4_eq : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4_eq] at h4
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4
    rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h2mem, ← mul_assoc]
    apply mul_dvd_mul
    · have : 2 * 2 = 2 ^ 2 := by norm_num
      rw [this]
      exact Nat.pow_dvd_pow 2 h2e
    · apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hp_prime := Nat.prime_of_mem_primeFactors hpm
      have he1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega)).mp
          (Nat.dvd_of_mem_primeFactors hpm)
      exact dvd_pow_self p (by omega)
  · conv_rhs => rw [← hprod_eq]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ n.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)
    exact dvd_pow_self p (by omega)

private lemma div_M_eq_a003557 {n : ℕ} (hn : 1 ≤ n) :
    n / M n = a003557 (n / Nat.gcd n 2) := by
  unfold a003557 M
  by_cases h2 : 2 ∣ n
  · have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right h2
    rw [hgcd]
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4]
      have h2_half : 2 ∣ n / 2 := by
        rcases h4 with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      have hpf : (n / 2).primeFactors = n.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hd, _⟩
          exact ⟨hp, hd.trans (Nat.div_dvd_of_dvd h2), by omega⟩
        · rintro ⟨hp, hd, _⟩
          refine ⟨hp, ?_, by omega⟩
          by_cases hp2 : p = 2
          · rwa [hp2]
          · have hcop : Nat.Coprime p 2 :=
              (Nat.coprime_primes hp Nat.prime_two).mpr hp2
            have hmul : p ∣ 2 * (n / 2) := by rwa [Nat.mul_div_cancel' h2]
            exact hcop.dvd_of_dvd_mul_left hmul
      rw [hpf, Nat.div_div_eq_div_mul]
    · rw [if_neg h4]
      have h2_ndvd : ¬ (2 ∣ n / 2) := by
        intro h
        apply h4
        rcases h with ⟨k, hk⟩
        exact ⟨k, by have := Nat.mul_div_cancel' h2; omega⟩
      have hpf : n.primeFactors = insert 2 (n / 2).primeFactors := by
        ext p
        simp only [Finset.mem_insert, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hd, _⟩
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · right
            have hcop : Nat.Coprime p 2 :=
              (Nat.coprime_primes hp Nat.prime_two).mpr hp2
            have hmul : p ∣ 2 * (n / 2) := by rwa [Nat.mul_div_cancel' h2]
            exact ⟨hp, hcop.dvd_of_dvd_mul_left hmul, by omega⟩
        · rintro (rfl | ⟨hp, hd, _⟩)
          · exact ⟨Nat.prime_two, h2, by omega⟩
          · exact ⟨hp, hd.trans (Nat.div_dvd_of_dvd h2), by omega⟩
      have h2not : 2 ∉ (n / 2).primeFactors := by
        intro hm
        exact h2_ndvd (Nat.dvd_of_mem_primeFactors hm)
      rw [hpf, Finset.prod_insert h2not, Nat.div_div_eq_div_mul]
  · have h4 : ¬ (4 ∣ n) := fun h => h2 ((by decide : 2 ∣ 4).trans h)
    have hgcd : Nat.gcd n 2 = 1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    rw [if_neg h4, hgcd, Nat.div_one]

private lemma modeq_M_iff {n a : ℕ} (hn : 1 ≤ n) :
    ((∀ p ∈ n.primeFactors, a ≡ 1 [MOD p]) ∧ (4 ∣ n → a ≡ 1 [MOD 4])) ↔
      a ≡ 1 [MOD M n] := by
  unfold M
  constructor
  · rintro ⟨hp_all, h4_imp⟩
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ a ≡ 1 [MOD p]) →
        a ≡ 1 [MOD ∏ p ∈ s, p] := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact Nat.modEq_one
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hpp := (hs p (Finset.mem_insert_self p s)).1
        have hpa := (hs p (Finset.mem_insert_self p s)).2
        have ihs := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          have hqp := (hs q (Finset.mem_insert_of_mem hq)).1
          exact (Nat.coprime_primes hpp hqp).mpr (fun h => hp (h ▸ hq))
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hpa, ihs⟩
    split_ifs with h4
    · have h2mem : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, by omega⟩
      rw [← Finset.mul_prod_erase _ _ h2mem, ← mul_assoc]
      have h4_eq : 2 * 2 = 4 := by norm_num
      rw [h4_eq]
      have hodd_mod : a ≡ 1 [MOD ∏ p ∈ n.primeFactors.erase 2, p] :=
        hprod_dvd _ fun q hq =>
          ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq),
           hp_all q (Finset.mem_of_mem_erase hq)⟩
      have hcop4 : Nat.Coprime 4 (∏ p ∈ n.primeFactors.erase 2, p) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
        have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hq
        have : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr hqne2.symm
        exact (by norm_num : (4 : ℕ) = 2 ^ 2) ▸ this.pow_left 2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop4).mp ⟨h4_imp h4, hodd_mod⟩
    · exact hprod_dvd _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hp_all p hp⟩
  · intro hM
    split_ifs at hM with h4
    · refine ⟨fun p hp => hM.of_dvd ((Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ 2)),
        fun _ => ?_⟩
      have h2mem : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, by omega⟩
      have h4dvd : 4 ∣ 2 * ∏ p ∈ n.primeFactors, p := by
        rw [← Finset.mul_prod_erase _ _ h2mem, ← mul_assoc]
        exact dvd_mul_right 4 _
      exact hM.of_dvd h4dvd
    · exact ⟨fun p hp => hM.of_dvd (Finset.dvd_prod_of_mem _ hp), fun h => absurd h h4⟩

private lemma card_modeq_one {n m : ℕ} (hm : 0 < m) (hdvd : m ∣ n) :
    ((Finset.range n).filter fun a => a ≡ 1 [MOD m]).card = n / m := by
  have hbij : ((Finset.range (n / m)).image fun j => j * m + 1 % m) =
      (Finset.range n).filter fun a => a ≡ 1 [MOD m] := by
    ext a
    rw [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    simp only [Finset.mem_range, Nat.ModEq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : 1 % m < m := Nat.mod_lt 1 hm
        have h2 : (j + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m hj
        have h3 : (n / m) * m = n := Nat.div_mul_cancel hdvd
        nlinarith
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_mod]
    · rintro ⟨hlt, hmod⟩
      refine ⟨a / m, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_div_cancel' hdvd])
      · rw [← hmod, mul_comm, Nat.div_add_mod]
  rw [← hbij, Finset.card_image_of_injective]
  · exact Finset.card_range (n / m)
  · intro j1 j2 h
    dsimp at h
    exact Nat.eq_of_mul_eq_mul_right hm (by omega)

private lemma lcg_inj_on_HD {n : ℕ} :
    ∀ x y : ℕ × ℕ,
      x.1 < n → x.2 < n → IsHD n x.1 x.2 →
      y.1 < n → y.2 < n → IsHD n y.1 y.2 →
      lcg n x.1 x.2 = lcg n y.1 y.2 → x = y := by
  rintro ⟨a1, c1⟩ ⟨a2, c2⟩ ha1 hc1 hhd1 ha2 hc2 _ heq
  have h1 := congrFun heq 1
  simp only [lcg, mul_zero, zero_add, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1
  subst h1
  have h2 := congrFun heq 2
  simp only [lcg, mul_zero, zero_add, Nat.mod_eq_of_lt hc1] at h2
  have hmod : a1 * c1 + c1 ≡ a2 * c1 + c1 [MOD n] := h2
  have hmod' : a1 * c1 ≡ a2 * c1 [MOD n] := Nat.ModEq.add_right_cancel' c1 hmod
  have hmod'' : a1 ≡ a2 [MOD n] := Nat.ModEq.cancel_right_of_coprime hhd1.1.symm hmod'
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod''
  subst hmod''
  rfl

private theorem main_proof (n : ℕ) (hn : 1 ≤ n) :
    a n = n.totient * a003557 (n / Nat.gcd n 2) := by
  classical
  let S_a : Finset ℕ := (Finset.range n).filter fun a => a ≡ 1 [MOD M n]
  let S_c : Finset ℕ := (Finset.range n).filter fun c => Nat.Coprime c n
  let S_ac : Finset (ℕ × ℕ) := S_a ×ˢ S_c
  have hset : {f : ℕ → ℕ | ∃ a < n, ∃ c < n, f = lcg n a c ∧
      ∀ r < n, ∃ i ∈ Finset.Icc 1 n, f i = r} =
      ((S_ac.image fun p => lcg n p.1 p.2) : Set (ℕ → ℕ)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, S_ac, Finset.mem_product,
      S_a, S_c, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, c, hc, rfl, hfull⟩
      have hhd := isHD_of_isFull hn hfull
      exact ⟨(a, c), ⟨⟨ha, (modeq_M_iff hn).mp ⟨hhd.2.1, hhd.2.2⟩⟩, ⟨hc, hhd.1⟩⟩, rfl⟩
    · rintro ⟨⟨a, c⟩, ⟨⟨ha, hM⟩, ⟨hc, hcop⟩⟩, rfl⟩
      have hhd : IsHD n a c := ⟨hcop, ((modeq_M_iff hn).mpr hM).1, ((modeq_M_iff hn).mpr hM).2⟩
      exact ⟨a, ha, c, hc, rfl, isFull_of_isHD hn hhd⟩
  rw [a, hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => lcg n p.1 p.2) (S_ac : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S_ac, Finset.mem_product, S_a, S_c,
      Finset.mem_filter, Finset.mem_range] at hx hy
    have hhd1 : IsHD n x.1 x.2 :=
      ⟨hx.2.2, ((modeq_M_iff hn).mpr hx.1.2).1, ((modeq_M_iff hn).mpr hx.1.2).2⟩
    have hhd2 : IsHD n y.1 y.2 :=
      ⟨hy.2.2, ((modeq_M_iff hn).mpr hy.1.2).1, ((modeq_M_iff hn).mpr hy.1.2).2⟩
    exact lcg_inj_on_HD x y hx.1.1 hx.2.1 hhd1 hy.1.1 hy.2.1 hhd2 hxy
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  have hcard_a : S_a.card = n / M n := card_modeq_one M_pos (M_dvd hn)
  have hcard_c : S_c.card = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext c
    simp [S_c, Nat.coprime_comm]
  rw [hcard_a, hcard_c, div_M_eq_a003557 hn, mul_comm]

end OMA.P_oeis_a308828

theorem OMA.solution : type_of% @OMA.S_oeis_a308828.main :=
  OMA.P_oeis_a308828.main_proof
