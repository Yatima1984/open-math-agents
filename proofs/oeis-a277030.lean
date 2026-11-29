import OMAStatements.S_oeis_a277030
import Mathlib

namespace OMA.P_oeis_a277030

open OMA.S_oeis_a277030

private def P (n m : ℕ) : Prop :=
  ∀ b : ℤ, (b : ZMod n) ^ Nat.totient n = (b : ZMod n) ^ m

private lemma carmichael_pos {n : ℕ} (hn : 1 ≤ n) : 0 < carmichael n := by
  have : NeZero n := ⟨by omega⟩
  rw [carmichael]
  exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite)

private lemma carmichael_dvd_totient {n : ℕ} (hn : 1 ≤ n) :
    carmichael n ∣ Nat.totient n := by
  have : NeZero n := ⟨by omega⟩
  rw [carmichael]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  rw [← ZMod.card_units_eq_totient n]
  exact pow_card_eq_one

private lemma carmichael_dvd_of_P {n m : ℕ} (hn : 2 ≤ n) (hm : P n m) :
    carmichael n ∣ m := by
  have : NeZero n := ⟨by omega⟩
  rw [carmichael]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  have h1 : u ^ Nat.totient n = 1 := by
    rw [← ZMod.card_units_eq_totient n]
    exact pow_card_eq_one
  have hb := hm ((u : ZMod n).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hb
  have hcast : ((u ^ Nat.totient n : (ZMod n)ˣ) : ZMod n) = ((u ^ m : (ZMod n)ˣ) : ZMod n) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hb
  rw [h1, Units.val_one] at hcast
  exact Units.ext hcast.symm

private lemma pos_of_P {n m : ℕ} (hn : 2 ≤ n) (hm : P n m) : 0 < m := by
  by_contra h
  have hm0 : m = 0 := by omega
  subst hm0
  have hb := hm 0
  have htot : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  simp only [Int.cast_zero, zero_pow (Nat.ne_of_gt htot), pow_zero] at hb
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  exact zero_ne_one hb

private lemma carmichael_le_a {n : ℕ} (hn : 2 ≤ n) : carmichael n ≤ a n := by
  have hne : {m : ℕ | P n m}.Nonempty := ⟨Nat.totient n, fun _ => rfl⟩
  have hmem : P n (a n) := Nat.sInf_mem hne
  exact Nat.le_of_dvd (pos_of_P hn hmem) (carmichael_dvd_of_P hn hmem)

private lemma a_le_of_P {n m : ℕ} (hm : P n m) : a n ≤ m :=
  Nat.sInf_le hm

/-- If `d ∣ n` with `Nat.Coprime d (n / d)`, then `carmichael d ∣ carmichael n`. -/
private lemma carmichael_dvd_of_coprime_dvd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hdvd : d ∣ n) (hcop : Nat.Coprime d (n / d)) :
    carmichael d ∣ carmichael n := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hnk : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have : NeZero (n / d) := ⟨by
    intro h0
    rw [h0, mul_zero] at hnk
    omega⟩
  rw [carmichael]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  let e : ZMod n ≃+* ZMod d × ZMod (n / d) :=
    (ZMod.ringEquivCongr hnk.symm).trans (ZMod.chineseRemainder hcop)
  let u_pair : (ZMod d × ZMod (n / d))ˣ := MulEquiv.prodUnits.symm (u, 1)
  let v : (ZMod n)ˣ := Units.map e.symm.toMonoidHom u_pair
  have hv : v ^ carmichael n = 1 := Monoid.pow_exponent_eq_one v
  have hv' : (Units.map e.toMonoidHom v) ^ carmichael n = 1 := by
    rw [← map_pow, hv, map_one]
  have hev : Units.map e.toMonoidHom v = u_pair := by
    ext
    · change (e (e.symm (u_pair : ZMod d × ZMod (n / d)))).1 = (u_pair : ZMod d × ZMod (n / d)).1
      simp
    · change (e (e.symm (u_pair : ZMod d × ZMod (n / d)))).2 = (u_pair : ZMod d × ZMod (n / d)).2
      simp
  rw [hev] at hv'
  have h1 : (MulEquiv.prodUnits (u_pair ^ carmichael n)).1 = 1 := by
    rw [hv', map_one, Prod.fst_one]
  simpa [u_pair] using h1

private lemma two_pow_pred_ge (e : ℕ) (he : 1 ≤ e) : e ≤ 2 ^ (e - 1) := by
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hj := ih (by omega)
      simp only [Nat.add_sub_cancel] at hj ⊢
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega

private lemma le_totient_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    e ≤ Nat.totient (p ^ e) := by
  rw [Nat.totient_prime_pow hp he]
  have h1 : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le (e - 1)
  have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h3 : e ≤ 2 ^ (e - 1) := two_pow_pred_ge e he
  nlinarith

/-- Sufficient condition for `P n m`: `carmichael n ∣ m` and every prime power exponent `e ≤ m`. -/
private lemma P_of_carmichael_dvd {n m : ℕ} (hn : 2 ≤ n)
    (hcarm : carmichael n ∣ m)
    (hexp : ∀ p ∈ n.primeFactors, n.factorization p ≤ m) :
    P n m := by
  intro b
  rw [← sub_eq_zero]
  have : NeZero n := ⟨by omega⟩
  have hcast : ((b ^ Nat.totient n - b ^ m : ℤ) : ZMod n) =
      (b : ZMod n) ^ Nat.totient n - (b : ZMod n) ^ m := by push_cast; rfl
  rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hprod_nat : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hprod : (n : ℤ) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℤ) := by
    rw [← Nat.cast_prod, hprod_nat]
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hcop : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    exact Nat.isCoprime_iff_coprime.mpr hcop
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p with he_def
    have he_pos : 1 ≤ e := by
      have := Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega : n ≠ 0)
      exact this.mp (Nat.dvd_of_mem_primeFactors hp)
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hcop : Nat.Coprime (p ^ e) (n / p ^ e) :=
      (Nat.coprime_ordCompl hp_prime (by omega)).pow_left e
    have hpe_ge1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp_prime.pos
    have : NeZero (p ^ e) := ⟨by omega⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    by_cases hdiv : (p : ℤ) ∣ b
    · rcases hdiv with ⟨c, rfl⟩
      have hm_ge : e ≤ m := hexp p hp
      have htot_ge : e ≤ Nat.totient n := by
        have h1 : e ≤ Nat.totient (p ^ e) := le_totient_prime_pow hp_prime he_pos
        have h2 : Nat.totient (p ^ e) ∣ Nat.totient n := Nat.totient_dvd_of_dvd hpe_dvd
        have h3 : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
        exact h1.trans (Nat.le_of_dvd h3 h2)
      have hzero : ∀ k : ℕ, e ≤ k → (((p : ℤ) * c : ℤ) : ZMod (p ^ e)) ^ k = 0 := by
        intro k hk
        have : (((p : ℤ) * c : ℤ) : ZMod (p ^ e)) ^ k =
            (((p ^ k * c ^ k : ℤ) : ZMod (p ^ e))) := by push_cast; ring
        rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h1 : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p hk
        exact dvd_mul_of_dvd_left (by simpa using h1) (c ^ k)
      rw [hzero (Nat.totient n) htot_ge, hzero m hm_ge]
    · have hcop_pb : IsCoprime (p : ℤ) b :=
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).coprime_iff_not_dvd.mpr hdiv
      have hcop_pe : IsCoprime ((p ^ e : ℕ) : ℤ) b := by
        simpa using hcop_pb.pow_left
      have hunit : IsUnit (b : ZMod (p ^ e)) := by
        rcases hcop_pe with ⟨u, v, huv⟩
        refine IsUnit.of_mul_eq_one (v : ZMod (p ^ e)) ?_
        have hpe0 : (p : ZMod (p ^ e)) ^ e = 0 := by
          norm_cast
          exact ZMod.natCast_self (p ^ e)
        have h1 := congrArg (Int.cast : ℤ → ZMod (p ^ e)) huv
        push_cast at h1
        rw [hpe0] at h1
        linear_combination h1
      rcases hunit with ⟨u, hu⟩
      rw [← hu]
      have hcdvd : carmichael (p ^ e) ∣ carmichael n :=
        carmichael_dvd_of_coprime_dvd hpe_ge1 (by omega) hpe_dvd hcop
      have hpow : ∀ k : ℕ, carmichael (p ^ e) ∣ k → (u : ZMod (p ^ e)) ^ k = 1 := by
        intro k hk
        rcases hk with ⟨t, rfl⟩
        rw [← Units.val_pow_eq_pow_val, pow_mul, carmichael, Monoid.pow_exponent_eq_one,
          one_pow, Units.val_one]
      rw [hpow (Nat.totient n) (hcdvd.trans (carmichael_dvd_totient (by omega))),
          hpow m (hcdvd.trans hcarm)]

/-- Lifting the exponent for `5` mod `2^k`: `5^(2^k) ≡ 1 + 2^(k+2) (mod 2^(k+3))`. -/
private lemma five_pow_two_pow (k : ℕ) :
    ∃ t : ℕ, 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) + t * 2 ^ (k + 3) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t + 2 ^ k + t * 2 ^ (k + 2) + t ^ 2 * 2 ^ (k + 2), ?_⟩
    have hpow : 5 ^ (2 ^ (k + 1)) = (5 ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hpow, ht]
    have h1 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    have h2 : 2 ^ (k + 4) = 4 * 2 ^ (k + 2) := by ring
    have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [h1, h2, h3]
    ring

private lemma two_pow_sub_two_dvd_carmichael {e : ℕ} (he : 3 ≤ e) :
    2 ^ (e - 2) ∣ carmichael (2 ^ e) := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have h5cop : Nat.Coprime 5 (2 ^ e) := (by decide : Nat.Coprime 5 2).pow_right e
  let u : (ZMod (2 ^ e))ˣ := ZMod.unitOfCoprime 5 h5cop
  have h2e0 : (2 : ZMod (2 ^ e)) ^ e = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 ^ e)
  have hord : orderOf u = 2 ^ (e - 2) := by
    have hdvd : orderOf u ∣ 2 ^ (e - 2) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
      obtain ⟨t, ht⟩ := five_pow_two_pow (e - 2)
      have hcast : ((5 ^ (2 ^ (e - 2)) : ℕ) : ZMod (2 ^ e)) = 1 := by
        rw [ht]
        have he1 : e - 2 + 2 = e := by omega
        have he2 : e - 2 + 3 = e + 1 := by omega
        rw [he1, he2, pow_succ]
        push_cast
        rw [h2e0]
        ring
      simpa using hcast
    have hndvd : ¬ (orderOf u ∣ 2 ^ (e - 3)) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro h1
      have hval : ((5 ^ (2 ^ (e - 3)) : ℕ) : ZMod (2 ^ e)) = 1 := by
        have := congrArg (fun x : (ZMod (2 ^ e))ˣ => (x : ZMod (2 ^ e))) h1
        simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using this
      obtain ⟨t, ht⟩ := five_pow_two_pow (e - 3)
      rw [ht] at hval
      have he1 : e - 3 + 2 = e - 1 := by omega
      have he2 : e - 3 + 3 = e := by omega
      rw [he1, he2] at hval
      push_cast at hval
      rw [h2e0] at hval
      have hzero : ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
        push_cast
        linear_combination hval
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have hle : 2 ^ e ≤ 2 ^ (e - 1) := Nat.le_of_dvd (by positivity) hzero
      have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjle, hjeq⟩
    have hjgt : e - 3 < j := by
      by_contra hle
      push Not at hle
      apply hndvd
      rw [hjeq]
      exact Nat.pow_dvd_pow 2 hle
    have : j = e - 2 := by omega
    rw [hjeq, this]
  rw [← hord, carmichael]
  exact Monoid.order_dvd_exponent u

/-- Lifting the exponent for odd prime `p`: `(1 + p)^(p^k) ≡ 1 + p^(k+1) (mod p^(k+2))`. -/
private lemma one_add_p_pow_p_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) :
    ∃ t : ℕ, (1 + p) ^ (p ^ k) = 1 + p ^ (k + 1) + t * p ^ (k + 2) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    set m := k + 1 with hm_def
    have hpow : (1 + p) ^ (p ^ (k + 1)) = ((1 + p) ^ (p ^ k)) ^ p := by
      rw [← pow_mul, pow_succ]
    rw [hpow, ht]
    set a := p ^ m + t * p ^ (m + 1) with ha_def
    have hbinom : (1 + a) ^ p = ∑ j ∈ Finset.range (p + 1), a ^ j * p.choose j := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp
    have hsplit : ∑ j ∈ Finset.range (p + 1), a ^ j * p.choose j =
        1 + p * a + ∑ j ∈ Finset.Ico 2 (p + 1), a ^ j * p.choose j := by
      have h01 : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
      ring
    have hdvd_sum : p ^ (m + 2) ∣ ∑ j ∈ Finset.Ico 2 (p + 1), a ^ j * p.choose j := by
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have ha_dvd : p ^ m ∣ a := by
        rw [ha_def, pow_succ]
        exact dvd_add (dvd_refl _) ⟨t * p, by ring⟩
      have haj : p ^ (m * j) ∣ a ^ j := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd ha_dvd j
      by_cases hjp : j = p
      · rw [hjp] at haj ⊢
        have hle : m + 2 ≤ m * p := by nlinarith
        exact dvd_mul_of_dvd_left ((Nat.pow_dvd_pow p hle).trans haj) _
      · have hjlt : j < p := by omega
        have hpdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjlt
        have hle : m + 1 ≤ m * j := by nlinarith
        have h1 : p ^ (m + 1) ∣ a ^ j := (Nat.pow_dvd_pow p hle).trans haj
        have h2 : p ^ (m + 2) = p ^ (m + 1) * p := by ring
        rw [h2]
        exact mul_dvd_mul h1 hpdvd
    rcases hdvd_sum with ⟨s, hs⟩
    have hmain : (1 + a) ^ p = 1 + p ^ (m + 1) + (t + s) * p ^ (m + 2) := by
      rw [hbinom, hsplit, hs, ha_def]
      ring
    refine ⟨t + s, ?_⟩
    simpa [hm_def, add_assoc] using hmain

private lemma odd_prime_pow_dvd_carmichael {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 2 ≤ e) :
    p ^ (e - 1) ∣ carmichael (p ^ e) := by
  have : NeZero (p ^ e) := ⟨by positivity⟩
  have hcop : Nat.Coprime (1 + p) (p ^ e) := by
    apply Nat.Coprime.pow_right
    simp [add_comm, Nat.coprime_self_add_left]
  let u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime (1 + p) hcop
  have hpe0 : (p : ZMod (p ^ e)) ^ e = 0 := by
    norm_cast
    exact ZMod.natCast_self (p ^ e)
  have hord : orderOf u = p ^ (e - 1) := by
    have hdvd : orderOf u ∣ p ^ (e - 1) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext
      simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
      obtain ⟨t, ht⟩ := one_add_p_pow_p_pow hp hp3 (e - 1)
      have hcast : (((1 + p) ^ (p ^ (e - 1)) : ℕ) : ZMod (p ^ e)) = 1 := by
        rw [ht]
        have he1 : e - 1 + 1 = e := by omega
        have he2 : e - 1 + 2 = e + 1 := by omega
        rw [he1, he2, pow_succ]
        push_cast
        rw [hpe0]
        ring
      simpa using hcast
    have hndvd : ¬ (orderOf u ∣ p ^ (e - 2)) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro h1
      have hval : (((1 + p) ^ (p ^ (e - 2)) : ℕ) : ZMod (p ^ e)) = 1 := by
        have := congrArg (fun x : (ZMod (p ^ e))ˣ => (x : ZMod (p ^ e))) h1
        simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using this
      obtain ⟨t, ht⟩ := one_add_p_pow_p_pow hp hp3 (e - 2)
      rw [ht] at hval
      have he1 : e - 2 + 1 = e - 1 := by omega
      have he2 : e - 2 + 2 = e := by omega
      rw [he1, he2] at hval
      push_cast at hval
      rw [hpe0] at hval
      have hzero : ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) = 0 := by
        push_cast
        linear_combination hval
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have hle : p ^ e ≤ p ^ (e - 1) := Nat.le_of_dvd (by positivity) hzero
      have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, hjle, hjeq⟩
    have hjgt : e - 2 < j := by
      by_contra hle
      push Not at hle
      apply hndvd
      rw [hjeq]
      exact Nat.pow_dvd_pow p hle
    have : j = e - 1 := by omega
    rw [hjeq, this]
  rw [← hord, carmichael]
  exact Monoid.order_dvd_exponent u

private lemma carmichael_prime_eq {q : ℕ} (hq : q.Prime) : carmichael q = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [carmichael, IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hq]

private lemma two_dvd_carmichael_four : 2 ∣ carmichael 4 := by
  have hord : orderOf (-1 : (ZMod 4)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [← hord, carmichael]
  exact Monoid.order_dvd_exponent (-1 : (ZMod 4)ˣ)

private lemma two_dvd_carmichael_eight : 2 ∣ carmichael 8 := by
  have hord : orderOf (-1 : (ZMod 8)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [← hord, carmichael]
  exact Monoid.order_dvd_exponent (-1 : (ZMod 8)ˣ)

private lemma two_pow_sub_two_ge (e : ℕ) (he : 4 ≤ e) : e ≤ 2 ^ (e - 2) := by
  induction e with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; norm_num
    · have hk4 : 4 ≤ k := by omega
      have h := ih hk4
      have h1 : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [h1, pow_succ]
      omega

private lemma factor_le_carmichael {n : ℕ} (hn : 2 ≤ n) (hn8 : n ≠ 8) (hn24 : n ≠ 24) :
    ∀ p ∈ n.primeFactors, n.factorization p ≤ carmichael n := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e := n.factorization p with he_def
  have he_pos : 1 ≤ e := by
    have := Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega : n ≠ 0)
    exact this.mp (Nat.dvd_of_mem_primeFactors hp)
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hcop : Nat.Coprime (p ^ e) (n / p ^ e) :=
    (Nat.coprime_ordCompl hp_prime (by omega)).pow_left e
  have hcarm_pos : 0 < carmichael n := carmichael_pos (by omega)
  have hcarm_dvd : carmichael (p ^ e) ∣ carmichael n :=
    carmichael_dvd_of_coprime_dvd (Nat.one_le_pow e p hp_prime.pos) (by omega) hpe_dvd hcop
  by_cases he1 : e = 1
  · omega
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he2 : e = 2
    · rw [he2] at hcarm_dvd ⊢
      have h2 : 2 ∣ carmichael n := two_dvd_carmichael_four.trans hcarm_dvd
      exact Nat.le_of_dvd hcarm_pos h2
    · by_cases he3 : e = 3
      · rw [he3] at hpe_dvd hcop hcarm_dvd ⊢
        set k := n / 8 with hk_def
        have hnk : 8 * k = n := Nat.mul_div_cancel' hpe_dvd
        have hk_odd : Nat.Coprime 8 k := hcop
        have h2c : 2 ∣ carmichael n := two_dvd_carmichael_eight.trans hcarm_dvd
        by_cases hq5 : ∃ q ∈ k.primeFactors, 5 ≤ q
        · rcases hq5 with ⟨q, hq_mem, hq_ge5⟩
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          set f := n.factorization q
          have hq_dvd_n : q ∣ n :=
            (Nat.dvd_of_mem_primeFactors hq_mem).trans (by rw [← hnk]; exact dvd_mul_left k 8)
          have hf_pos : 1 ≤ f :=
            (Nat.Prime.dvd_iff_one_le_factorization hq_prime (by omega : n ≠ 0)).mp hq_dvd_n
          have hqf_dvd : q ^ f ∣ n := Nat.ordProj_dvd n q
          have hqf_cop : Nat.Coprime (q ^ f) (n / q ^ f) :=
            (Nat.coprime_ordCompl hq_prime (by omega)).pow_left f
          have hcd : carmichael (q ^ f) ∣ carmichael n :=
            carmichael_dvd_of_coprime_dvd (Nat.one_le_pow f q hq_prime.pos) (by omega) hqf_dvd hqf_cop
          have hcq : 4 ≤ carmichael (q ^ f) := by
            by_cases hf1 : f = 1
            · rw [hf1, pow_one, carmichael_prime_eq hq_prime]; omega
            · have hqdiv : q ^ (f - 1) ∣ carmichael (q ^ f) :=
                odd_prime_pow_dvd_carmichael hq_prime (by omega) (by omega)
              have hqle : q ^ (f - 1) ≤ carmichael (q ^ f) :=
                Nat.le_of_dvd (carmichael_pos (Nat.one_le_pow f q hq_prime.pos)) hqdiv
              have hq1 : 5 ≤ q ^ (f - 1) := by
                calc 5 ≤ q := hq_ge5
                  _ = q ^ 1 := (pow_one q).symm
                  _ ≤ q ^ (f - 1) := Nat.pow_le_pow_right hq_prime.pos (by omega)
              omega
          have hle : carmichael (q ^ f) ≤ carmichael n := Nat.le_of_dvd hcarm_pos hcd
          omega
        · push Not at hq5
          have h3_dvd : 3 ∣ k := by
            obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
            have hq_mem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
            have hq_lt5 := hq5 q hq_mem
            have hq_ne2 : q ≠ 2 := by
              intro h2; subst h2
              have h21 : 2 ∣ 1 := by
                have := Nat.dvd_gcd (by decide : 2 ∣ 8) hq_dvd
                rwa [hk_odd] at this
              exact absurd (Nat.le_of_dvd (by omega) h21) (by omega)
            have hq_ne4 : q ≠ 4 := by
              intro h4; subst h4; exact absurd hq_prime (by decide)
            have : q = 3 := by
              have := hq_prime.two_le
              omega
            rwa [← this]
          have h3_pow : k = 3 ^ k.factorization 3 := by
            have hprod : ∏ q ∈ k.primeFactors, q ^ k.factorization q = k := by
              rw [← Nat.support_factorization]
              exact Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
            have hpf : k.primeFactors = {3} := by
              ext q
              simp only [Finset.mem_singleton]
              constructor
              · intro hqm
                have hqp := Nat.prime_of_mem_primeFactors hqm
                have hqlt := hq5 q hqm
                have hqne2 : q ≠ 2 := by
                  intro h2; subst h2
                  have h21 : 2 ∣ 1 := by
                    have := Nat.dvd_gcd (by decide : 2 ∣ 8) (Nat.dvd_of_mem_primeFactors hqm)
                    rwa [hk_odd] at this
                  exact absurd (Nat.le_of_dvd (by omega) h21) (by omega)
                have hqne4 : q ≠ 4 := by
                  intro h4; subst h4; exact absurd hqp (by decide)
                have := hqp.two_le; omega
              · rintro rfl
                exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, by omega⟩
            rw [hpf, Finset.prod_singleton] at hprod
            exact hprod.symm
          set r := k.factorization 3
          have hr_ge2 : 2 ≤ r := by
            by_contra hlt
            have : r = 0 ∨ r = 1 := by omega
            rcases this with hr0 | hr1
            · rw [hr0, pow_zero] at h3_pow; omega
            · rw [hr1, pow_one] at h3_pow; omega
          have h3r_eq : n.factorization 3 = r := by
            rw [← hnk, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
            have h8 : (8 : ℕ).factorization 3 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (by decide)
            rw [h8, zero_add]
          have h3r_dvd : 3 ^ r ∣ n := by
            rw [← h3r_eq]; exact Nat.ordProj_dvd n 3
          have h3r_cop : Nat.Coprime (3 ^ r) (n / 3 ^ r) := by
            rw [← h3r_eq]
            exact (Nat.coprime_ordCompl Nat.prime_three (by omega)).pow_left _
          have hcd3 : carmichael (3 ^ r) ∣ carmichael n :=
            carmichael_dvd_of_coprime_dvd (Nat.one_le_pow r 3 (by omega)) (by omega) h3r_dvd h3r_cop
          have h3c : 3 ∣ carmichael n := by
            have h3pow : 3 ^ (r - 1) ∣ carmichael (3 ^ r) :=
              odd_prime_pow_dvd_carmichael Nat.prime_three (by omega) hr_ge2
            have h3_dvd_pow : 3 ∣ 3 ^ (r - 1) := dvd_pow_self 3 (by omega)
            exact (h3_dvd_pow.trans h3pow).trans hcd3
          have h6c : 6 ∣ carmichael n := by
            have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2c h3c
            simpa using this
          have h6le : 6 ≤ carmichael n := Nat.le_of_dvd hcarm_pos h6c
          omega
      · have he4 : 4 ≤ e := by omega
        have h2d : 2 ^ (e - 2) ∣ carmichael n :=
          (two_pow_sub_two_dvd_carmichael (by omega)).trans hcarm_dvd
        have hle : 2 ^ (e - 2) ≤ carmichael n := Nat.le_of_dvd hcarm_pos h2d
        exact (two_pow_sub_two_ge e he4).trans hle
  · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hpd : p ^ (e - 1) ∣ carmichael n :=
      (odd_prime_pow_dvd_carmichael hp_prime hp3 (by omega)).trans hcarm_dvd
    have hle : p ^ (e - 1) ≤ carmichael n := Nat.le_of_dvd hcarm_pos hpd
    have he_le : e ≤ p ^ (e - 1) :=
      (two_pow_pred_ge e he_pos).trans (Nat.pow_le_pow_left hp_prime.two_le (e - 1))
    exact he_le.trans hle

private lemma a_eq_carmichael {n : ℕ} (hn : 2 ≤ n) (hn8 : n ≠ 8) (hn24 : n ≠ 24) :
    a n = carmichael n := by
  apply le_antisymm
  · exact a_le_of_P (P_of_carmichael_dvd hn (dvd_refl _) (factor_le_carmichael hn hn8 hn24))
  · exact carmichael_le_a hn

private lemma a_one : a 1 = 0 := by
  have h0 : P 1 0 := fun _ => Subsingleton.elim _ _
  exact Nat.eq_zero_of_le_zero (a_le_of_P h0)

private lemma carmichael_one : carmichael 1 = 1 := by
  apply Nat.dvd_antisymm
  · rw [carmichael]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun _ => Subsingleton.elim _ _
  · exact one_dvd _

private lemma carmichael_eight : carmichael 8 = 2 := by
  apply Nat.dvd_antisymm
  · rw [carmichael]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    decide
  · exact two_dvd_carmichael_eight

private lemma carmichael_twentyfour : carmichael 24 = 2 := by
  apply Nat.dvd_antisymm
  · rw [carmichael]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    decide
  · have h8_dvd : 8 ∣ 24 := by decide
    have hcop : Nat.Coprime 8 (24 / 8) := by decide
    exact two_dvd_carmichael_eight.trans
      (carmichael_dvd_of_coprime_dvd (by omega) (by omega) h8_dvd hcop)

private lemma a_eight : a 8 = 4 := by
  apply le_antisymm
  · apply a_le_of_P
    intro _
    have htot : Nat.totient 8 = 4 := by decide
    rw [htot]
  · have hne : {m : ℕ | P 8 m}.Nonempty := ⟨4, fun _ => by
      have : Nat.totient 8 = 4 := by decide
      rw [this]⟩
    have hmem : P 8 (a 8) := Nat.sInf_mem hne
    have h2dvd : 2 ∣ a 8 := by
      rw [← carmichael_eight]
      exact carmichael_dvd_of_P (by omega) hmem
    have hpos : 0 < a 8 := pos_of_P (by omega) hmem
    have hne2 : a 8 ≠ 2 := by
      intro h2
      have hb := hmem 2
      rw [h2] at hb
      have htot : Nat.totient 8 = 4 := by decide
      rw [htot] at hb
      exact absurd hb (by decide)
    omega

private lemma a_twentyfour : a 24 = 4 := by
  apply le_antisymm
  · apply a_le_of_P
    intro b
    have htot : Nat.totient 24 = 8 := by decide
    rw [htot]
    have h24 : ∀ x : ZMod 24, x ^ 8 = x ^ 4 := by decide
    exact h24 (b : ZMod 24)
  · have hne : {m : ℕ | P 24 m}.Nonempty := ⟨8, fun _ => rfl⟩
    have hmem : P 24 (a 24) := Nat.sInf_mem hne
    have h2dvd : 2 ∣ a 24 := by
      rw [← carmichael_twentyfour]
      exact carmichael_dvd_of_P (by omega) hmem
    have hpos : 0 < a 24 := pos_of_P (by omega) hmem
    have hne2 : a 24 ≠ 2 := by
      intro h2
      have hb := hmem 2
      rw [h2] at hb
      have htot : Nat.totient 24 = 8 := by decide
      rw [htot] at hb
      exact absurd hb (by decide)
    omega

end OMA.P_oeis_a277030

theorem OMA.solution : type_of% @OMA.S_oeis_a277030.main := by
  refine ⟨OMA.P_oeis_a277030.a_one,
          OMA.P_oeis_a277030.a_eight,
          OMA.P_oeis_a277030.a_twentyfour,
          fun n hn hn8 hn24 => OMA.P_oeis_a277030.a_eq_carmichael hn hn8 hn24, ?_⟩
  intro n hn
  constructor
  · intro hlt
    by_cases h1 : n = 1
    · subst h1
      rw [OMA.P_oeis_a277030.a_one, OMA.P_oeis_a277030.carmichael_one] at hlt
      omega
    · by_cases h8 : n = 8
      · exact Or.inl h8
      · by_cases h24 : n = 24
        · exact Or.inr h24
        · rw [OMA.P_oeis_a277030.a_eq_carmichael (by omega) h8 h24] at hlt
          exact absurd hlt (lt_irrefl _)
  · rintro (rfl | rfl)
    · rw [OMA.P_oeis_a277030.a_eight, OMA.P_oeis_a277030.carmichael_eight]; omega
    · rw [OMA.P_oeis_a277030.a_twentyfour, OMA.P_oeis_a277030.carmichael_twentyfour]; omega
