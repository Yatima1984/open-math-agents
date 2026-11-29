import OMAStatements.S_oeis_a237275
import Mathlib.Tactic

open OMA.S_oeis_a237275

private lemma pow2_mod10 (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n % 10 = 2 ∨ 2 ^ n % 10 = 4 ∨ 2 ^ n % 10 = 8 ∨ 2 ^ n % 10 = 6 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have := ih (by omega)
      rw [pow_succ, Nat.mul_mod]
      omega

private lemma exists_le_four_mul_pow2 (n : ℕ) :
    ∃ k, (0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k) ∧ k ≤ 4 * 2 ^ n := by
  rcases n with _ | n
  · exact ⟨2, by decide, by decide⟩
  · have hpos : 0 < 2 ^ (n + 1) := by positivity
    rcases pow2_mod10 (n + 1) (by omega) with h | h | h | h
    · refine ⟨1 * 2 ^ (n + 1), ⟨by omega, ?_, ?_⟩, by omega⟩ <;> simp [h]
    · refine ⟨3 * 2 ^ (n + 1), ⟨by omega, ?_, ?_⟩, by omega⟩
      · omega
      · have hmod : 3 * 2 ^ (n + 1) % 10 = 2 := by omega
        rw [hmod]; exact dvd_mul_left _ _
    · refine ⟨4 * 2 ^ (n + 1), ⟨by omega, ?_, ?_⟩, by omega⟩
      · omega
      · have hmod : 4 * 2 ^ (n + 1) % 10 = 2 := by omega
        rw [hmod]; exact dvd_mul_left _ _
    · refine ⟨2 * 2 ^ (n + 1), ⟨by omega, ?_, ?_⟩, by omega⟩
      · omega
      · have hmod : 2 * 2 ^ (n + 1) % 10 = 2 := by omega
        rw [hmod]; exact dvd_mul_left _ _

private lemma four_mul_pow2_lt_pow3 : ∀ n, 4 ≤ n → 4 * 2 ^ n < 3 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := four_mul_pow2_lt_pow3 (n + 4) (by omega)
    have h1 : 4 * 2 ^ (n + 5) = 2 * (4 * 2 ^ (n + 4)) := by ring
    have h2 : 3 ^ (n + 5) = 3 * 3 ^ (n + 4) := by ring
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a237275.main := fun n => by
  obtain ⟨k, hk, hkle⟩ := exists_le_four_mul_pow2 n
  have hmem : a n ∈ {k : ℕ | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k} :=
    Nat.sInf_mem ⟨k, hk⟩
  have hale : a n ≤ 4 * 2 ^ n := (Nat.sInf_le hk).trans hkle
  obtain ⟨hpos, hgt1, hdvd⟩ := hmem
  by_cases hn : 4 ≤ n
  · by_contra hne
    have hge3 : 3 ≤ a n % 10 := by omega
    have hpow : 3 ^ n ≤ (a n % 10) ^ n := Nat.pow_le_pow_left hge3 n
    have hle : (a n % 10) ^ n ≤ a n := Nat.le_of_dvd hpos hdvd
    have hlt := four_mul_pow2_lt_pow3 n hn
    omega
  · interval_cases n
    · have h2 : a 0 ≤ 2 := Nat.sInf_le (by decide)
      omega
    · have h2 : a 1 ≤ 2 := Nat.sInf_le (by decide)
      omega
    · exact (by decide : ∀ m ≤ 16, (0 < m ∧ 1 < m % 10 ∧ (m % 10) ^ 2 ∣ m) → m % 10 = 2)
        (a 2) hale ⟨hpos, hgt1, hdvd⟩
    · exact (by decide : ∀ m ≤ 32, (0 < m ∧ 1 < m % 10 ∧ (m % 10) ^ 3 ∣ m) → m % 10 = 2)
        (a 3) hale ⟨hpos, hgt1, hdvd⟩
