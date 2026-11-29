import OMAStatements.S_oeis_a351625
import Mathlib

namespace OMA.P_oeis_a351625

open OMA.S_oeis_a351625

private lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_max_left _ _
    · exact (ih hys).trans (le_max_right _ _)

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private noncomputable def M (k : ℕ) : ℕ := (terms k).foldr max 0

private lemma M_zero : M 0 = 2 := rfl

private lemma M_succ (k : ℕ) : M (k + 1) = max (next (terms k)) (M k) := rfl

private lemma next_spec_and_M (k : ℕ) :
    (2 ≤ M k ∧ Even (M k)) ∧
    (0 < next (terms k) ∧ next (terms k) ∉ terms k ∧ 1 < Nat.gcd (next (terms k)) (M k)) ∧
    (next (terms k) ≤ M k ∨ next (terms k) = M k + 2) := by
  have hstep : ∀ k : ℕ, 2 ≤ M k ∧ Even (M k) →
      (0 < next (terms k) ∧ next (terms k) ∉ terms k ∧ 1 < Nat.gcd (next (terms k)) (M k)) ∧
      (next (terms k) ≤ M k ∨ next (terms k) = M k + 2) := by
    intro k ⟨hM2, hMeven⟩
    have hmem_add2 : M k + 2 ∈ {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (M k)} := by
      refine ⟨by omega, ?_, ?_⟩
      · intro hmem
        have := le_foldr_max hmem
        change M k + 2 ≤ M k at this
        omega
      · rcases hMeven with ⟨r, hr⟩
        have h2a : 2 ∣ M k + 2 := ⟨r + 1, by omega⟩
        have h2b : 2 ∣ M k := ⟨r, by omega⟩
        have h2g : 2 ∣ Nat.gcd (M k + 2) (M k) := Nat.dvd_gcd h2a h2b
        have hgpos : 0 < Nat.gcd (M k + 2) (M k) := Nat.gcd_pos_of_pos_right _ (by omega)
        have := Nat.le_of_dvd hgpos h2g
        omega
    have hne : {m | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (M k)}.Nonempty := ⟨M k + 2, hmem_add2⟩
    have hspec : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
        1 < Nat.gcd (next (terms k)) (M k) := Nat.sInf_mem hne
    have hle : next (terms k) ≤ M k + 2 := Nat.sInf_le hmem_add2
    have hne1 : next (terms k) ≠ M k + 1 := by
      intro h1
      have hcop : Nat.gcd (M k + 1) (M k) = 1 := by
        simp [add_comm]
      rw [h1, hcop] at hspec
      omega
    exact ⟨hspec, by omega⟩
  have hM : ∀ k : ℕ, 2 ≤ M k ∧ Even (M k) := by
    intro k
    induction k with
    | zero => exact ⟨by decide, ⟨1, by decide⟩⟩
    | succ k ih =>
      have ⟨_, hcase⟩ := hstep k ih
      rw [M_succ]
      rcases hcase with hle | heq
      · rwa [max_eq_right hle]
      · rw [heq, max_eq_left (by omega)]
        rcases ih.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r + 1, by omega⟩⟩
  exact ⟨hM k, hstep k (hM k)⟩

private lemma M_step (k : ℕ) : M (k + 1) = M k ∨ M (k + 1) = M k + 2 := by
  have h := (next_spec_and_M k).2.2
  rw [M_succ]
  rcases h with hle | heq
  · left; exact max_eq_right hle
  · right; rw [heq]; exact max_eq_left (by omega)

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, List.nodup_cons]
    exact ⟨(next_spec_and_M k).2.1.2.1, ih⟩

private lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 1 ≤ x := by
  induction k with
  | zero =>
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | succ k ih =>
    intro x hx
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (next_spec_and_M k).2.1.1
    · exact ih x hmem

private lemma k_lt_M (k : ℕ) : k + 1 ≤ M k := by
  have hsub : (terms k).toFinset ⊆ Finset.range (M k + 1) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_range]
    have := le_foldr_max hx
    change x ≤ M k at this
    omega
  have hcard : (terms k).toFinset.card ≤ (Finset.range (M k + 1)).card :=
    Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (terms_nodup k), terms_length, Finset.card_range] at hcard
  omega

private lemma exists_M_jump (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, M k = 2 * m ∧ next (terms k) = 2 * m + 2 := by
  have hex : ∃ k : ℕ, 2 * m < M k := ⟨2 * m, by have := k_lt_M (2 * m); omega⟩
  classical
  let k0 := Nat.find hex
  have hk0_gt : 2 * m < M k0 := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have : k0 = 0 := by omega
    rw [this, M_zero] at hk0_gt
    omega
  let k := k0 - 1
  have hk_succ : k + 1 = k0 := by omega
  have hk_le : M k ≤ 2 * m := by
    have := Nat.find_min hex (show k < k0 by omega)
    omega
  have hM_even : Even (M k) := (next_spec_and_M k).1.2
  have hstep := M_step k
  rw [hk_succ] at hstep
  have hMk_eq : M k = 2 * m := by
    rcases hM_even with ⟨r, hr⟩
    rcases hstep with h1 | h2 <;> omega
  have hnext_eq : next (terms k) = 2 * m + 2 := by
    rcases (next_spec_and_M k).2.2 with hle | heq
    · exfalso
      have : M k0 = M k := by rw [← hk_succ, M_succ, max_eq_right hle]
      omega
    · omega
  exact ⟨k, hMk_eq, hnext_eq⟩

private lemma exists_mem_terms (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, m ∈ terms k := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨0, by simp [terms]⟩
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨k, hMk, hnext⟩ := exists_M_jump m hm
    refine ⟨k, ?_⟩
    by_contra hnot
    have hmem : m ∈ {x | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (M k)} := by
      refine ⟨by omega, hnot, ?_⟩
      rw [hMk]
      have hgcd : Nat.gcd m (2 * m) = m := Nat.gcd_eq_left (dvd_mul_left m 2)
      omega
    have hle : next (terms k) ≤ m := Nat.sInf_le hmem
    omega

private lemma terms_reverse_getD_eq {j k i : ℕ} (hjk : j ≤ k) (hi : i < j + 2) :
    (terms k).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms, List.reverse_cons]
    have hlen : (terms (j + d)).reverse.length = j + d + 2 := by
      rw [List.length_reverse, terms_length]
    have hilt : i < (terms (j + d)).reverse.length := by omega
    have hilt2 : i < ((terms (j + d)).reverse ++ [next (terms (j + d))]).length := by
      rw [List.length_append, hlen]; simp; omega
    rw [List.getD_eq_getElem _ _ hilt2, List.getElem_append_left hilt,
      ← List.getD_eq_getElem _ 0 hilt]
    exact ih (Nat.le_add_right j d)

private lemma a_eq_terms_reverse_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 2) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  by_cases hle : n ≤ k
  · exact (terms_reverse_getD_eq hle (by omega)).symm
  · exact terms_reverse_getD_eq (show k ≤ n by omega) (by omega)

private theorem main_proof : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    rw [a_eq_terms_reverse_getD hn (show n ≤ n + 2 by omega)]
    have hilt : n - 1 < (terms n).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    rw [List.getD_eq_getElem _ _ hilt]
    have hmem : (terms n).reverse[n - 1]'hilt ∈ (terms n).reverse := List.getElem_mem hilt
    rw [List.mem_reverse] at hmem
    exact terms_pos n _ hmem
  · -- InjOn
    intro n1 hn1 n2 hn2 heq
    simp only [Set.mem_ofPred_eq] at hn1 hn2
    let k := max n1 n2
    rw [a_eq_terms_reverse_getD hn1 (by omega : n1 ≤ k + 2),
      a_eq_terms_reverse_getD hn2 (by omega : n2 ≤ k + 2)] at heq
    have h1 : n1 - 1 < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    have h2 : n2 - 1 < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
    have hnodup : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  · -- SurjOn
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm
    obtain ⟨k, hmem⟩ := exists_mem_terms m hm
    rw [← List.mem_reverse] at hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hlen : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
    refine ⟨i + 1, by simp only [Set.mem_ofPred_eq]; omega, ?_⟩
    rw [a_eq_terms_reverse_getD (by omega) (by omega : i + 1 ≤ k + 2), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hi]
    exact hget

end OMA.P_oeis_a351625

theorem OMA.solution : type_of% @OMA.S_oeis_a351625.main :=
  OMA.P_oeis_a351625.main_proof
