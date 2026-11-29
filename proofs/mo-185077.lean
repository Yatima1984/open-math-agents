import OMAStatements.S_mo_185077
import Mathlib

/-!
# Proof of MO 185077 (`mo-185077`)

By induction on `n` (quantifying over all dissociated lists `xs`):
- For `n = 0`, the empty product is `1` and `goodDraws P xs 0 = 1`.
- For `n + 1`, we have `sums (x :: xs) = sums xs ++ (sums xs).map (x + ·)`. Since `sums xs` is
  `Nodup` and `(x + ·)` is injective, `sums (x :: xs)` is `Nodup` whenever `x` does not lie in the
  difference set `Bad = {s₁ - s₂ | s₁, s₂ ∈ sums xs}`. Since `|(sums xs).toFinset| ≤ 2^xs.length`,
  we have `Bad.card ≤ (2^xs.length)^2 = 4^xs.length`, so at least `P.card - 4^xs.length` elements
  `x ∈ P` preserve `(sums (x :: xs)).Nodup`. Applying the induction hypothesis to each such `x`
  and summing over `P` yields the desired product lower bound.
-/

namespace OMAP_mo_185077

open OMA.S_mo_185077

private lemma sums_cons (x : ℚ) (xs : List ℚ) :
    sums (x :: xs) = sums xs ++ (sums xs).map (x + ·) := by
  unfold sums
  rw [List.sublists'_cons, List.map_append, List.map_map, List.map_map]
  rfl

private lemma length_sums (xs : List ℚ) : (sums xs).length = 2 ^ xs.length := by
  unfold sums
  rw [List.length_map, List.length_sublists']

private lemma nodup_sums_cons {x : ℚ} {xs : List ℚ} (hnd : (sums xs).Nodup)
    (hnot : ∀ s₁ ∈ sums xs, ∀ s₂ ∈ sums xs, s₁ - s₂ ≠ x) :
    (sums (x :: xs)).Nodup := by
  rw [sums_cons, List.nodup_append]
  refine ⟨hnd, hnd.map (fun _ _ h => add_left_cancel h), ?_⟩
  intro a ha b hb hab
  rw [List.mem_map] at hb
  rcases hb with ⟨s₂, hs₂, rfl⟩
  exact hnot a ha s₂ hs₂ (by linarith)

private theorem main_proof : ∀ (P : Finset ℚ) (n : ℕ) (xs : List ℚ), (sums xs).Nodup →
    ∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + j)) ≤ goodDraws P xs n := by
  intro P n
  induction n with
  | zero =>
    intro xs hnd
    simp [goodDraws, hnd]
  | succ n ih =>
    intro xs hnd
    let S : Finset ℚ := (sums xs).toFinset
    let Bad : Finset ℚ := (S ×ˢ S).image (fun p => p.1 - p.2)
    have hBad_card : Bad.card ≤ 4 ^ xs.length := by
      have hS_le : S.card ≤ 2 ^ xs.length := by
        calc S.card ≤ (sums xs).length := List.toFinset_card_le _
          _ = 2 ^ xs.length := length_sums xs
      calc Bad.card ≤ (S ×ˢ S).card := Finset.card_image_le
        _ = S.card * S.card := Finset.card_product S S
        _ ≤ 2 ^ xs.length * 2 ^ xs.length := Nat.mul_le_mul hS_le hS_le
        _ = 4 ^ xs.length := by
          rw [← mul_pow]
          norm_num
    let Good : Finset ℚ := P \ Bad
    have hGood_sub : Good ⊆ P := Finset.sdiff_subset
    have hGood_card : P.card - 4 ^ xs.length ≤ Good.card := by
      have h1 : P.card - Bad.card ≤ Good.card := Finset.le_card_sdiff Bad P
      omega
    have hGood_nd : ∀ x ∈ Good, (sums (x :: xs)).Nodup := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      apply nodup_sums_cons hnd
      intro s₁ hs₁ s₂ hs₂ heq
      apply hx.2
      exact Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hs₁, List.mem_toFinset.mpr hs₂⟩, heq⟩
    have hsum_ge :
        Good.card * (∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + 1 + j))) ≤
          goodDraws P xs (n + 1) := by
      unfold goodDraws
      calc Good.card * (∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + 1 + j)))
          = ∑ _x ∈ Good, ∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + 1 + j)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Good, goodDraws P (x :: xs) n := by
            apply Finset.sum_le_sum
            intro x hx
            simpa [List.length_cons] using ih (x :: xs) (hGood_nd x hx)
        _ ≤ ∑ x ∈ P, goodDraws P (x :: xs) n :=
            Finset.sum_le_sum_of_subset hGood_sub
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    rw [mul_comm]
    calc (P.card - 4 ^ xs.length) * ∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + (j + 1)))
        = (P.card - 4 ^ xs.length) * ∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + 1 + j)) := by
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          congr 2
          omega
      _ ≤ Good.card * ∏ j ∈ Finset.range n, (P.card - 4 ^ (xs.length + 1 + j)) :=
          Nat.mul_le_mul_right _ hGood_card
      _ ≤ goodDraws P xs (n + 1) := hsum_ge

end OMAP_mo_185077

theorem OMA.solution : type_of% @OMA.S_mo_185077.main :=
  OMAP_mo_185077.main_proof
