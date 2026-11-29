import OMAStatements.S_mo_48796
import Mathlib

/-!
# Proof of MO 48796 (`mo-48796`)

We prove by induction on `n : ℕ` that for all `k : ℤ`,
`a (n + 1) ((n + 1 : ℤ) - k) = - a (n + 1) k`.
- Base case `n = 0`: `a 1 k = f 1 k * a 0 k + g 1 k * a 0 (k - 1)`, which vanishes for `k ∉ {0, 1}`,
  equals `f 1 0` at `k = 0`, and equals `g 1 1 = -f 1 0` at `k = 1`.
- Inductive step `n → n + 1`: Using `g (n + 2) k = f (n + 2) (n + 2 - k)` and the induction
  hypothesis `a (n + 1) (n + 1 - m) = - a (n + 1) m` at `m = k` and `m = k - 1`, we get
  `a (n + 2) (n + 2 - k) = - a (n + 2) k`.

Summing over `j : Fin (n + 2)` and reindexing by `Fin.revPerm` gives `S = -S`, hence `S = 0`.
-/

namespace OMAP_mo_48796

private theorem main_proof : ∀ a f g : ℕ → ℤ → ℝ,
    (∀ k, a 0 k = if k = 0 then 1 else 0) →
    (∀ n k, a (n+1) k = f (n+1) k * a n k + g (n+1) k * a n (k-1)) →
    (∀ k, g 1 k = -f 1 (1-k)) →
    (∀ n k, g (n+2) k = f (n+2) ((n:ℤ)+2-k)) →
    ∀ n : ℕ, ∑ j : Fin (n+2), a (n+1) (j.val : ℤ) = 0 := by
  intro a f g h0 hrec hg1 hg2
  have hanti : ∀ n : ℕ, ∀ k : ℤ, a (n + 1) ((n : ℤ) + 1 - k) = - a (n + 1) k := by
    intro n
    induction n with
    | zero =>
      intro k
      simp only [Nat.cast_zero, zero_add]
      rw [hrec 0 (1 - k), hrec 0 k, h0, h0, h0, h0, hg1 (1 - k), hg1 k]
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · by_cases hk1 : k = 1
        · subst hk1; norm_num
        · have h1 : 1 - k ≠ 0 := by omega
          have h3 : k - 1 ≠ 0 := by omega
          simp [hk0, h1, h3]
    | succ n ih =>
      intro k
      push_cast
      rw [hrec (n + 1) ((n : ℤ) + 1 + 1 - k), hrec (n + 1) k]
      have hf1 : f (n + 2) ((n : ℤ) + 1 + 1 - k) = g (n + 2) k := by
        have harg : (n : ℤ) + 1 + 1 - k = (n : ℤ) + 2 - k := by ring
        rw [harg]
        exact (hg2 n k).symm
      have hg_flip : g (n + 2) ((n : ℤ) + 1 + 1 - k) = f (n + 2) k := by
        have := hg2 n ((n : ℤ) + 1 + 1 - k)
        have harg : (n : ℤ) + 2 - ((n : ℤ) + 1 + 1 - k) = k := by ring
        rw [harg] at this
        exact this
      have ha1 : a (n + 1) ((n : ℤ) + 1 + 1 - k) = - a (n + 1) (k - 1) := by
        have := ih (k - 1)
        have harg : (n : ℤ) + 1 - (k - 1) = (n : ℤ) + 1 + 1 - k := by ring
        rwa [harg] at this
      have ha2 : a (n + 1) ((n : ℤ) + 1 + 1 - k - 1) = - a (n + 1) k := by
        have := ih k
        have harg : (n : ℤ) + 1 + 1 - k - 1 = (n : ℤ) + 1 - k := by ring
        rwa [harg]
      rw [hf1, hg_flip, ha1, ha2]
      ring
  intro n
  have hneg : ∑ j : Fin (n + 2), a (n + 1) (j.val : ℤ) =
      - ∑ j : Fin (n + 2), a (n + 1) (j.val : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
    have hval : ((Fin.revPerm j).val : ℤ) = (n : ℤ) + 1 - (j.val : ℤ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hj : j.val < n + 2 := j.isLt
      omega
    rw [hval, hanti n (j.val : ℤ), neg_neg]
  linarith

end OMAP_mo_48796

theorem OMA.solution : type_of% @OMA.S_mo_48796.main :=
  OMAP_mo_48796.main_proof
