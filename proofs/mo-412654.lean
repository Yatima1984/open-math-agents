import OMAStatements.S_mo_412654
import Mathlib

/-!
# Proof of MO 412654 (`mo-412654`)

We prove that for `k > 0`, the truncated Frobenius norm
`tailNorm k A = √(∑ i ∈ Finset.Ico k m, (singularValues (toEuclideanLin A) i)^2)`
is convex on `Matrix (Fin m) (Fin n) ℝ` if and only if `min m n ≤ k`.

- (`←`) If `min m n ≤ k`, then for every matrix `A`, `finrank ℝ (toEuclideanLin A).range ≤ min m n ≤ k`.
  By `LinearMap.singularValues_eq_zero_iff_le_finrank_range`, every singular value at index `i ≥ k`
  vanishes, so `tailNorm k A = 0` identically, which is convex.
- (`→`) Suppose `k < min m n` (so `0 < k < m` and `k < n`). Let `A` have `1` on diagonal entries
  `(0, 0), ..., (k - 1, k - 1)` and `0` elsewhere, and let `B` have `1` at `(k, k)` and `0`
  elsewhere. Factoring `toEuclideanLin A` through `Fin k → ℝ` and `toEuclideanLin B` through `ℝ`
  gives `rank A ≤ k` and `rank B ≤ 1 ≤ k`, so `tailNorm k A = tailNorm k B = 0`. Meanwhile,
  `C = (1/2) • A + (1/2) • B` has a right-invertible restriction on `Fin (k + 1) → ℝ`, so
  `k + 1 ≤ rank C`. By `LinearMap.singularValues_pos_iff_lt_finrank_range`, the `k`-th singular
  value of `C` is strictly positive, giving `tailNorm k C > 0`, contradicting convexity.
-/

namespace OMAP_mo_412654

open OMA.S_mo_412654

private lemma tailNorm_eq_zero_of_finrank_range_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ k) :
    tailNorm k A = 0 := by
  unfold tailNorm
  have hsum : ∑ i ∈ Finset.Ico k m, ((Matrix.toEuclideanLin A).singularValues i) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h0 : (Matrix.toEuclideanLin A).singularValues i = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr (le_trans hrank hi.1)
    simp [h0]
  rw [hsum, Real.sqrt_zero]

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((Matrix.toEuclideanLin M) v).ofLp i = ∑ j : Fin n, M i j * v.ofLp j := by
  change (M.mulVec v.ofLp) i = _
  rfl

private theorem main_proof : ∀ (m n k : ℕ), 0 < k →
    (ConvexOn ℝ Set.univ (tailNorm (m := m) (n := n) k) ↔ min m n ≤ k) := by
  intro m n k hk
  constructor
  · intro hconv
    by_contra hlt
    push Not at hlt
    have hkm : k < m := lt_of_lt_of_le hlt (min_le_left m n)
    have hkn : k < n := lt_of_lt_of_le hlt (min_le_right m n)
    -- Define A with 1 on diagonal (0..k-1) and B with 1 at (k, k)
    let A : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j => if i.val = j.val ∧ i.val < k then 1 else 0
    let B : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j => if i.val = k ∧ j.val = k then 1 else 0
    -- Factor toEuclideanLin A through (Fin k → ℝ)
    let PA : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v t => v.ofLp ⟨t.val, lt_trans t.isLt hkn⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let QA : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun u =>
          WithLp.toLp 2 (fun i : Fin m => if h : i.val < k then u ⟨i.val, h⟩ else 0)
        map_add' := fun u v => by
          ext i; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u => by
          ext i; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }
    have hfacA : Matrix.toEuclideanLin A = QA.comp PA := by
      ext v i
      rw [toEuclideanLin_apply_ofLp]
      simp only [LinearMap.comp_apply, PA, QA, LinearMap.coe_mk, AddHom.coe_mk]
      change ∑ j : Fin n, (if i.val = j.val ∧ i.val < k then (1 : ℝ) else 0) * v.ofLp j =
        if h : i.val < k then v.ofLp ⟨i.val, lt_trans h hkn⟩ else 0
      split_ifs with hi
      · rw [Finset.sum_eq_single (⟨i.val, lt_trans hi hkn⟩ : Fin n)]
        · simp [hi]
        · intro j _ hj
          have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · apply Finset.sum_eq_zero
        intro j _
        simp [hi]
    have hrankA : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ k := by
      rw [hfacA]
      calc Module.finrank ℝ (LinearMap.range (QA.comp PA))
          ≤ Module.finrank ℝ (LinearMap.range QA) := Submodule.finrank_mono (LinearMap.range_comp_le_range PA QA)
        _ ≤ Module.finrank ℝ (Fin k → ℝ) := LinearMap.finrank_range_le QA
        _ = k := by simp
    -- Factor toEuclideanLin B through ℝ
    let PB : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v.ofLp ⟨k, hkn⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let QB : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun c =>
          WithLp.toLp 2 (fun i : Fin m => if i.val = k then c else 0)
        map_add' := fun c d => by
          ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun r c => by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    have hfacB : Matrix.toEuclideanLin B = QB.comp PB := by
      ext v i
      rw [toEuclideanLin_apply_ofLp]
      simp only [LinearMap.comp_apply, PB, QB, LinearMap.coe_mk, AddHom.coe_mk]
      change ∑ j : Fin n, (if i.val = k ∧ j.val = k then (1 : ℝ) else 0) * v.ofLp j =
        if i.val = k then v.ofLp ⟨k, hkn⟩ else 0
      split_ifs with hi
      · rw [Finset.sum_eq_single (⟨k, hkn⟩ : Fin n)]
        · simp [hi]
        · intro j _ hj
          have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · apply Finset.sum_eq_zero
        intro j _
        simp [hi]
    have hrankB : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) ≤ k := by
      rw [hfacB]
      calc Module.finrank ℝ (LinearMap.range (QB.comp PB))
          ≤ Module.finrank ℝ (LinearMap.range QB) := Submodule.finrank_mono (LinearMap.range_comp_le_range PB QB)
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le QB
        _ = 1 := Module.finrank_self ℝ
        _ ≤ k := hk
    have htA : tailNorm k A = 0 := tailNorm_eq_zero_of_finrank_range_le A hrankA
    have htB : tailNorm k B = 0 := tailNorm_eq_zero_of_finrank_range_le B hrankB
    -- Consider midpoint C = (1/2) • A + (1/2) • B
    let C : Matrix (Fin m) (Fin n) ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
    let RC : (Fin (k + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun u =>
          WithLp.toLp 2 (fun j : Fin n => if h : j.val < k + 1 then 2 * u ⟨j.val, h⟩ else 0)
        map_add' := fun u v => by
          ext j; simp only [PiLp.add_apply, Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c u => by
          ext j; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
    let SC : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun w t => w.ofLp ⟨t.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinv : SC.comp ((Matrix.toEuclideanLin C).comp RC) = LinearMap.id := by
      apply LinearMap.ext
      intro u
      funext t
      change ((Matrix.toEuclideanLin C) (RC u)).ofLp ⟨t.val, by omega⟩ = u t
      rw [toEuclideanLin_apply_ofLp]
      have ht_le : t.val ≤ k := Nat.lt_succ_iff.mp t.isLt
      have hCentry : ∀ j : Fin n,
          C ⟨t.val, by omega⟩ j = if t.val = j.val then (1 / 2 : ℝ) else 0 := by
        intro j
        simp only [C, A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        by_cases htj : t.val = j.val
        · by_cases htk : t.val < k
          · simp [← htj, htk, show t.val ≠ k by omega]
          · have hteq : t.val = k := by omega
            simp [← htj, hteq]
        · have hne : ¬ (t.val = k ∧ j.val = k) := by omega
          simp [htj, hne]
      simp_rw [hCentry]
      rw [Finset.sum_eq_single (⟨t.val, by omega⟩ : Fin n)]
      · simp only [↓reduceIte, RC, LinearMap.coe_mk, AddHom.coe_mk, t.isLt, ↓reduceDIte]
        ring
      · intro j _ hj
        have hne : t.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hinj : Function.Injective ((Matrix.toEuclideanLin C).comp RC) := by
      intro u v huv
      have h1 := LinearMap.congr_fun hinv u
      have h2 := LinearMap.congr_fun hinv v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
      rw [← h1, ← h2]
      exact congrArg SC huv
    have hrankC : k + 1 ≤ Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin C)) := by
      have h1 : Module.finrank ℝ (LinearMap.range ((Matrix.toEuclideanLin C).comp RC)) = k + 1 := by
        rw [LinearMap.finrank_range_of_inj hinj]
        simp
      have h2 := Submodule.finrank_mono (LinearMap.range_comp_le_range RC (Matrix.toEuclideanLin C))
      omega
    have hsig_pos : 0 < (Matrix.toEuclideanLin C).singularValues k :=
      (LinearMap.singularValues_pos_iff_lt_finrank_range _).mpr (by omega)
    have htC_pos : 0 < tailNorm k C := by
      unfold tailNorm
      apply Real.sqrt_pos.mpr
      have hkmem : k ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨le_refl k, hkm⟩
      have hterm_pos : 0 < ((Matrix.toEuclideanLin C).singularValues k) ^ 2 := sq_pos_of_pos hsig_pos
      have hle : ((Matrix.toEuclideanLin C).singularValues k) ^ 2 ≤
          ∑ i ∈ Finset.Ico k m, ((Matrix.toEuclideanLin C).singularValues i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) hkmem
      linarith
    have hineq := hconv.2 (Set.mem_univ A) (Set.mem_univ B)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    change tailNorm k C ≤ (1 / 2 : ℝ) * tailNorm k A + (1 / 2 : ℝ) * tailNorm k B at hineq
    rw [htA, htB] at hineq
    linarith
  · intro hmin
    have hconst : tailNorm (m := m) (n := n) k = fun _ => 0 := by
      funext A
      apply tailNorm_eq_zero_of_finrank_range_le
      have h1 : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ m := by
        calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
          _ = m := by simp
      have h2 : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) ≤ n := by
        calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A))
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.finrank_range_le _
          _ = n := by simp
      exact le_trans (le_min h1 h2) hmin
    rw [hconst]
    exact convexOn_const 0 convex_univ

end OMAP_mo_412654

theorem OMA.solution : type_of% @OMA.S_mo_412654.main :=
  OMAP_mo_412654.main_proof
