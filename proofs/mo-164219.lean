import OMAStatements.S_mo_164219
import Mathlib

/-!
# Proof of MO 164219 (`mo-164219`)

For any field `K` (of arbitrary characteristic):
1. (`→`) Suppose every cubic polynomial over `K` has a root in `K`, and suppose `L / K` is a field
   extension with `[L : K] = 3`. Since `[L : K] ≠ 1`, there exists `α ∈ L` not in the image of
   `K`. Since `L / K` is finite, `α` is integral over `K`, and the degree `d` of `minpoly K α`
   divides `[L : K] = 3` and satisfies `d > 1`, hence `d = 3`. By hypothesis `minpoly K α` has a
   root `x ∈ K`, so `(X - C x) ∣ minpoly K α`, contradicting the irreducibility of `minpoly K α`.
2. (`←`) Conversely, suppose `K` has no degree-3 field extension, and let `p ∈ K[X]` have
   `p.natDegree = 3`. If `p` had no root in `K`, then `p` would have no linear factor and hence
   would be irreducible. Then `AdjoinRoot p` is a field extension of `K` (in the same universe `u`)
   of degree `p.natDegree = 3`, a contradiction.
-/

namespace OMAP_mo_164219

universe u

open Polynomial

private lemma exists_root_of_natDegree_eq_one {K : Type u} [Field K] {f : K[X]}
    (hf : f.natDegree = 1) : ∃ x : K, f.IsRoot x := by
  set a := f.coeff 1
  set b := f.coeff 0
  have heq : f = C a * X + C b :=
    eq_X_add_C_of_natDegree_le_one (le_of_eq hf)
  have hlc : a ≠ 0 := by
    change f.coeff 1 ≠ 0
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hf)
  refine ⟨-b / a, ?_⟩
  rw [IsRoot, heq]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hlc]
  ring

private lemma irreducible_of_natDegree_three_no_root {K : Type u} [Field K] {p : K[X]}
    (hp3 : p.natDegree = 3) (hnoroot : ∀ x : K, ¬ p.IsRoot x) : Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp3
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hp0 hab
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp3]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hca : a.coeff 0 ≠ 0 := by
        intro h
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hca)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hcb : b.coeff 0 ≠ 0 := by
          intro h
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcb)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · rcases exists_root_of_natDegree_eq_one ha1 with ⟨x, hx⟩
          exact hnoroot x (by rw [IsRoot, hab, eval_mul, hx.eq_zero, zero_mul])
        · rcases exists_root_of_natDegree_eq_one hb1 with ⟨x, hx⟩
          exact hnoroot x (by rw [IsRoot, hab, eval_mul, hx.eq_zero, mul_zero])

private theorem main_proof : ∀ (K : Type u) [Field K],
    (∀ p : K[X], p.natDegree = 3 → ∃ x : K, p.IsRoot x) ↔
      ∀ (L : Type u) [Field L] [Algebra K L], Module.finrank K L ≠ 3 := by
  intro K _
  constructor
  · intro hroot L _ _ hdim
    have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
    have hex : ∃ α : L, ∀ c : K, algebraMap K L c ≠ α := by
      by_contra h
      push Not at h
      have hbij : Function.Bijective (Algebra.linearMap K L) :=
        ⟨(algebraMap K L).injective, h⟩
      let e : K ≃ₗ[K] L := LinearEquiv.ofBijective (Algebra.linearMap K L) hbij
      have h1 : Module.finrank K L = 1 := by
        rw [← e.finrank_eq, Module.finrank_self]
      omega
    rcases hex with ⟨α, hα⟩
    have hInt : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    have hirr : Irreducible (minpoly K α) := minpoly.irreducible hInt
    have hd_pos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hInt
    have hd_dvd : (minpoly K α).natDegree ∣ 3 := by
      let Kα : IntermediateField K L := IntermediateField.adjoin K {α}
      have hfin1 : Module.finrank K Kα = (minpoly K α).natDegree :=
        IntermediateField.adjoin.finrank hInt
      have hmul := Module.finrank_mul_finrank K Kα L
      rw [hfin1, hdim] at hmul
      exact ⟨Module.finrank Kα L, hmul.symm⟩
    have hd_ne1 : (minpoly K α).natDegree ≠ 1 := by
      intro hd1
      have hmon : (minpoly K α).Monic := minpoly.monic hInt
      have heq : minpoly K α = C ((minpoly K α).coeff 1) * X + C ((minpoly K α).coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (le_of_eq hd1)
      have hc1 : (minpoly K α).coeff 1 = 1 := by
        rw [← hd1]
        exact hmon.leadingCoeff
      have haev : aeval α (minpoly K α) = 0 := minpoly.aeval K α
      rw [heq, hc1, map_one, one_mul, map_add, aeval_X, aeval_C] at haev
      exact hα (-((minpoly K α).coeff 0)) (by
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_right (add_comm α _ ▸ haev)).symm)
    have hd3 : (minpoly K α).natDegree = 3 := by
      have hle : (minpoly K α).natDegree ≤ 3 := Nat.le_of_dvd (by norm_num) hd_dvd
      interval_cases h : (minpoly K α).natDegree <;> simp_all
    rcases hroot (minpoly K α) hd3 with ⟨x, hx⟩
    have hdvd : (X - C x) ∣ minpoly K α := Polynomial.dvd_iff_isRoot.mpr hx
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
      simp [hq] at hd3
    have hxc0 : (X - C x : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero x
    have hsum : (X - C x).natDegree + q.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hxc0 hq0, ← hq, hd3]
    have hxc_deg : (X - C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
    rcases hirr.isUnit_or_isUnit hq with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu2
      omega
  · intro hno3 p hp3
    by_contra hnoroot
    push Not at hnoroot
    have hirr : Irreducible p := irreducible_of_natDegree_three_no_root hp3 hnoroot
    have : Fact (Irreducible p) := ⟨hirr⟩
    have hp0 : p ≠ 0 := by intro h; simp [h] at hp3
    have hfin : Module.finrank K (AdjoinRoot p) = 3 := by
      let pb := AdjoinRoot.powerBasis hp0
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hp3]
    exact hno3 (AdjoinRoot p) hfin

end OMAP_mo_164219

theorem OMA.solution : type_of% @OMA.S_mo_164219.main :=
  OMAP_mo_164219.main_proof
