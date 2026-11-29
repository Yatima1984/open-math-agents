import OMAStatements.S_mo_486646

/-!
Direct proof of mo-486646 (Namioka's theorem): every discrete amenable group satisfies the
Følner condition.

Step 1 (Hahn-Banach separation): Given a finite subset `S ⊆ G` and `ε > 0`, the convex set
`C = {(g · μ - μ)_{g ∈ S} | μ ∈ Prob_fin(G)} ⊆ (S → ℓ¹(G))` contains `0` in its closure.
Otherwise, Hahn-Banach produces bounded functions `f_g ∈ ℓ^∞(G)` and `u > 0` such that
`∑_{g ∈ S} (f_g(g y) - f_g(y)) > u` for all `y ∈ G`, contradicting the existence of a
left-invariant mean `m`.

Step 2 (Namioka's layer-cake trick): Given a finitely supported probability distribution `μ` with
`∑_{g ∈ S} ‖g · μ - μ‖₁ < ε`, writing `μ` and `|μ(g⁻¹ x) - μ(x)|` as telescoping sums over
superlevel sets `F_i = {x | μ(x) > t_i}` yields by pigeonhole a nonempty finite set `F = F_i` with
`∑_{g ∈ S} |F △ g F| < ε |F|`.

Step 3: Indexing these Følner sets by the directed preorder `Finset G × {ε : ℝ // 0 < ε}` gives a
Følner net for `G`.
-/

open OMA.S_mo_486646 Set Filter Topology
open scoped Classical

private lemma OMA.mo486646_telescoping {r : ℕ} (t : Fin (r + 1) → ℝ) (p : Fin (r + 1)) :
    t p - t 0 = ∑ i : Fin r, (t i.succ - t i.castSucc) * (if i.castSucc < p then (1 : ℝ) else 0) := by
  induction r with
  | zero =>
    have hp : p = 0 := Fin.eq_zero p
    subst hp
    simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hp : p = Fin.last (r + 1)
    · subst hp
      have hlast : (Fin.last r).castSucc < Fin.last (r + 1) := Fin.castSucc_lt_last _
      simp only [hlast, ↓reduceIte, mul_one]
      have hsub := ih (fun k => t k.castSucc) (Fin.last r)
      have hcongr : ∑ i : Fin r, (t i.castSucc.succ - t i.castSucc.castSucc) *
          (if i.castSucc.castSucc < Fin.last (r + 1) then (1 : ℝ) else 0) =
          ∑ i : Fin r, (t i.succ.castSucc - t i.castSucc.castSucc) *
          (if i.castSucc < Fin.last r then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : i.castSucc.castSucc < Fin.last (r + 1) := Fin.castSucc_lt_last _
        have h2 : i.castSucc < Fin.last r := Fin.castSucc_lt_last _
        have h3 : i.castSucc.succ = i.succ.castSucc := rfl
        rw [if_pos h1, if_pos h2, h3]
      rw [hcongr, ← hsub]
      change t (Fin.last (r + 1)) - t 0 = (t (Fin.last r).castSucc - t 0) +
        (t (Fin.last (r + 1)) - t (Fin.last r).castSucc)
      ring
    · obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hp
      have hnot : ¬ (Fin.last r).castSucc < p'.castSucc := by
        intro hlt
        have h1 : ((Fin.last r).castSucc : ℕ) < (p'.castSucc : ℕ) := hlt
        simp only [Fin.val_castSucc, Fin.val_last] at h1
        have h2 : (p' : ℕ) < r + 1 := p'.isLt
        omega
      simp only [hnot, ↓reduceIte, mul_zero, add_zero]
      have hsub := ih (fun k => t k.castSucc) p'
      have hcongr : ∑ i : Fin r, (t i.castSucc.succ - t i.castSucc.castSucc) *
          (if i.castSucc.castSucc < p'.castSucc then (1 : ℝ) else 0) =
          ∑ i : Fin r, (t i.succ.castSucc - t i.castSucc.castSucc) *
          (if i.castSucc < p' then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : i.castSucc.castSucc < p'.castSucc ↔ i.castSucc < p' := Fin.castSucc_lt_castSucc_iff
        have h3 : i.castSucc.succ = i.succ.castSucc := rfl
        simp only [hiff, h3]
      rw [hcongr, ← hsub]
      rfl

private lemma OMA.mo486646_abs_telescoping {r : ℕ} (t : Fin (r + 1) → ℝ)
    (ht : StrictMono t) (p q : Fin (r + 1)) :
    |t p - t q| = ∑ i : Fin r, (t i.succ - t i.castSucc) *
      (if (i.castSucc < p) ≠ (i.castSucc < q) then (1 : ℝ) else 0) := by
  have hcase : ∀ a b : Fin (r + 1), a ≤ b →
      t b - t a = ∑ i : Fin r, (t i.succ - t i.castSucc) *
        (if (i.castSucc < a) ≠ (i.castSucc < b) then (1 : ℝ) else 0) := by
    intro a b hab
    have h1 := OMA.mo486646_telescoping t b
    have h2 := OMA.mo486646_telescoping t a
    have hsub : t b - t a = (t b - t 0) - (t a - t 0) := by ring
    rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : i.castSucc < a
    · have hb : i.castSucc < b := lt_of_lt_of_le ha hab
      simp [ha, hb]
    · by_cases hb : i.castSucc < b
      · simp [ha, hb]
      · simp [ha, hb]
  rcases le_total p q with hpq | hqp
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht.monotone hpq))]
    exact hcase p q hpq
  · rw [abs_of_nonneg (sub_nonneg.mpr (ht.monotone hqp))]
    have h := hcase q p hqp
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    by_cases ha : i.castSucc < p <;> by_cases hb : i.castSucc < q <;> simp [ha, hb]

private lemma OMA.mo486646_almost_inv {G : Type} [Group G] (hA : IsAmenable G)
    (S : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : G →₀ ℝ, (∀ x, 0 ≤ μ x) ∧ (∑ x ∈ μ.support, μ x = 1) ∧
      let U : Finset G := μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·))
      ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| < ε := by
  obtain ⟨m, hm_one, hm_pos, hm_inv⟩ := hA
  let L1 := lp (fun _ : G => ℝ) 1
  let E := {g : G // g ∈ S} → L1
  let toL1 (μ : G →₀ ℝ) : L1 :=
    ⟨fun x => μ x, by
      show Memℓp (fun x => μ x) 1
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      refine summable_of_ne_finset_zero (s := μ.support) fun x hx => ?_
      simp [Finsupp.notMem_support_iff.mp hx]⟩
  have htoL1_add : ∀ μ₁ μ₂ : G →₀ ℝ, toL1 (μ₁ + μ₂) = toL1 μ₁ + toL1 μ₂ := by
    intro μ₁ μ₂; apply lp.ext; funext x; rfl
  have htoL1_sub : ∀ μ₁ μ₂ : G →₀ ℝ, toL1 (μ₁ - μ₂) = toL1 μ₁ - toL1 μ₂ := by
    intro μ₁ μ₂; apply lp.ext; funext x; rfl
  have htoL1_smul : ∀ (a : ℝ) (μ : G →₀ ℝ), toL1 (a • μ) = a • toL1 μ := by
    intro a μ; apply lp.ext; funext x; rfl
  have htoL1_single : ∀ (y : G) (c : ℝ), toL1 (Finsupp.single y c) = lp.single 1 y c := by
    intro y c
    apply lp.ext; funext x
    change Finsupp.single y c x = (lp.single 1 y c : L1) x
    rw [lp.single_apply, Finsupp.single_apply, Pi.single_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  let shift (g : G) (μ : G →₀ ℝ) : G →₀ ℝ := μ.mapDomain (g * ·)
  have hshift_apply : ∀ (g : G) (μ : G →₀ ℝ) (x : G), shift g μ x = μ (g⁻¹ * x) := by
    intro g μ x
    have hinj : Function.Injective (fun y : G => g * y) := mul_right_injective g
    have h1 := Finsupp.mapDomain_apply hinj μ (g⁻¹ * x)
    simpa [shift] using h1
  have hshift_add : ∀ g μ₁ μ₂, shift g (μ₁ + μ₂) = shift g μ₁ + shift g μ₂ :=
    fun g μ₁ μ₂ => Finsupp.mapDomain_add
  have hshift_smul : ∀ g (a : ℝ) μ, shift g (a • μ) = a • shift g μ :=
    fun g a μ => Finsupp.mapDomain_smul a μ
  let P : Set (G →₀ ℝ) := {μ | (∀ x, 0 ≤ μ x) ∧ ∑ x ∈ μ.support, μ x = 1}
  let T : (G →₀ ℝ) → E := fun μ g => toL1 (shift g.1 μ - μ)
  let C : Set E := T '' P
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
    refine ⟨a • μ₁ + b • μ₂, ⟨?_, ?_⟩, ?_⟩
    · intro x
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hμ₁.1 x)) (mul_nonneg hb (hμ₂.1 x))
    · have hsub : (a • μ₁ + b • μ₂).support ⊆ μ₁.support ∪ μ₂.support :=
        Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
      rw [Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hs1 : ∑ x ∈ μ₁.support ∪ μ₂.support, μ₁ x = 1 := by
        rw [← Finset.sum_subset Finset.subset_union_left
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
        exact hμ₁.2
      have hs2 : ∑ x ∈ μ₁.support ∪ μ₂.support, μ₂ x = 1 := by
        rw [← Finset.sum_subset Finset.subset_union_right
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
        exact hμ₂.2
      rw [hs1, hs2]; linarith
    · funext g
      change toL1 (shift g.1 (a • μ₁ + b • μ₂) - (a • μ₁ + b • μ₂)) =
        a • toL1 (shift g.1 μ₁ - μ₁) + b • toL1 (shift g.1 μ₂ - μ₂)
      rw [hshift_add, hshift_smul, hshift_smul]
      have hlin : a • shift g.1 μ₁ + b • shift g.1 μ₂ - (a • μ₁ + b • μ₂) =
          a • (shift g.1 μ₁ - μ₁) + b • (shift g.1 μ₂ - μ₂) := by
        ext x; simp; ring
      rw [hlin, htoL1_add, htoL1_smul, htoL1_smul]
  have h0_mem : (0 : E) ∈ closure C := by
    by_contra h0
    obtain ⟨Φ, u, hΦ0, hΦC⟩ := geometric_hahn_banach_point_closed hC_conv.closure isClosed_closure h0
    rw [map_zero] at hΦ0
    let f (g : {g : G // g ∈ S}) : lp (fun _ : G => ℝ) ⊤ :=
      ⟨fun x => Φ (Pi.single g (lp.single 1 x (1 : ℝ))), by
        show Memℓp (fun x => Φ (Pi.single g (lp.single 1 x (1 : ℝ)))) ⊤
        rw [memℓp_infty_iff]
        refine ⟨‖Φ‖, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc ‖Φ (Pi.single g (lp.single 1 x (1 : ℝ)))‖
            ≤ ‖Φ‖ * ‖Pi.single (M := fun _ : {g : G // g ∈ S} => L1) g (lp.single 1 x (1 : ℝ))‖ :=
              Φ.le_opNorm _
          _ ≤ ‖Φ‖ * 1 := by
              gcongr
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro g'
              by_cases hg' : g' = g
              · subst hg'
                simp only [Pi.single_eq_same]
                rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
                simp
              · simp [Pi.single_eq_of_ne hg']
          _ = ‖Φ‖ := mul_one _⟩
    let fshift (g : {g : G // g ∈ S}) : lp (fun _ : G => ℝ) ⊤ :=
      ⟨fun x => (f g) (g.1 * x), by
        show Memℓp (fun x => (f g) (g.1 * x)) ⊤
        have hf := lp.memℓp (f g)
        rw [memℓp_infty_iff] at hf ⊢
        obtain ⟨B, hB⟩ := hf
        refine ⟨B, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact hB ⟨g.1 * x, rfl⟩⟩
    have hshift_eq : ∀ g : {g : G // g ∈ S}, m (fshift g) = m (f g) := by
      intro g
      exact hm_inv g.1⁻¹ (f g) (fshift g) (fun x => by simp [fshift])
    let h : lp (fun _ : G => ℝ) ⊤ := ∑ g : {g : G // g ∈ S}, (fshift g - f g)
    have hmh : m h = 0 := by
      simp only [h, map_sum, map_sub, hshift_eq, sub_self, Finset.sum_const_zero]
    have hval : ∀ y : G, u < h y := by
      intro y
      let μy : G →₀ ℝ := Finsupp.single y 1
      have hμyP : μy ∈ P := by
        refine ⟨fun x => ?_, ?_⟩
        · simp only [μy, Finsupp.single_apply]; split_ifs <;> norm_num
        · simp [μy]
      have hTμ : T μy ∈ closure C := subset_closure ⟨μy, hμyP, rfl⟩
      have hlt : u < Φ (T μy) := hΦC (T μy) hTμ
      have hTeq : T μy = ∑ g : {g : G // g ∈ S},
          Pi.single g (lp.single 1 (g.1 * y) (1 : ℝ) - lp.single 1 y (1 : ℝ)) := by
        funext g
        rw [Finset.sum_apply, Finset.sum_eq_single g]
        · rw [Pi.single_eq_same]
          change toL1 (shift g.1 (Finsupp.single y 1) - Finsupp.single y 1) = _
          rw [htoL1_sub, htoL1_single]
          have hs : shift g.1 (Finsupp.single y (1 : ℝ)) = Finsupp.single (g.1 * y) 1 :=
            Finsupp.mapDomain_single
          rw [hs, htoL1_single]
        · intro g' _ hg'
          exact Pi.single_eq_of_ne (Ne.symm hg') _
        · intro hg; exact absurd (Finset.mem_univ g) hg
      have hΦeq : Φ (T μy) = h y := by
        rw [hTeq, map_sum]
        have hsum_eval : ∀ (Tset : Finset {g : G // g ∈ S}),
            (∑ g ∈ Tset, (fshift g - f g)) y = ∑ g ∈ Tset, ((fshift g) y - (f g) y) := by
          intro Tset
          induction Tset using Finset.cons_induction with
          | empty =>
            change (0 : lp (fun _ : G => ℝ) ⊤) y = 0
            rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change (fshift a - f a) y + (∑ x ∈ s, (fshift x - f x)) y = _
            rw [ih]; rfl
        rw [hsum_eval Finset.univ]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Pi.single_sub, map_sub]
      rwa [hΦeq] at hlt
    let const1 : lp (fun _ : G => ℝ) ⊤ :=
      ⟨fun _ => 1, by
        show Memℓp (fun _ : G => (1 : ℝ)) ⊤
        rw [memℓp_infty_iff]
        refine ⟨1, ?_⟩
        rintro _ ⟨_, rfl⟩; norm_num⟩
    have hnonneg : ∀ y : G, 0 ≤ (h - u • const1) y := by
      intro y
      change 0 ≤ h y - u * 1
      linarith [hval y]
    have hm_nonneg : 0 ≤ m (h - u • const1) := hm_pos _ hnonneg
    rw [map_sub, map_smul, smul_eq_mul, hmh, hm_one const1 (fun _ => rfl)] at hm_nonneg
    linarith
  have hδpos : (0 : ℝ) < ε / ((S.card : ℝ) + 1) := by positivity
  obtain ⟨y, hyC, hynorm⟩ := Metric.mem_closure_iff.mp h0_mem (ε / ((S.card : ℝ) + 1)) hδpos
  obtain ⟨μ, hμP, rfl⟩ := hyC
  let U : Finset G := μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·))
  have hnorm_eq : ∀ (g : {g : G // g ∈ S}),
      ‖T μ g‖ = ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| := by
    intro g
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    rw [tsum_eq_sum (s := U)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      change ‖shift g.1 μ x - μ x‖ = |μ (g.1⁻¹ * x) - μ x|
      rw [hshift_apply, Real.norm_eq_abs]
    · intro x hxU
      change ‖shift g.1 μ x - μ x‖ = 0
      rw [hshift_apply]
      have hx1 : μ x = 0 := by
        rw [← Finsupp.notMem_support_iff]
        intro hmem
        exact hxU (Finset.mem_union_left _ hmem)
      have hx2 : μ (g.1⁻¹ * x) = 0 := by
        rw [← Finsupp.notMem_support_iff]
        intro hmem
        apply hxU
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨g.1, g.2, Finset.mem_image.mpr ⟨g.1⁻¹ * x, hmem, by simp⟩⟩
      simp [hx1, hx2]
  have hL1_lt : ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| < ε := by
    have h1 : ∑ g : {g : G // g ∈ S}, ‖T μ g‖ < ε := by
      have hle : ∀ g : {g : G // g ∈ S}, ‖T μ g‖ < ε / ((S.card : ℝ) + 1) := by
        intro g
        have hdist : ‖T μ‖ < ε / ((S.card : ℝ) + 1) := by
          simpa [dist_zero_left] using hynorm
        exact lt_of_le_of_lt (norm_le_pi_norm (T μ) g) hdist
      calc ∑ g : {g : G // g ∈ S}, ‖T μ g‖
          ≤ ∑ _g : {g : G // g ∈ S}, (ε / ((S.card : ℝ) + 1)) :=
            Finset.sum_le_sum fun g _ => (hle g).le
        _ = (S.card : ℝ) * (ε / ((S.card : ℝ) + 1)) := by simp
        _ < ε := by
            have hS1 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hS1]
            nlinarith
    have h2 : ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| =
        ∑ g : {g : G // g ∈ S}, ‖T μ g‖ := by
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun g _ => (hnorm_eq g).symm
    linarith
  exact ⟨μ, hμP.1, hμP.2, hL1_lt⟩

private lemma OMA.mo486646_symm_eq {G : Type} [Group G]
    (S : Finset G) (μ : G →₀ ℝ)
    (U : Finset G) (hU_def : U = μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·)))
    (r : ℕ) (t : Fin (r + 1) ↪o ℝ) (ht0 : t 0 = 0)
    (g : {g : G // g ∈ S}) (i : Fin r) :
    let F : Finset G := U.filter (fun x => t i.castSucc < μ x)
    ((symmDiff F (F.image (g.1 * ·))).card : ℝ) =
    ∑ x ∈ U, (if (t i.castSucc < μ (g.1⁻¹ * x)) ≠ (t i.castSucc < μ x) then (1 : ℝ) else 0) := by
  intro F
  have hmem_F : ∀ y : G, y ∈ F ↔ t i.castSucc < μ y := by
    intro y
    simp only [F, Finset.mem_filter, and_iff_right_iff_imp]
    intro hlt
    have hpos : 0 < μ y := lt_of_le_of_lt (ht0 ▸ t.monotone (Fin.zero_le _)) hlt
    exact hU_def ▸ Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hpos.ne')
  have hmem_img : ∀ x : G, x ∈ F.image (g.1 * ·) ↔ t i.castSucc < μ (g.1⁻¹ * x) := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using (hmem_F y).mp hy
    · intro hlt
      exact ⟨g.1⁻¹ * x, (hmem_F _).mpr hlt, by simp⟩
  have hsub : symmDiff F (F.image (g.1 * ·)) ⊆ U := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (Finset.mem_filter.mp h1).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      have hpos : 0 < μ y := lt_of_le_of_lt (ht0 ▸ t.monotone (Fin.zero_le _))
        (Finset.mem_filter.mp hy).2
      rw [hU_def]
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨g.1, g.2, Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr hpos.ne', rfl⟩⟩
  have hfilt : symmDiff F (F.image (g.1 * ·)) =
      U.filter (fun x => (t i.castSucc < μ (g.1⁻¹ * x)) ≠ (t i.castSucc < μ x)) := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · intro hx
      refine ⟨hsub hx, ?_⟩
      rw [Finset.mem_symmDiff, hmem_F, hmem_img] at hx
      intro heq
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (heq.mpr h1)
      · exact h2 (heq.mp h1)
    · rintro ⟨_, hne⟩
      rw [Finset.mem_symmDiff, hmem_F, hmem_img]
      by_cases h1 : t i.castSucc < μ x
      · exact Or.inl ⟨h1, fun h2 => hne (propext ⟨fun _ => h1, fun _ => h2⟩)⟩
      · by_cases h2 : t i.castSucc < μ (g.1⁻¹ * x)
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (propext ⟨fun h => absurd h h2, fun h => absurd h h1⟩) hne
  rw [hfilt, Finset.sum_boole]

private lemma OMA.mo486646_pigeonhole {r : ℕ} (w a b : Fin r → ℝ) (ε : ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∑ i, w i * a i = 1) (hb : ∑ i, w i * b i < ε) :
    ∃ i : Fin r, b i < ε * a i := by
  by_contra hall
  push Not at hall
  have hge : ∑ i : Fin r, w i * (ε * a i) ≤ ∑ i : Fin r, w i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall i) (hw i).le
  have hlhs : ∑ i : Fin r, w i * (ε * a i) = ε := by
    calc ∑ i : Fin r, w i * (ε * a i)
        = ε * ∑ i : Fin r, w i * a i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ε := by rw [ha, mul_one]
  linarith

private lemma OMA.mo486646_F_sum {G : Type} [Group G]
    (S : Finset G) (μ : G →₀ ℝ) (hμ_sum : ∑ x ∈ μ.support, μ x = 1)
    (U : Finset G) (hU_def : U = μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·)))
    (r : ℕ) (t : Fin (r + 1) ↪o ℝ) (ht0 : t 0 = 0)
    (hμ_rng : ∀ x ∈ U, ∃ p : Fin (r + 1), t p = μ x) :
    ∑ i : Fin r, (t i.succ - t i.castSucc) * ((U.filter (fun x => t i.castSucc < μ x)).card : ℝ) = 1 := by
  have hUsum : ∑ x ∈ U, μ x = 1 := by
    have hsub : μ.support ⊆ U := hU_def ▸ Finset.subset_union_left
    rw [← Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
    exact hμ_sum
  rw [← hUsum]
  have hpt : ∀ x ∈ U, μ x = ∑ i : Fin r, (t i.succ - t i.castSucc) *
      (if t i.castSucc < μ x then (1 : ℝ) else 0) := by
    intro x hx
    obtain ⟨p, hp⟩ := hμ_rng x hx
    rw [← hp]
    have htel := OMA.mo486646_telescoping t p
    rw [ht0, sub_zero] at htel
    calc t p = ∑ i : Fin r, (t i.succ - t i.castSucc) * (if i.castSucc < p then (1 : ℝ) else 0) := htel
      _ = ∑ i : Fin r, (t i.succ - t i.castSucc) * (if t i.castSucc < t p then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [t.lt_iff_lt]
  calc ∑ i : Fin r, (t i.succ - t i.castSucc) * ((U.filter (fun x => t i.castSucc < μ x)).card : ℝ)
      = ∑ i : Fin r, ∑ x ∈ U, (t i.succ - t i.castSucc) *
          (if t i.castSucc < μ x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ = ∑ x ∈ U, ∑ i : Fin r, (t i.succ - t i.castSucc) *
          (if t i.castSucc < μ x then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ x ∈ U, μ x := Finset.sum_congr rfl fun x hx => (hpt x hx).symm

private lemma OMA.mo486646_layer_inner {G : Type} [Group G]
    (S : Finset G) (μ : G →₀ ℝ)
    (U : Finset G) (hU_def : U = μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·)))
    (r : ℕ) (t : Fin (r + 1) ↪o ℝ) (ht0 : t 0 = 0)
    (hμ_rng_all : ∀ x : G, ∃ p : Fin (r + 1), t p = μ x) (g : {g : G // g ∈ S}) :
    ∑ i : Fin r, (t i.succ - t i.castSucc) *
      ((symmDiff (U.filter (fun x => t i.castSucc < μ x))
        ((U.filter (fun x => t i.castSucc < μ x)).image (g.1 * ·))).card : ℝ) =
    ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| := by
  calc ∑ i : Fin r, (t i.succ - t i.castSucc) *
          ((symmDiff (U.filter (fun x => t i.castSucc < μ x))
            ((U.filter (fun x => t i.castSucc < μ x)).image (g.1 * ·))).card : ℝ)
      = ∑ i : Fin r, ∑ x ∈ U, (t i.succ - t i.castSucc) *
          (if (t i.castSucc < μ (g.1⁻¹ * x)) ≠ (t i.castSucc < μ x) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [OMA.mo486646_symm_eq S μ U hU_def r t ht0 g i, Finset.mul_sum]
    _ = ∑ x ∈ U, ∑ i : Fin r, (t i.succ - t i.castSucc) *
          (if (t i.castSucc < μ (g.1⁻¹ * x)) ≠ (t i.castSucc < μ x) then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨p, hp⟩ := hμ_rng_all (g.1⁻¹ * x)
        obtain ⟨q, hq⟩ := hμ_rng_all x
        rw [← hp, ← hq, OMA.mo486646_abs_telescoping t t.strictMono p q]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : t i.castSucc < t p ↔ i.castSucc < p := t.lt_iff_lt
        have h2 : t i.castSucc < t q ↔ i.castSucc < q := t.lt_iff_lt
        simp only [h1, h2]

private lemma OMA.mo486646_finish {G : Type} [Group G] (S : Finset G) (ε : ℝ) (hε : 0 < ε)
    (F₀ : Finset G)
    (hi : ∑ g ∈ S.attach, ((symmDiff F₀ (F₀.image (g.1 * ·))).card : ℝ) < ε * (F₀.card : ℝ)) :
    F₀.Nonempty ∧ ∀ g ∈ S, ((symmDiff F₀ (F₀.image (g * ·))).card : ℝ) / (F₀.card : ℝ) < ε := by
  have hFne : F₀.Nonempty := by
    have hsum_nn : 0 ≤ ∑ g ∈ S.attach, ((symmDiff F₀ (F₀.image (g.1 * ·))).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcard_pos : (0 : ℝ) < (F₀.card : ℝ) :=
      pos_of_mul_pos_right (lt_of_le_of_lt hsum_nn hi) hε.le
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  refine ⟨hFne, fun g hg => ?_⟩
  have hcard_pos : (0 : ℝ) < (F₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  rw [div_lt_iff₀ hcard_pos]
  have hle_gen : ∀ (v : G → ℝ), (∀ x, 0 ≤ v x) → v g ≤ ∑ g' ∈ S.attach, v g'.1 := fun v hv =>
    Finset.single_le_sum (f := fun g' : {x // x ∈ S} => v g'.1) (fun _ _ => hv _)
      (Finset.mem_attach S ⟨g, hg⟩)
  have hle := hle_gen (fun x => ((symmDiff F₀ (F₀.image (x * ·))).card : ℝ))
    (fun _ => Nat.cast_nonneg _)
  exact lt_of_le_of_lt hle hi

private lemma OMA.mo486646_layer_cake {G : Type} [Group G]
    (S : Finset G) (ε : ℝ) (hε : 0 < ε) (μ : G →₀ ℝ) (hμ_sum : ∑ x ∈ μ.support, μ x = 1)
    (U : Finset G) (hU_def : U = μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·)))
    (hL1_lt : ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| < ε)
    (r : ℕ) (t : Fin (r + 1) ↪o ℝ) (ht0 : t 0 = 0)
    (hμ_rng : ∀ x ∈ U, ∃ p : Fin (r + 1), t p = μ x) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) / (F.card : ℝ) < ε := by
  have hμ_rng_all : ∀ x : G, ∃ p : Fin (r + 1), t p = μ x := by
    intro x
    by_cases hx : x ∈ U
    · exact hμ_rng x hx
    · refine ⟨0, ?_⟩
      rw [ht0]
      symm
      rw [← Finsupp.notMem_support_iff]
      intro hmem
      exact hx (hU_def ▸ Finset.mem_union_left _ hmem)
  let F (i : Fin r) : Finset G := U.filter (fun x => t i.castSucc < μ x)
  have hF_sum : ∑ i : Fin r, (t i.succ - t i.castSucc) * ((F i).card : ℝ) = 1 :=
    OMA.mo486646_F_sum S μ hμ_sum U hU_def r t ht0 hμ_rng
  have hlayer : ∑ i : Fin r, (t i.succ - t i.castSucc) *
      ∑ g ∈ S.attach, ((symmDiff (F i) ((F i).image (g.1 * ·))).card : ℝ) =
      ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| := by
    calc ∑ i : Fin r, (t i.succ - t i.castSucc) *
            ∑ g ∈ S.attach, ((symmDiff (F i) ((F i).image (g.1 * ·))).card : ℝ)
        = ∑ i : Fin r, ∑ g ∈ S.attach, (t i.succ - t i.castSucc) *
            ((symmDiff (F i) ((F i).image (g.1 * ·))).card : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ g ∈ S.attach, ∑ i : Fin r, (t i.succ - t i.castSucc) *
            ((symmDiff (F i) ((F i).image (g.1 * ·))).card : ℝ) := Finset.sum_comm
      _ = ∑ g ∈ S.attach, ∑ x ∈ U, |μ (g.1⁻¹ * x) - μ x| :=
          Finset.sum_congr rfl fun g _ =>
            OMA.mo486646_layer_inner S μ U hU_def r t ht0 hμ_rng_all g
  obtain ⟨i, hi⟩ := OMA.mo486646_pigeonhole
    (fun i => t i.succ - t i.castSucc)
    (fun i => ((F i).card : ℝ))
    (fun i => ∑ g ∈ S.attach, ((symmDiff (F i) ((F i).image (g.1 * ·))).card : ℝ))
    ε
    (fun i => sub_pos.mpr (t.strictMono Fin.castSucc_lt_succ))
    hF_sum
    (by rw [hlayer]; exact hL1_lt)
  exact ⟨F i, OMA.mo486646_finish S ε hε (F i) hi⟩

private lemma OMA.mo486646_folner_finset {G : Type} [Group G] (hA : IsAmenable G)
    (S : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ S, ((symmDiff F (F.image (g * ·))).card : ℝ) / (F.card : ℝ) < ε := by
  obtain ⟨μ, hμ_nn, hμ_sum, hL1_lt⟩ := OMA.mo486646_almost_inv hA S ε hε
  let U : Finset G := μ.support ∪ S.biUnion (fun g => μ.support.image (g * ·))
  let V : Finset ℝ := insert 0 (U.image μ)
  have h0V : (0 : ℝ) ∈ V := Finset.mem_insert_self 0 _
  have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0V⟩
  let r : ℕ := V.card - 1
  have hr : V.card = r + 1 := (Nat.sub_add_cancel hVpos).symm
  let t : Fin (r + 1) ↪o ℝ := V.orderEmbOfFin hr
  have ht0 : t 0 = 0 := by
    have hmem : t 0 ∈ V := V.orderEmbOfFin_mem hr 0
    have hge : 0 ≤ t 0 := by
      rcases Finset.mem_insert.mp hmem with h0 | h
      · rw [h0]
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
        rw [← hx]
        exact hμ_nn x
    have h0rng : (0 : ℝ) ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact h0V
    obtain ⟨k, hk⟩ := h0rng
    have hle : t 0 ≤ t k := t.monotone (Fin.zero_le k)
    rw [hk] at hle
    exact le_antisymm hle hge
  have hμ_rng : ∀ x ∈ U, ∃ p : Fin (r + 1), t p = μ x := by
    intro x hx
    have hmem : μ x ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem μ hx)
    exact hmem
  exact OMA.mo486646_layer_cake S ε hε μ hμ_sum U rfl hL1_lt r t ht0 hμ_rng

theorem OMA.solution : type_of% @OMA.S_mo_486646.main := by
  intro G _ hA
  let J := Finset G × OrderDual {ε : ℝ // 0 < ε}
  have hdir : IsDirected J (· ≤ ·) :=
    ⟨fun a b =>
      ⟨(a.1 ∪ b.1, OrderDual.toDual ⟨min (OrderDual.ofDual a.2).1 (OrderDual.ofDual b.2).1,
          lt_min (OrderDual.ofDual a.2).2 (OrderDual.ofDual b.2).2⟩),
        ⟨Finset.subset_union_left,
          show min (OrderDual.ofDual a.2).1 (OrderDual.ofDual b.2).1 ≤ (OrderDual.ofDual a.2).1 from
            min_le_left _ _⟩,
        ⟨Finset.subset_union_right,
          show min (OrderDual.ofDual a.2).1 (OrderDual.ofDual b.2).1 ≤ (OrderDual.ofDual b.2).1 from
            min_le_right _ _⟩⟩⟩
  have hne : Nonempty J := ⟨(∅, OrderDual.toDual ⟨1, one_pos⟩)⟩
  let F : J → Finset G := fun j =>
    Classical.choose (OMA.mo486646_folner_finset hA j.1 (OrderDual.ofDual j.2).1 (OrderDual.ofDual j.2).2)
  have hF : ∀ j : J, (F j).Nonempty ∧
      ∀ g ∈ j.1, ((symmDiff (F j) ((F j).image (g * ·))).card : ℝ) / ((F j).card : ℝ) <
        (OrderDual.ofDual j.2).1 :=
    fun j => Classical.choose_spec
      (OMA.mo486646_folner_finset hA j.1 (OrderDual.ofDual j.2).1 (OrderDual.ofDual j.2).2)
  refine ⟨J, inferInstance, hdir, hne, F, fun j => (hF j).1, fun g => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨({g}, OrderDual.toDual ⟨ε, hε⟩), fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ ((symmDiff (F j) ((F j).image (g * ·))).card : ℝ) / ((F j).card : ℝ) := by
    positivity
  rw [abs_of_nonneg hnn]
  have hgj : g ∈ j.1 := hj.1 (Finset.mem_singleton_self g)
  have hεj : (OrderDual.ofDual j.2).1 ≤ ε := hj.2
  exact lt_of_lt_of_le ((hF j).2 g hgj) hεj
