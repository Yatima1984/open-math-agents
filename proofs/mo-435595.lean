import OMAStatements.S_mo_435595

/-!
Proof of mo-435595: a topological group with Kazhdan's property (T) cannot admit a closed
finite-index subgroup `H ≤ G` with a continuous surjective homomorphism `φ : H → ℤ`.

We form the Hilbert direct sum `ℋ = ℓ²(ℕ, ℂ^(G ⧸ H))` carrying the diagonal induced unitary
representations `π_n = Ind_H^G (χ_n)` of the characters `χ_n(h) = exp(i φ(h) / (n + 1))`.
Since `H` is open and `ℤ` is discrete, the cocycle `g ↦ (g⁻¹ • q, φ(cocycle g q))` is locally
constant, so `π` is strongly continuous (in fact locally constant). Each `π_n` has no nonzero
invariant vector (using surjectivity of `φ`), hence `π` has no nonzero invariant vector. On the
other hand, on any compact `K ⊆ G`, `|φ(cocycle g q)|` is uniformly bounded, so the constant unit
vectors `w_n` concentrated in summand `n` are almost invariant — contradicting property (T).
-/

open OMA.S_mo_435595 Set Filter Topology

private lemma OMA.mo435595_norm_exp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have h1 : Complex.exp (Complex.I * (t : ℂ)) - 1 =
      (Real.cos t - 1 : ℝ) + (Real.sin t : ℝ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h2
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have h2 := Real.sin_two_mul (t / 2)
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h2
      linarith
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    nlinarith
  have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq2 : 4 * Real.sin (t / 2) ^ 2 ≤ |t| ^ 2 := by
    have h2 : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (t / 2))]
    rw [sq_abs, sq_abs] at h2
    rw [sq_abs]
    linarith [show 4 * (t / 2) ^ 2 = t ^ 2 by ring]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

private lemma OMA.mo435595_isOpen_of_closed_finiteIndex {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex] (hHclosed : IsClosed (H : Set G)) :
    IsOpen (H : Set G) := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let q1 : G ⧸ H := ((1 : G) : G ⧸ H)
  let s : G ⧸ H → G := fun q => Quotient.out q
  have hcompl : (H : Set G)ᶜ =
      ⋃ q ∈ (Finset.univ.erase q1), (fun g : G => (s q)⁻¹ * g) ⁻¹' (H : Set G) := by
    ext g
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_preimage]
    constructor
    · intro hg
      refine ⟨(g : G ⧸ H), ?_, ?_⟩
      · intro heq
        have hmem : (1 : G)⁻¹ * g ∈ H := QuotientGroup.eq.mp heq.symm
        rw [inv_one, one_mul] at hmem
        exact hg hmem
      · have hmk : ((s (g : G ⧸ H) : G) : G ⧸ H) = (g : G ⧸ H) := Quotient.out_eq _
        exact QuotientGroup.eq.mp hmk
    · rintro ⟨q, hq1, hmem⟩ hg
      have hmk : ((s q : G) : G ⧸ H) = (g : G ⧸ H) := QuotientGroup.eq.mpr hmem
      have hq : q = (g : G ⧸ H) := (Quotient.out_eq q).symm.trans hmk
      have hg1 : (g : G ⧸ H) = q1 := by
        apply QuotientGroup.eq.mpr
        simpa using H.inv_mem hg
      exact hq1 (hq.trans hg1)
  rw [← isClosed_compl_iff, hcompl]
  exact (Finset.univ.erase q1).finite_toSet.isClosed_biUnion fun q _ =>
    hHclosed.preimage (continuous_const.mul continuous_id)

theorem OMA.solution : type_of% @OMA.S_mo_435595.main := by
  intro G _ _ _ _ hT
  rintro ⟨H, hFI, hHclosed, φ, hφ_mul, hφ_cont, hφ_surj⟩
  classical
  have : H.FiniteIndex := hFI
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let q1 : G ⧸ H := ((1 : G) : G ⧸ H)
  have hHopen : IsOpen (H : Set G) := OMA.mo435595_isOpen_of_closed_finiteIndex H hHclosed
  have hφ_one : φ 1 = 0 := by
    have := hφ_mul 1 1
    rw [mul_one] at this
    omega
  have hφ_inv : ∀ a : H, φ a⁻¹ = -φ a := by
    intro a
    have := hφ_mul a a⁻¹
    rw [mul_inv_cancel, hφ_one] at this
    omega
  let s : G ⧸ H → G := fun q => if q = q1 then 1 else Quotient.out q
  have hs_mk : ∀ q : G ⧸ H, (s q : G ⧸ H) = q := by
    intro q
    dsimp [s]
    split_ifs with hq
    · rw [hq]
    · exact Quotient.out_eq q
  have hs_one : s q1 = 1 := if_pos rfl
  have hsmul_mk : ∀ (g x : G), g • ((x : G) : G ⧸ H) = ((g * x : G) : G ⧸ H) := fun _ _ => rfl
  let cocycle : G → G ⧸ H → H := fun g q =>
    ⟨(s (g⁻¹ • q))⁻¹ * (g⁻¹ * s q), by
      apply QuotientGroup.eq.mp
      rw [hs_mk, ← hsmul_mk, hs_mk]⟩
  have hcoc_one : ∀ q : G ⧸ H, cocycle 1 q = 1 := by
    intro q
    ext
    simp [cocycle]
  have hcoc_mul : ∀ g₁ g₂ : G, ∀ q : G ⧸ H,
      cocycle (g₁ * g₂) q = cocycle g₂ (g₁⁻¹ • q) * cocycle g₁ q := by
    intro g₁ g₂ q
    ext
    simp only [cocycle, Subgroup.coe_mul, mul_inv_rev, mul_smul]
    group
  have hsmul_loc : ∀ (g₀ : G) (q : G ⧸ H),
      ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧ ∀ g ∈ U, g⁻¹ • q = g₀⁻¹ • q := by
    intro g₀ q
    let U : Set G := (fun g : G => (s q)⁻¹ * (g₀ * g⁻¹) * s q) ⁻¹' (H : Set G)
    refine ⟨U, hHopen.preimage (((continuous_const.mul (continuous_const.mul continuous_inv)).mul
      continuous_const)), ?_, ?_⟩
    · show (s q)⁻¹ * (g₀ * g₀⁻¹) * s q ∈ (H : Set G)
      simp [H.one_mem]
    · intro g hg
      have hmem : (g₀⁻¹ * s q)⁻¹ * (g⁻¹ * s q) ∈ H := by
        have : (g₀⁻¹ * s q)⁻¹ * (g⁻¹ * s q) = (s q)⁻¹ * (g₀ * g⁻¹) * s q := by group
        rw [this]
        exact hg
      have heq := QuotientGroup.eq.mpr hmem
      rw [← hsmul_mk, ← hsmul_mk, hs_mk] at heq
      exact heq.symm
  have hφcoc_loc : ∀ (g₀ : G) (q : G ⧸ H),
      ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧
        ∀ g ∈ U, g⁻¹ • q = g₀⁻¹ • q ∧ φ (cocycle g q) = φ (cocycle g₀ q) := by
    intro g₀ q
    obtain ⟨U₁, hU₁open, hg₀U₁, hU₁⟩ := hsmul_loc g₀ q
    let ψ : G → G := fun g => (s (g₀⁻¹ • q))⁻¹ * (g⁻¹ * s q)
    have hψ_cont : Continuous ψ := continuous_const.mul (continuous_inv.mul continuous_const)
    have hψ_mem : ∀ g ∈ U₁, ψ g ∈ H := by
      intro g hg
      have heq := hU₁ g hg
      have hmem := (cocycle g q).2
      simpa [cocycle, ψ, heq] using hmem
    let fH : U₁ → H := fun g => ⟨ψ g.1, hψ_mem g.1 g.2⟩
    have hfH_cont : Continuous fH := (hψ_cont.comp continuous_subtype_val).subtype_mk _
    have hcomp_cont : Continuous (fun g : U₁ => φ (fH g)) := hφ_cont.comp hfH_cont
    have hopen_pre : IsOpen ((fun g : U₁ => φ (fH g)) ⁻¹' {φ (cocycle g₀ q)}) :=
      (isOpen_discrete _).preimage hcomp_cont
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen_pre
    refine ⟨U₁ ∩ V, hU₁open.inter hVopen, ⟨hg₀U₁, ?_⟩, ?_⟩
    · have hmem0 : (⟨g₀, hg₀U₁⟩ : U₁) ∈ (fun g : U₁ => φ (fH g)) ⁻¹' {φ (cocycle g₀ q)} := by
        show φ (fH ⟨g₀, hg₀U₁⟩) = φ (cocycle g₀ q)
        rfl
      rw [← hVeq] at hmem0
      exact hmem0
    · intro g ⟨hgU₁, hgV⟩
      refine ⟨hU₁ g hgU₁, ?_⟩
      have hmem : (⟨g, hgU₁⟩ : U₁) ∈ (fun g : U₁ => φ (fH g)) ⁻¹' {φ (cocycle g₀ q)} := by
        rw [← hVeq]
        exact hgV
      have heq1 : φ (fH ⟨g, hgU₁⟩) = φ (cocycle g₀ q) := hmem
      have hcoceq : fH ⟨g, hgU₁⟩ = cocycle g q := by
        ext
        simp [fH, ψ, cocycle, hU₁ g hgU₁]
      rwa [← hcoceq]
  let phase (n : ℕ) (g : G) (q : G ⧸ H) : ℂ :=
    Complex.exp (((-((φ (cocycle g q) : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hphase_norm : ∀ n g q, ‖phase n g q‖ = 1 := fun n g q =>
    Complex.norm_exp_ofReal_mul_I _
  let E := EuclideanSpace ℂ (G ⧸ H)
  let πn_fun (n : ℕ) (g : G) (v : E) : E :=
    WithLp.toLp 2 (fun q : G ⧸ H => phase n g q * v (g⁻¹ • q))
  have hπn_norm : ∀ n g v, ‖πn_fun n g v‖ = ‖v‖ := by
    intro n g v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [πn_fun, norm_mul, hphase_norm, one_mul]
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ => rfl)
  let πn_lin (n : ℕ) (g : G) : E →ₗ[ℂ] E :=
    { toFun := πn_fun n g
      map_add' := fun u v => by
        ext q
        change phase n g q * (u (g⁻¹ • q) + v (g⁻¹ • q)) =
          phase n g q * u (g⁻¹ • q) + phase n g q * v (g⁻¹ • q)
        ring
      map_smul' := fun c v => by
        ext q
        change phase n g q * (c * v (g⁻¹ • q)) = c * (phase n g q * v (g⁻¹ • q))
        ring }
  have hπn_one : ∀ n v, πn_lin n 1 v = v := by
    intro n v
    ext q
    simp [πn_lin, πn_fun, phase, hcoc_one, hφ_one]
  have hπn_mul : ∀ n g₁ g₂ v, πn_lin n (g₁ * g₂) v = πn_lin n g₁ (πn_lin n g₂ v) := by
    intro n g₁ g₂ v
    ext q
    simp only [πn_lin, LinearMap.coe_mk, AddHom.coe_mk, πn_fun, WithLp.ofLp_toLp, phase]
    rw [hcoc_mul, hφ_mul]
    have hsm : (g₁ * g₂)⁻¹ • q = g₂⁻¹ • (g₁⁻¹ • q) := by rw [mul_inv_rev, mul_smul]
    rw [hsm, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  let πn (n : ℕ) (g : G) : E ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (πn_lin n g) (πn_lin n g⁻¹)
        (by ext v; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hπn_mul, mul_inv_cancel, hπn_one])
        (by ext v; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hπn_mul, inv_mul_cancel, hπn_one])
      norm_map' := fun v => hπn_norm n g v }
  let ℋ := lp (fun _ : ℕ => E) 2
  let π_fun (g : G) (w : ℋ) : ℋ :=
    ⟨fun n => πn n g (w n), by
      show Memℓp (fun n => πn n g (w n)) 2
      have hw : Memℓp (w : ℕ → E) 2 := lp.memℓp w
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hw ⊢
      simpa [LinearIsometryEquiv.norm_map] using hw⟩
  have hπ_norm : ∀ g w, ‖π_fun g w‖ = ‖w‖ := by
    intro g w
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact tsum_congr fun n => by simp [π_fun, LinearIsometryEquiv.norm_map]
  let π_lin (g : G) : ℋ →ₗ[ℂ] ℋ :=
    { toFun := π_fun g
      map_add' := fun u v => by
        apply lp.ext; funext n
        exact (πn n g).map_add (u n) (v n)
      map_smul' := fun c v => by
        apply lp.ext; funext n
        exact (πn n g).map_smul c (v n) }
  have hπ_one : ∀ w, π_lin 1 w = w := by
    intro w
    apply lp.ext; funext n
    exact hπn_one n (w n)
  have hπ_mul : ∀ g₁ g₂ w, π_lin (g₁ * g₂) w = π_lin g₁ (π_lin g₂ w) := by
    intro g₁ g₂ w
    apply lp.ext; funext n
    exact hπn_mul n g₁ g₂ (w n)
  let π_iso (g : G) : ℋ ≃ₗᵢ[ℂ] ℋ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (π_lin g) (π_lin g⁻¹)
        (by ext w; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hπ_mul, mul_inv_cancel, hπ_one])
        (by ext w; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hπ_mul, inv_mul_cancel, hπ_one])
      norm_map' := fun w => hπ_norm g w }
  have hπ_cont : ∀ w : ℋ, Continuous (fun g : G => π_iso g w) := by
    intro w
    rw [continuous_iff_continuousAt]
    intro g₀
    choose U hUopen hg₀U hU using fun q : G ⧸ H => hφcoc_loc g₀ q
    let W : Set G := ⋂ q : G ⧸ H, U q
    have hWopen : IsOpen W := isOpen_iInter_of_finite hUopen
    have hg₀W : g₀ ∈ W := mem_iInter.mpr hg₀U
    have hconst : ∀ g ∈ W, π_iso g w = π_iso g₀ w := by
      intro g hg
      ext n q
      have hq := hU q g (mem_iInter.mp hg q)
      show phase n g q * (w n) (g⁻¹ • q) = phase n g₀ q * (w n) (g₀⁻¹ • q)
      simp only [phase, hq.1, hq.2]
    exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨W, hWopen.mem_nhds hg₀W, fun g hg => (hconst g hg).symm⟩)
  let π : UnitaryRep G ℋ :=
    { toFun := π_iso
      map_one' := hπ_one
      map_mul' := hπ_mul
      continuous_apply := hπ_cont }
  have halmost : ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : ℋ, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π.toFun g v - v‖ < ε := by
    intro K hK ε hε
    have hbdd_q : ∀ q : G ⧸ H, ∃ M : ℕ, ∀ g ∈ K, |φ (cocycle g q)| ≤ (M : ℤ) := by
      intro q
      choose U hUopen hgU hU using fun g : G => hφcoc_loc g q
      have hcov : K ⊆ ⋃ g ∈ K, U g := fun g hg => mem_biUnion hg (hgU g)
      obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun g _ => hUopen g) hcov
      refine ⟨htfin.toFinset.sup (fun g => (φ (cocycle g q)).natAbs), fun g hg => ?_⟩
      obtain ⟨g₀, hg₀t, hgg₀⟩ := mem_iUnion₂.mp (htcov hg)
      rw [(hU g₀ g hgg₀).2]
      have hle : (φ (cocycle g₀ q)).natAbs ≤ htfin.toFinset.sup (fun g => (φ (cocycle g q)).natAbs) :=
        Finset.le_sup (f := fun g => (φ (cocycle g q)).natAbs) (htfin.mem_toFinset.mpr hg₀t)
      have h1 : |φ (cocycle g₀ q)| = ((φ (cocycle g₀ q)).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      rw [h1]
      exact_mod_cast hle
    choose Mq hMq using hbdd_q
    let M : ℕ := ∑ q : G ⧸ H, Mq q
    have hM : ∀ g ∈ K, ∀ q : G ⧸ H, |(φ (cocycle g q) : ℝ)| ≤ (M : ℝ) := by
      intro g hg q
      have h1 : |φ (cocycle g q)| ≤ (Mq q : ℤ) := hMq q g hg
      have h2 : Mq q ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      have h3 : |φ (cocycle g q)| ≤ (M : ℤ) := h1.trans (by exact_mod_cast h2)
      exact_mod_cast h3
    obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / ε)
    have hd_pos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos_iff.mpr ⟨q1⟩
    let d : ℝ := (Fintype.card (G ⧸ H) : ℝ)
    have hdR : 0 < d := by positivity
    let c : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
    let v₀ : E := WithLp.toLp 2 (fun _ : G ⧸ H => c)
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [v₀, c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [inv_pow, Real.sq_sqrt hdR.le, mul_inv_cancel₀ hdR.ne', Real.sqrt_one]
    let w : ℋ := lp.single 2 n v₀
    refine ⟨w, ?_, ?_⟩
    · dsimp only [w]
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), hv₀_norm]
    · intro g hg
      have hdiff : π.toFun g w - w = lp.single 2 n (πn n g v₀ - v₀) := by
        apply lp.ext; funext m
        change (πn m g) ((lp.single 2 n v₀ : ℋ) m) - (lp.single 2 n v₀ : ℋ) m =
          (lp.single 2 n (πn n g v₀ - v₀) : ℋ) m
        simp only [lp.single_apply]
        by_cases hmn : m = n
        · subst hmn
          simp only [Pi.single_eq_same]
        · simp only [Pi.single_eq_of_ne hmn, sub_zero]
          exact map_zero _
      rw [hdiff, lp.norm_single (by norm_num : (0 : ENNReal) < 2), EuclideanSpace.norm_eq]
      have hterm : ∀ q : G ⧸ H, ‖(πn n g v₀ - v₀) q‖ ≤ ((M : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Real.sqrt d)⁻¹ := by
        intro q
        have hval : (πn n g v₀ - v₀) q = (phase n g q - 1) * c := by
          change phase n g q * c - c = (phase n g q - 1) * c
          ring
        rw [hval, norm_mul]
        have hc : ‖c‖ = (Real.sqrt d)⁻¹ := by
          simp [c, Complex.norm_real, Real.norm_eq_abs]
        rw [hc]
        gcongr
        dsimp [phase]
        rw [mul_comm]
        refine (OMA.mo435595_norm_exp_I_sub_one_le _).trans ?_
        rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
        gcongr
        exact hM g hg q
      have hsum_le : ∑ q : G ⧸ H, ‖(πn n g v₀ - v₀) q‖ ^ 2 ≤ ((M : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        calc ∑ q : G ⧸ H, ‖(πn n g v₀ - v₀) q‖ ^ 2
            ≤ ∑ _q : G ⧸ H, (((M : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Real.sqrt d)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun q _ => ?_
              have := hterm q
              nlinarith [norm_nonneg ((πn n g v₀ - v₀) q)]
          _ = d * ((((M : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Real.sqrt d)⁻¹) ^ 2) := by
              simp [d]
          _ = ((M : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt hdR.le]
              field_simp [hdR.ne']
      calc √(∑ q : G ⧸ H, ‖(πn n g v₀ - v₀) q‖ ^ 2)
          ≤ √(((M : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = (M : ℝ) / ((n + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
        _ < ε := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
            have hn' : (M : ℝ) / ε < (n : ℝ) := hn
            have hn1 : (M : ℝ) / ε < ((n + 1 : ℕ) : ℝ) := by
              push_cast; linarith
            exact (div_lt_iff₀ hε).mp hn1 |>.trans_eq (mul_comm _ _)
  obtain ⟨v, hv_ne, hv_inv⟩ := hT ℋ π halmost
  apply hv_ne
  ext n q
  have hv_n : ∀ g : G, πn n g (v n) = v n := by
    intro g
    exact congrFun (congrArg (fun x : ℋ => (x : ℕ → E)) (hv_inv g)) n
  obtain ⟨h₀, hh₀⟩ := hφ_surj 1
  have hv1 : (v n) q1 = 0 := by
    have h1 : phase n h₀.1 q1 * (v n) (h₀.1⁻¹ • q1) = (v n) q1 :=
      congrFun (congrArg WithLp.ofLp (hv_n h₀.1)) q1
    have hsm : h₀.1⁻¹ • q1 = q1 := by
      change ((h₀.1⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      apply QuotientGroup.eq.mpr
      simp [h₀.2]
    have hcoc_h : cocycle h₀.1 q1 = h₀⁻¹ := by
      ext
      simp [cocycle, hsm, hs_one]
    rw [hsm] at h1
    have hph_ne : phase n h₀.1 q1 ≠ 1 := by
      dsimp [phase]
      rw [hcoc_h, hφ_inv, hh₀]
      rw [show (((-((((-1 : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
          ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      intro hexp
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hre : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have hle1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
        exact_mod_cast Nat.succ_pos n
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_ge1 : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        omega
      have hk_ge1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      nlinarith
    have hsub : (phase n h₀.1 q1 - 1) * (v n) q1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hph_ne)
  have h2 : phase n (s q) q * (v n) ((s q)⁻¹ • q) = (v n) q :=
    congrFun (congrArg WithLp.ofLp (hv_n (s q))) q
  have hsm2 : (s q)⁻¹ • q = q1 := by
    calc (s q)⁻¹ • q = (s q)⁻¹ • ((s q : G) : G ⧸ H) := by rw [hs_mk]
      _ = (((s q)⁻¹ * s q : G) : G ⧸ H) := rfl
      _ = q1 := by rw [inv_mul_cancel]
  rw [hsm2, hv1, mul_zero] at h2
  exact h2.symm
