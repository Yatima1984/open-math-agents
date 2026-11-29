import OMAStatements.S_mo_332262

/-!
Proof of Vidossich's theorem (mo-332262): if `X` is submetrizable, then `C(X, ℝ)` with the
compact-open topology satisfies the countable chain condition (ccc).

Step 1: Any continuous injection `f : X → M` into a metric space `M` induces a continuous pullback
`C(M, ℝ) → C(X, ℝ)` with dense image (using Tietze's extension theorem on compact subsets of `M`),
reducing ccc for `C(X, ℝ)` to ccc for `C(M, ℝ)`.

Step 2: For a metric space `M`, any uncountable family of nonempty open sets in `C(M, ℝ)` admits
two distinct members whose uniform-on-compacta neighborhoods can be simultaneously realized by a
single continuous function `h : C(M, ℝ)`, using paracompactness of `M`, an elementary finite-set
Delta-system pigeonhole lemma, and Tietze's extension theorem.
-/

open OMA.S_mo_332262 Set Filter Topology

private lemma OMA.mo332262_exists_pair {I M : Type*} [DecidableEq M]
    (k : ℕ) (S : Set I) (hS : ¬ S.Countable)
    (F : I → Finset M) (hcard : ∀ i ∈ S, (F i).card = k) (q : I → M → ℚ) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ w ∈ F i ∩ F j, q i w = q j w := by
  induction k generalizing S F with
  | zero =>
    have hinf : S.Infinite := fun h => hS h.countable
    obtain ⟨i, hi, j, hj, hij⟩ := hinf.nontrivial
    refine ⟨i, hi, j, hj, hij, fun w hw => ?_⟩
    have hfi : F i = ∅ := Finset.card_eq_zero.mp (hcard i hi)
    simp [hfi] at hw
  | succ k ih =>
    by_cases hex : ∃ x : M, ¬ ({i ∈ S | x ∈ F i}).Countable
    · obtain ⟨x, hx⟩ := hex
      have hr : ∃ r : ℚ, ¬ ({i ∈ S | x ∈ F i ∧ q i x = r}).Countable := by
        by_contra hall
        push Not at hall
        apply hx
        have hsub : {i ∈ S | x ∈ F i} ⊆ ⋃ r : ℚ, {i ∈ S | x ∈ F i ∧ q i x = r} := by
          intro i ⟨hiS, hxi⟩
          exact mem_iUnion.mpr ⟨q i x, hiS, hxi, rfl⟩
        exact (countable_iUnion hall).mono hsub
      obtain ⟨r, hr⟩ := hr
      obtain ⟨i, hi, j, hj, hij, hagree⟩ := ih {i ∈ S | x ∈ F i ∧ q i x = r} hr
        (fun i => (F i).erase x)
        (fun i ⟨hiS, hxi, _⟩ => by
          rw [Finset.card_erase_of_mem hxi, hcard i hiS]
          omega)
      refine ⟨i, hi.1, j, hj.1, hij, fun w hw => ?_⟩
      by_cases hwx : w = x
      · subst hwx
        exact hi.2.2.trans hj.2.2.symm
      · apply hagree w
        rw [Finset.mem_inter] at hw ⊢
        exact ⟨Finset.mem_erase.mpr ⟨hwx, hw.1⟩, Finset.mem_erase.mpr ⟨hwx, hw.2⟩⟩
    · push Not at hex
      have hne : S.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        exact hS (hempty ▸ countable_empty)
      obtain ⟨i, hi⟩ := hne
      let Bad : Set I := ⋃ x ∈ F i, {j ∈ S | x ∈ F j}
      have hBad : Bad.Countable := (F i).countable_toSet.biUnion fun x _ => hex x
      have hexj : ∃ j ∈ S, j ∉ Bad := by
        by_contra hall
        push Not at hall
        exact hS (hBad.mono hall)
      obtain ⟨j, hj, hjBad⟩ := hexj
      have hneF : (F i).Nonempty := Finset.card_pos.mp (by rw [hcard i hi]; omega)
      obtain ⟨x₀, hx₀⟩ := hneF
      have hij : i ≠ j := by
        rintro rfl
        exact hjBad (mem_biUnion hx₀ ⟨hi, hx₀⟩)
      refine ⟨i, hi, j, hj, hij, fun w hw => ?_⟩
      rw [Finset.mem_inter] at hw
      exact False.elim (hjBad (mem_biUnion hw.1 ⟨hj, hw.2⟩))

private lemma OMA.mo332262_ccc_of_dense_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y) (hg : Continuous g) (hdense : DenseRange g) (hX : HasCCC X) : HasCCC Y := by
  intro 𝒰 h𝒰 hdisj
  have hinj : InjOn (fun U : Set Y => g ⁻¹' U) 𝒰 := by
    intro U hU V hV heq
    by_contra hne
    have hdisjUV : Disjoint U V := hdisj hU hV hne
    obtain ⟨hUopen, hUne⟩ := h𝒰 U hU
    obtain ⟨x, hx⟩ := hdense.exists_mem_open hUopen hUne
    have hxU : x ∈ g ⁻¹' U := hx
    have hxV : x ∈ g ⁻¹' V := by
      change x ∈ (fun W : Set Y => g ⁻¹' W) V
      rw [← heq]
      exact hxU
    exact Set.disjoint_left.mp hdisjUV hxU hxV
  have hpre : ((fun U : Set Y => g ⁻¹' U) '' 𝒰).Countable := by
    apply hX
    · rintro _ ⟨U, hU, rfl⟩
      obtain ⟨hUopen, hUne⟩ := h𝒰 U hU
      refine ⟨hUopen.preimage hg, ?_⟩
      obtain ⟨x, hx⟩ := hdense.exists_mem_open hUopen hUne
      exact ⟨x, hx⟩
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne
      have hUV : U ≠ V := fun h => hne (by rw [h])
      exact (hdisj hU hV hUV).preimage g
  have : Countable ((fun U : Set Y => g ⁻¹' U) '' 𝒰) := hpre
  let φ : 𝒰 → (fun U : Set Y => g ⁻¹' U) '' 𝒰 := fun U => ⟨g ⁻¹' U.1, mem_image_of_mem _ U.2⟩
  have hφ : Function.Injective φ := fun U V h => Subtype.ext (hinj U.2 V.2 (congrArg Subtype.val h))
  exact hφ.countable

private lemma OMA.mo332262_open_subbasic {X : Type} [TopologicalSpace X]
    {U : Set C(X, ℝ)} (hU : IsOpen U) {h₀ : C(X, ℝ)} (hh₀ : h₀ ∈ U) :
    ∃ (S : Finset (Set X × Set ℝ)),
      (∀ p ∈ S, IsCompact p.1 ∧ IsOpen p.2 ∧ MapsTo h₀ p.1 p.2) ∧
      ∀ h : C(X, ℝ), (∀ p ∈ S, MapsTo h p.1 p.2) → h ∈ U := by
  classical
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs =>
    obtain ⟨K, hK, V, hV, rfl⟩ := hs
    refine ⟨{(K, V)}, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨hK, hV, hh₀⟩
    · intro h hh
      exact hh (K, V) (Finset.mem_singleton_self _)
  | univ =>
    exact ⟨∅, by simp, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨S₁, hS₁, hsub₁⟩ := ihs hh₀.1
    obtain ⟨S₂, hS₂, hsub₂⟩ := iht hh₀.2
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact hS₁ p hp1
      · exact hS₂ p hp2
    · intro h hh
      exact ⟨hsub₁ h fun p hp => hh p (Finset.mem_union_left _ hp),
        hsub₂ h fun p hp => hh p (Finset.mem_union_right _ hp)⟩
  | sUnion 𝒮 _ ih =>
    obtain ⟨s, hs𝒮, hh₀s⟩ := mem_sUnion.mp hh₀
    obtain ⟨S, hS, hsub⟩ := ih s hs𝒮 hh₀s
    exact ⟨S, hS, fun h hh => mem_sUnion.mpr ⟨s, hs𝒮, hsub h hh⟩⟩

private lemma OMA.mo332262_dense_pullback {X M : Type} [TopologicalSpace X] [MetricSpace M]
    (f : X → M) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    DenseRange (fun g : C(M, ℝ) => g.comp ⟨f, hf_cont⟩) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨h₀, hh₀⟩
  obtain ⟨S, hS, hSsub⟩ := OMA.mo332262_open_subbasic hU hh₀
  let K : Set X := ⋃ p ∈ S, p.1
  have hK : IsCompact K := S.finite_toSet.isCompact_biUnion fun p hp => (hS p hp).1
  have hfK : IsCompact (f '' K) := hK.image hf_cont
  have hfK_closed : IsClosed (f '' K) := hfK.isClosed
  have hK_compactSpace : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ f '' K :=
    { toFun := fun x => ⟨f x.1, mem_image_of_mem f x.2⟩
      invFun := fun y =>
        ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x => by
        ext
        exact hf_inj (Classical.choose_spec (mem_image_of_mem f x.2)).2
      right_inv := fun y => by
        ext
        exact (Classical.choose_spec y.2).2 }
  have he_cont : Continuous e :=
    (hf_cont.comp continuous_subtype_val).subtype_mk _
  let homeo : K ≃ₜ f '' K := he_cont.homeoOfEquivCompactToT2 (f := e)
  let g₀ : C(f '' K, ℝ) :=
    ⟨fun y => h₀ (homeo.symm y).1, h₀.continuous.comp (continuous_subtype_val.comp homeo.symm.continuous)⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hfK_closed g₀
  refine ⟨g.comp ⟨f, hf_cont⟩, hSsub _ ?_, ⟨g, rfl⟩⟩
  intro p hp x hx
  have hxK : x ∈ K := mem_biUnion hp hx
  have hval : g (f x) = h₀ x := by
    have h1 : g.restrict (f '' K) ⟨f x, mem_image_of_mem f hxK⟩ = g₀ ⟨f x, mem_image_of_mem f hxK⟩ :=
      congrFun (congrArg DFunLike.coe hg) ⟨f x, mem_image_of_mem f hxK⟩
    simp only [ContinuousMap.restrict_apply, g₀, ContinuousMap.coe_mk] at h1
    have h2 : homeo.symm ⟨f x, mem_image_of_mem f hxK⟩ = ⟨x, hxK⟩ := by
      have : homeo ⟨x, hxK⟩ = ⟨f x, mem_image_of_mem f hxK⟩ := rfl
      rw [← this, Homeomorph.symm_apply_apply]
    rw [h2] at h1
    exact h1
  show g (f x) ∈ p.2
  rw [hval]
  exact (hS p hp).2.2 hx

private lemma OMA.mo332262_metric_unif_nbhd {M : Type} [MetricSpace M]
    {U : Set C(M, ℝ)} (hU : IsOpen U) {h₀ : C(M, ℝ)} (hh₀ : h₀ ∈ U) :
    ∃ (K : Set M) (N : ℕ), IsCompact K ∧ 0 < N ∧
      ∀ h : C(M, ℝ), (∀ x ∈ K, |h x - h₀ x| < 1 / (N : ℝ)) → h ∈ U := by
  obtain ⟨S, hS, hSsub⟩ := OMA.mo332262_open_subbasic hU hh₀
  let K : Set M := ⋃ p ∈ S, p.1
  have hK : IsCompact K := S.finite_toSet.isCompact_biUnion fun p hp => (hS p hp).1
  have hex : ∀ p ∈ S, ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ (h₀ '' p.1) ⊆ p.2 := by
    intro p hp
    obtain ⟨hpK, hpV, hmap⟩ := hS p hp
    exact (hpK.image h₀.continuous).exists_thickening_subset_open hpV (image_subset_iff.mpr hmap)
  choose δ hδ using hex
  let eps : ℝ := if hSne : S.Nonempty then S.attach.inf' (Finset.attach_nonempty_iff.mpr hSne)
    (fun p => δ p.1 p.2) else 1
  have heps_pos : 0 < eps := by
    dsimp [eps]
    split_ifs with hSne
    · rw [Finset.lt_inf'_iff]
      intro p _
      exact (hδ p.1 p.2).1
    · norm_num
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt heps_pos
  refine ⟨K, N + 1, hK, Nat.succ_pos N, fun h hh => hSsub h ?_⟩
  intro p hp x hx
  have hxK : x ∈ K := mem_biUnion hp hx
  have hdist : |h x - h₀ x| < 1 / ((N + 1 : ℕ) : ℝ) := hh x hxK
  have hSne : S.Nonempty := ⟨p, hp⟩
  have heps_le : eps ≤ δ p hp := by
    dsimp [eps]
    rw [dif_pos hSne]
    exact Finset.inf'_le (f := fun q : {q // q ∈ S} => δ q.1 q.2) (Finset.mem_attach _ ⟨p, hp⟩)
  have hlt : dist (h x) (h₀ x) < δ p hp := by
    rw [Real.dist_eq]
    have hN' : 1 / ((N + 1 : ℕ) : ℝ) < eps := by simpa [Nat.cast_add, Nat.cast_one] using hN
    linarith
  exact (hδ p hp).2 (Metric.mem_thickening_iff.mpr ⟨h₀ x, mem_image_of_mem h₀ hx, hlt⟩)

private lemma OMA.mo332262_ccc_metric (M : Type) [MetricSpace M] : HasCCC C(M, ℝ) := by
  intro 𝒰 h𝒰 hdisj
  by_contra hunc
  have hnbhd : ∀ U : 𝒰, ∃ (hU : C(M, ℝ)) (K : Set M) (N D : ℕ),
      hU ∈ U.1 ∧ IsCompact K ∧ 0 < N ∧ 0 < D ∧
      (∀ h : C(M, ℝ), (∀ x ∈ K, |h x - hU x| < 1 / (N : ℝ)) → h ∈ U.1) ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y < 2 / (D : ℝ) → |hU x - hU y| < 1 / (4 * (N : ℝ))) := by
    intro U
    obtain ⟨hUopen, hUne⟩ := h𝒰 U.1 U.2
    obtain ⟨h₀, hh₀⟩ := hUne
    obtain ⟨K, N, hK, hNpos, hNsub⟩ := OMA.mo332262_metric_unif_nbhd hUopen hh₀
    have hunif : UniformContinuousOn h₀ K :=
      hK.uniformContinuousOn_of_continuous h₀.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    have h4N : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := hunif (1 / (4 * (N : ℝ))) h4N
    have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδpos
    obtain ⟨D₀, hD₀⟩ := exists_nat_one_div_lt hδ2
    refine ⟨h₀, K, N, D₀ + 1, hh₀, hK, hNpos, Nat.succ_pos D₀, hNsub, fun x hx y hy hxy => ?_⟩
    have hlt : dist x y < δ := by
      have hD' : 1 / ((D₀ + 1 : ℕ) : ℝ) < δ / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hD₀
      have h2 : 2 / ((D₀ + 1 : ℕ) : ℝ) = 2 * (1 / ((D₀ + 1 : ℕ) : ℝ)) := by ring
      linarith
    simpa [Real.dist_eq] using hδ x hx y hy hlt
  choose hU K N D hhU hK hNpos hDpos hNsub hunif using hnbhd
  have hcover : ∀ D : ℕ, 0 < D → ∃ W : M → Set M,
      (∀ x, IsOpen (W x)) ∧ (⋃ x, W x) = univ ∧ LocallyFinite W ∧
      ∀ x, W x ⊆ Metric.ball x (1 / (2 * (D : ℝ))) := by
    intro D hD
    have hrad : (0 : ℝ) < 1 / (2 * (D : ℝ)) := by positivity
    have hopen : ∀ x : M, IsOpen (Metric.ball x (1 / (2 * (D : ℝ)))) := fun x => Metric.isOpen_ball
    have hcov : (⋃ x : M, Metric.ball x (1 / (2 * (D : ℝ)))) = univ := by
      ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨y, Metric.mem_ball_self hrad⟩
    exact precise_refinement (fun x : M => Metric.ball x (1 / (2 * (D : ℝ)))) hopen hcov
  let W_of (d : ℕ) : M → Set M :=
    if hd : 0 < d then Classical.choose (hcover d hd) else fun _ => univ
  have hW_open : ∀ d (hd : 0 < d) x, IsOpen (W_of d x) := fun d hd => by
    simp only [W_of, dif_pos hd]
    exact (Classical.choose_spec (hcover d hd)).1
  have hW_cov : ∀ d (hd : 0 < d), (⋃ x, W_of d x) = univ := fun d hd => by
    simp only [W_of, dif_pos hd]
    exact (Classical.choose_spec (hcover d hd)).2.1
  have hW_lf : ∀ d (hd : 0 < d), LocallyFinite (W_of d) := fun d hd => by
    simp only [W_of, dif_pos hd]
    exact (Classical.choose_spec (hcover d hd)).2.2.1
  have hW_sub : ∀ d (hd : 0 < d) x, W_of d x ⊆ Metric.ball x (1 / (2 * (d : ℝ))) := fun d hd => by
    simp only [W_of, dif_pos hd]
    exact (Classical.choose_spec (hcover d hd)).2.2.2
  have hF_fin : ∀ U : 𝒰, {w : M | (W_of (D U) w ∩ K U).Nonempty}.Finite := by
    intro U
    exact (hW_lf (D U) (hDpos U)).finite_nonempty_inter_compact (hK U)
  classical
  let F : 𝒰 → Finset M := fun U => (hF_fin U).toFinset
  have hpt : ∀ (U : 𝒰) (w : M), w ∈ F U → ∃ x ∈ W_of (D U) w ∩ K U, True := by
    intro U w hw
    have hw' : (W_of (D U) w ∩ K U).Nonempty := (hF_fin U).mem_toFinset.mp hw
    obtain ⟨x, hx⟩ := hw'
    exact ⟨x, hx, trivial⟩
  let pt (U : 𝒰) (w : M) : M :=
    if hw : w ∈ F U then Classical.choose (hpt U w hw) else w
  have hpt_mem : ∀ (U : 𝒰) (w : M), w ∈ F U → pt U w ∈ W_of (D U) w ∩ K U := by
    intro U w hw
    simp only [pt, dif_pos hw]
    exact (Classical.choose_spec (hpt U w hw)).1
  have hq_ex : ∀ (U : 𝒰) (w : M), ∃ r : ℚ, |hU U (pt U w) - (r : ℝ)| < 1 / (4 * (N U : ℝ)) := by
    intro U w
    have h4N : (0 : ℝ) < 1 / (4 * (N U : ℝ)) := by have := hNpos U; positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show hU U (pt U w) - 1 / (4 * (N U : ℝ)) <
      hU U (pt U w) + 1 / (4 * (N U : ℝ)) by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_ex
  have htriple : ∃ t : ℕ × ℕ × ℕ,
      ¬ ({U : 𝒰 | N U = t.1 ∧ D U = t.2.1 ∧ (F U).card = t.2.2}).Countable := by
    by_contra hall
    push Not at hall
    apply hunc
    have hsub : (univ : Set 𝒰) ⊆ ⋃ t : ℕ × ℕ × ℕ,
        {U : 𝒰 | N U = t.1 ∧ D U = t.2.1 ∧ (F U).card = t.2.2} := by
      intro U _
      exact mem_iUnion.mpr ⟨(N U, D U, (F U).card), rfl, rfl, rfl⟩
    have huniv : (univ : Set 𝒰).Countable := (countable_iUnion hall).mono hsub
    exact (Set.countable_coe_iff.mp (countable_univ_iff.mp huniv))
  obtain ⟨⟨N₀, D₀, k₀⟩, hSunc⟩ := htriple
  let S : Set 𝒰 := {U : 𝒰 | N U = N₀ ∧ D U = D₀ ∧ (F U).card = k₀}
  obtain ⟨U₁, hU₁, U₂, hU₂, hne, hagree⟩ :=
    OMA.mo332262_exists_pair k₀ S hSunc F (fun U hU => hU.2.2) q
  have hN₁ : N U₁ = N₀ := hU₁.1
  have hN₂ : N U₂ = N₀ := hU₂.1
  have hD₁ : D U₁ = D₀ := hU₁.2.1
  have hD₂ : D U₂ = D₀ := hU₂.2.1
  have hN₀pos : 0 < N₀ := hN₁ ▸ hNpos U₁
  have hD₀pos : 0 < D₀ := hD₁ ▸ hDpos U₁
  have hdiff_inter : ∀ x ∈ K U₁ ∩ K U₂, |hU U₁ x - hU U₂ x| < 1 / (N₀ : ℝ) := by
    intro x ⟨hx₁, hx₂⟩
    have hmem : x ∈ ⋃ w, W_of D₀ w := by rw [hW_cov D₀ hD₀pos]; trivial
    obtain ⟨w, hw⟩ := mem_iUnion.mp hmem
    have hw₁ : w ∈ F U₁ := (hF_fin U₁).mem_toFinset.mpr ⟨x, hD₁ ▸ hw, hx₁⟩
    have hw₂ : w ∈ F U₂ := (hF_fin U₂).mem_toFinset.mpr ⟨x, hD₂ ▸ hw, hx₂⟩
    have hqeq : q U₁ w = q U₂ w := hagree w (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
    have hpt₁ := hpt_mem U₁ w hw₁
    have hpt₂ := hpt_mem U₂ w hw₂
    have hdist₁ : dist x (pt U₁ w) < 2 / (D₀ : ℝ) := by
      have h1 : dist x w < 1 / (2 * (D₀ : ℝ)) := Metric.mem_ball.mp (hW_sub D₀ hD₀pos w hw)
      have h2 : dist (pt U₁ w) w < 1 / (2 * (D₀ : ℝ)) :=
        Metric.mem_ball.mp (hW_sub D₀ hD₀pos w (hD₁ ▸ hpt₁.1))
      have hDposR : (0 : ℝ) < (D₀ : ℝ) := by positivity
      calc dist x (pt U₁ w) ≤ dist x w + dist w (pt U₁ w) := dist_triangle _ _ _
        _ = dist x w + dist (pt U₁ w) w := by rw [dist_comm w]
        _ < 1 / (2 * (D₀ : ℝ)) + 1 / (2 * (D₀ : ℝ)) := add_lt_add h1 h2
        _ < 2 / (D₀ : ℝ) := by field_simp; linarith
    have hdist₂ : dist x (pt U₂ w) < 2 / (D₀ : ℝ) := by
      have h1 : dist x w < 1 / (2 * (D₀ : ℝ)) := Metric.mem_ball.mp (hW_sub D₀ hD₀pos w hw)
      have h2 : dist (pt U₂ w) w < 1 / (2 * (D₀ : ℝ)) :=
        Metric.mem_ball.mp (hW_sub D₀ hD₀pos w (hD₂ ▸ hpt₂.1))
      have hDposR : (0 : ℝ) < (D₀ : ℝ) := by positivity
      calc dist x (pt U₂ w) ≤ dist x w + dist w (pt U₂ w) := dist_triangle _ _ _
        _ = dist x w + dist (pt U₂ w) w := by rw [dist_comm w]
        _ < 1 / (2 * (D₀ : ℝ)) + 1 / (2 * (D₀ : ℝ)) := add_lt_add h1 h2
        _ < 2 / (D₀ : ℝ) := by field_simp; linarith
    have ha : |hU U₁ x - hU U₁ (pt U₁ w)| < 1 / (4 * (N₀ : ℝ)) := by
      have := hunif U₁ x hx₁ (pt U₁ w) hpt₁.2 (hD₁ ▸ hdist₁)
      rwa [hN₁] at this
    have hb : |hU U₁ (pt U₁ w) - (q U₁ w : ℝ)| < 1 / (4 * (N₀ : ℝ)) := by
      have := hq U₁ w; rwa [hN₁] at this
    have hc : |hU U₂ (pt U₂ w) - (q U₂ w : ℝ)| < 1 / (4 * (N₀ : ℝ)) := by
      have := hq U₂ w; rwa [hN₂] at this
    have hd : |hU U₂ x - hU U₂ (pt U₂ w)| < 1 / (4 * (N₀ : ℝ)) := by
      have := hunif U₂ x hx₂ (pt U₂ w) hpt₂.2 (hD₂ ▸ hdist₂)
      rwa [hN₂] at this
    rw [hqeq] at hb
    have htri : |hU U₁ x - hU U₂ x| ≤
        |hU U₁ x - hU U₁ (pt U₁ w)| + |hU U₁ (pt U₁ w) - (q U₂ w : ℝ)| +
        |hU U₂ (pt U₂ w) - (q U₂ w : ℝ)| + |hU U₂ x - hU U₂ (pt U₂ w)| := by
      have h1 : hU U₁ x - hU U₂ x =
          (hU U₁ x - hU U₁ (pt U₁ w)) + (hU U₁ (pt U₁ w) - (q U₂ w : ℝ)) -
          (hU U₂ (pt U₂ w) - (q U₂ w : ℝ)) - (hU U₂ x - hU U₂ (pt U₂ w)) := by ring
      rw [h1]
      linarith [abs_sub ((hU U₁ x - hU U₁ (pt U₁ w)) + (hU U₁ (pt U₁ w) - (q U₂ w : ℝ)) -
          (hU U₂ (pt U₂ w) - (q U₂ w : ℝ))) (hU U₂ x - hU U₂ (pt U₂ w)),
        abs_sub ((hU U₁ x - hU U₁ (pt U₁ w)) + (hU U₁ (pt U₁ w) - (q U₂ w : ℝ)))
          (hU U₂ (pt U₂ w) - (q U₂ w : ℝ)),
        abs_add_le (hU U₁ x - hU U₁ (pt U₁ w)) (hU U₁ (pt U₁ w) - (q U₂ w : ℝ))]
    have h4 : 1 / (4 * (N₀ : ℝ)) + 1 / (4 * (N₀ : ℝ)) + 1 / (4 * (N₀ : ℝ)) + 1 / (4 * (N₀ : ℝ)) =
        1 / (N₀ : ℝ) := by
      have : (N₀ : ℝ) ≠ 0 := by positivity
      field_simp; ring
    linarith
  have hr_ex : ∃ r : ℝ, 0 ≤ r ∧ r < 1 / (N₀ : ℝ) ∧ ∀ x ∈ K U₁ ∩ K U₂, |hU U₁ x - hU U₂ x| ≤ r := by
    by_cases hneI : (K U₁ ∩ K U₂).Nonempty
    · have hKI : IsCompact (K U₁ ∩ K U₂) := (hK U₁).inter (hK U₂)
      have hcont : ContinuousOn (fun x => |hU U₁ x - hU U₂ x|) (K U₁ ∩ K U₂) :=
        ((hU U₁).continuous.sub (hU U₂).continuous).abs.continuousOn
      obtain ⟨x₀, hx₀, hmax⟩ := hKI.exists_isMaxOn hneI hcont
      exact ⟨|hU U₁ x₀ - hU U₂ x₀|, abs_nonneg _, hdiff_inter x₀ hx₀, fun x hx => hmax hx⟩
    · rw [not_nonempty_iff_eq_empty] at hneI
      refine ⟨0, le_rfl, by positivity, fun x hx => ?_⟩
      rw [hneI] at hx
      exact False.elim hx
  obtain ⟨r, hr0, hrlt, hrbound⟩ := hr_ex
  have hKI_closed : IsClosed (K U₁ ∩ K U₂) := ((hK U₁).isClosed).inter ((hK U₂).isClosed)
  let δ₀ : C(↑(K U₁ ∩ K U₂), ℝ) :=
    ⟨fun x => (hU U₂ x.1 - hU U₁ x.1) / 2,
      (((hU U₂).continuous.sub (hU U₁).continuous).div_const 2).comp continuous_subtype_val⟩
  obtain ⟨φ₀, hφ₀⟩ := ContinuousMap.exists_restrict_eq hKI_closed δ₀
  let φ : C(M, ℝ) :=
    ⟨fun x => max (-(r / 2)) (min (r / 2) (φ₀ x)),
      continuous_const.max (continuous_const.min φ₀.continuous)⟩
  have hφ_bound : ∀ x : M, |φ x| ≤ r / 2 := by
    intro x
    show |max (-(r / 2)) (min (r / 2) (φ₀ x))| ≤ r / 2
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hφ_inter : ∀ x ∈ K U₁ ∩ K U₂, φ x = (hU U₂ x - hU U₁ x) / 2 := by
    intro x hx
    have h1 : φ₀ x = (hU U₂ x - hU U₁ x) / 2 := by
      have := congrFun (congrArg DFunLike.coe hφ₀) ⟨x, hx⟩
      simpa [ContinuousMap.restrict_apply, δ₀] using this
    have h2 : |(hU U₂ x - hU U₁ x) / 2| ≤ r / 2 := by
      rw [abs_div, abs_two, abs_sub_comm]
      linarith [hrbound x hx]
    rw [abs_le] at h2
    show max (-(r / 2)) (min (r / 2) (φ₀ x)) = (hU U₂ x - hU U₁ x) / 2
    rw [h1, min_eq_right h2.2, max_eq_right h2.1]
  have hKU_closed : IsClosed (K U₁ ∪ K U₂) := ((hK U₁).isClosed).union ((hK U₂).isClosed)
  let gfun : M → ℝ := fun x => if x ∈ K U₁ then hU U₁ x + φ x else hU U₂ x - φ x
  have hg_cont : ContinuousOn gfun (K U₁ ∪ K U₂) := by
    have hcont1 : ContinuousOn gfun (K U₁) := by
      refine ((hU U₁).continuous.add φ.continuous).continuousOn.congr fun x hx => ?_
      simp [gfun, hx]
    have hcont2 : ContinuousOn gfun (K U₂) := by
      refine ((hU U₂).continuous.sub φ.continuous).continuousOn.congr fun x hx => ?_
      dsimp [gfun]
      split_ifs with hx1
      · rw [hφ_inter x ⟨hx1, hx⟩]; ring
      · rfl
    exact hcont1.union_of_isClosed hcont2 (hK U₁).isClosed (hK U₂).isClosed
  let g₀ : C(↑(K U₁ ∪ K U₂), ℝ) := ⟨fun x => gfun x.1, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
  obtain ⟨h, hh⟩ := ContinuousMap.exists_restrict_eq hKU_closed g₀
  have hh₁ : h ∈ U₁.1 := by
    apply hNsub U₁
    intro x hx
    have hxU : x ∈ K U₁ ∪ K U₂ := Or.inl hx
    have hval : h x = hU U₁ x + φ x := by
      have h1 : h x = g₀ ⟨x, hxU⟩ := by
        simpa [ContinuousMap.restrict_apply] using congrFun (congrArg DFunLike.coe hh) ⟨x, hxU⟩
      change h x = if x ∈ K U₁ then hU U₁ x + φ x else hU U₂ x - φ x at h1
      simpa [hx] using h1
    rw [hval, add_sub_cancel_left, hN₁]
    linarith [hφ_bound x]
  have hh₂ : h ∈ U₂.1 := by
    apply hNsub U₂
    intro x hx
    have hxU : x ∈ K U₁ ∪ K U₂ := Or.inr hx
    have hval : h x = hU U₂ x - φ x := by
      have h1 : h x = g₀ ⟨x, hxU⟩ := by
        simpa [ContinuousMap.restrict_apply] using congrFun (congrArg DFunLike.coe hh) ⟨x, hxU⟩
      change h x = if x ∈ K U₁ then hU U₁ x + φ x else hU U₂ x - φ x at h1
      split_ifs at h1 with hx1
      · rw [h1, hφ_inter x ⟨hx1, hx⟩]; ring
      · exact h1
    rw [hval, sub_sub_cancel_left, abs_neg, hN₂]
    linarith [hφ_bound x]
  have hneSet : U₁.1 ≠ U₂.1 := fun h => hne (Subtype.ext h)
  exact Set.disjoint_left.mp (hdisj U₁.2 U₂.2 hneSet) hh₁ hh₂

theorem OMA.solution : type_of% @OMA.S_mo_332262.main := by
  intro X _ ⟨M, _, f, hf_cont, hf_inj⟩
  exact OMA.mo332262_ccc_of_dense_image
    (fun g : C(M, ℝ) => g.comp ⟨f, hf_cont⟩)
    (ContinuousMap.continuous_precomp ⟨f, hf_cont⟩)
    (OMA.mo332262_dense_pullback f hf_cont hf_inj)
    (OMA.mo332262_ccc_metric M)
