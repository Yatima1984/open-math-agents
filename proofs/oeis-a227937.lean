import OMAStatements.S_oeis_a227937
import Mathlib

namespace OMA.P_oeis_a227937

open OMA.S_oeis_a227937

private abbrev P23 {α : Type*} [DecidableEq α] (s : Finset α) : Type _ :=
  {P : Finpartition s // ∀ b ∈ P.parts, b.card = 2 ∨ b.card = 3}

private lemma card_P23_eq_a {α : Type*} [DecidableEq α] (s : Finset α) :
    Nat.card (P23 s) = a s.card := by
  classical
  let e : {x // x ∈ s} ≃ Fin s.card := Finset.equivFin s
  let emb : Fin s.card ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  have hemb_mem : ∀ y : Fin s.card, emb y ∈ s := fun y => (e.symm y).2
  have hmap_sub : ∀ b : Finset α, b ⊆ s →
      ((b.subtype (· ∈ s)).map e.toEmbedding).map emb = b := by
    intro b hb
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply, emb,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e ⟨x, hb hx⟩, ⟨⟨x, hb hx⟩, hx, rfl⟩, by simp⟩
  have hsub_map : ∀ c : Finset (Fin s.card),
      ((c.map emb).subtype (· ∈ s)).map e.toEmbedding = c := by
    intro c
    ext y
    simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply, emb,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨z, ⟨w, hw, hzw⟩, rfl⟩
      have : z = e.symm w := Subtype.ext hzw.symm
      simpa [this] using hw
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩
  let toF : P23 s → P23 (Finset.univ : Finset (Fin s.card)) := fun ⟨P, hP⟩ =>
    ⟨{ parts := P.parts.image fun b => (b.subtype (· ∈ s)).map e.toEmbedding
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]
         intro c1 hc1 c2 hc2 hne
         dsimp only [Function.onFun, id_eq]
         rcases Finset.mem_image.mp hc1 with ⟨b1, hb1, rfl⟩
         rcases Finset.mem_image.mp hc2 with ⟨b2, hb2, rfl⟩
         have hbne : b1 ≠ b2 := fun h => hne (by rw [h])
         have hdisj : Disjoint b1 b2 := P.supIndep.pairwiseDisjoint hb1 hb2 hbne
         rw [Finset.disjoint_left] at hdisj ⊢
         intro y hy1 hy2
         simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply] at hy1 hy2
         rcases hy1 with ⟨z1, hz1, rfl⟩
         rcases hy2 with ⟨z2, hz2, hz12⟩
         have : z1 = z2 := e.injective hz12.symm
         exact hdisj hz1 (this ▸ hz2)
       sup_parts := by
         ext y
         simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_image,
           Finset.mem_univ, iff_true]
         have hmem : (e.symm y).1 ∈ s := (e.symm y).2
         obtain ⟨b, hb, hxb⟩ := P.exists_mem hmem
         refine ⟨(b.subtype (· ∈ s)).map e.toEmbedding, ⟨b, hb, rfl⟩, ?_⟩
         rw [Finset.mem_map]
         exact ⟨e.symm y, Finset.mem_subtype.mpr hxb, by simp⟩
       bot_notMem := by
         intro hbot
         rcases Finset.mem_image.mp hbot with ⟨b, hb, hbeq⟩
         have hne : b.Nonempty := P.nonempty_of_mem_parts hb
         rcases hne with ⟨x, hx⟩
         have hx' : e ⟨x, P.le hb hx⟩ ∈ (b.subtype (· ∈ s)).map e.toEmbedding := by
           simp only [Finset.mem_map, Finset.mem_subtype, Equiv.toEmbedding_apply]
           exact ⟨⟨x, P.le hb hx⟩, hx, rfl⟩
         rw [hbeq] at hx'
         exact Finset.notMem_empty _ hx' },
     by
       intro c hc
       rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
       rw [Finset.card_map]
       have hcard : (b.subtype (· ∈ s)).card = b.card := by
         rw [Finset.card_subtype]
         congr 1
         exact Finset.filter_true_of_mem fun x hx => P.le hb hx
       rw [hcard]
       exact hP b hb⟩
  let ofF : P23 (Finset.univ : Finset (Fin s.card)) → P23 s := fun ⟨Q, hQ⟩ =>
    ⟨{ parts := Q.parts.image fun c => c.map emb
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]
         intro b1 hb1 b2 hb2 hne
         dsimp only [Function.onFun, id_eq]
         rcases Finset.mem_image.mp hb1 with ⟨c1, hc1, rfl⟩
         rcases Finset.mem_image.mp hb2 with ⟨c2, hc2, rfl⟩
         have hcne : c1 ≠ c2 := fun h => hne (by rw [h])
         have hdisj : Disjoint c1 c2 := Q.supIndep.pairwiseDisjoint hc1 hc2 hcne
         rw [Finset.disjoint_left] at hdisj ⊢
         intro x hx1 hx2
         rcases Finset.mem_map.mp hx1 with ⟨y1, hy1, rfl⟩
         rcases Finset.mem_map.mp hx2 with ⟨y2, hy2, hy12⟩
         exact hdisj hy1 (emb.injective hy12.symm ▸ hy2)
       sup_parts := by
         ext x
         simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_image]
         constructor
         · rintro ⟨_, ⟨c, _, rfl⟩, hx⟩
           rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
           exact hemb_mem y
         · intro hx
           obtain ⟨c, hc, hyc⟩ := Q.exists_mem (Finset.mem_univ (e ⟨x, hx⟩))
           refine ⟨c.map emb, ⟨c, hc, rfl⟩, ?_⟩
           exact Finset.mem_map.mpr ⟨e ⟨x, hx⟩, hyc, by simp [emb]⟩
       bot_notMem := by
         intro hbot
         rcases Finset.mem_image.mp hbot with ⟨c, hc, hceq⟩
         rcases Q.nonempty_of_mem_parts hc with ⟨y, hy⟩
         have : emb y ∈ c.map emb := Finset.mem_map.mpr ⟨y, hy, rfl⟩
         rw [hceq] at this
         exact Finset.notMem_empty _ this },
     by
       intro b hb
       rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
       rw [Finset.card_map]
       exact hQ c hc⟩
  have heq : P23 s ≃ P23 (Finset.univ : Finset (Fin s.card)) :=
    { toFun := toF
      invFun := ofF
      left_inv := by
        rintro ⟨P, hP⟩
        apply Subtype.ext
        apply Finpartition.ext
        ext b
        simp only [ofF, toF, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩
          rwa [hmap_sub b' (P.le hb')]
        · intro hb
          exact ⟨(b.subtype (· ∈ s)).map e.toEmbedding, ⟨b, hb, rfl⟩, hmap_sub b (P.le hb)⟩
      right_inv := by
        rintro ⟨Q, hQ⟩
        apply Subtype.ext
        apply Finpartition.ext
        ext c
        simp only [ofF, toF, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩
          rwa [hsub_map c']
        · intro hc
          exact ⟨c.map emb, ⟨c, hc, rfl⟩, hsub_map c⟩ }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, a]

private lemma a_zero : a 0 = 1 := by
  rw [a, Fintype.card_eq_one_iff]
  let P0 : Finpartition (Finset.univ : Finset (Fin 0)) :=
    { parts := ∅
      supIndep := by simp
      sup_parts := by ext x; exact Fin.elim0 x
      bot_notMem := by simp }
  refine ⟨⟨P0, by simp [P0]⟩, ?_⟩
  rintro ⟨P, _⟩
  apply Subtype.ext
  apply Finpartition.ext
  ext b
  simp only [P0, Finset.notMem_empty, iff_false]
  intro hb
  rcases P.nonempty_of_mem_parts hb with ⟨x, _⟩
  exact Fin.elim0 x

private lemma a_one : a 1 = 0 := by
  rw [a, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨b, hb, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 1))
  have hle : b.card ≤ 1 := by
    simpa using Finset.card_le_univ b
  rcases hP b hb with h2 | h3 <;> omega

private lemma a_two : a 2 = 1 := by
  rw [a, Fintype.card_eq_one_iff]
  have hne : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := by decide
  refine ⟨⟨Finpartition.indiscrete hne, by
    intro b hb
    simp only [Finpartition.indiscrete, Finset.mem_singleton] at hb
    left; rw [hb]; decide⟩, ?_⟩
  rintro ⟨P, hP⟩
  apply Subtype.ext
  apply Finpartition.ext
  change P.parts = {Finset.univ}
  obtain ⟨b0, hb0, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 2))
  have hb0_le : b0.card ≤ 2 := by simpa using Finset.card_le_univ b0
  have hb0_eq : b0 = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ b0)
    rcases hP b0 hb0 with h2 | h3 <;> simp <;> omega
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hne'
    have hdisj := P.supIndep.pairwiseDisjoint hb hb0 (by rwa [hb0_eq])
    rw [hb0_eq] at hdisj
    rcases P.nonempty_of_mem_parts hb with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
  · rintro rfl
    exact hb0_eq ▸ hb0

private lemma a_three : a 3 = 1 := by
  rw [a, Fintype.card_eq_one_iff]
  have hne : (Finset.univ : Finset (Fin 3)) ≠ ⊥ := by decide
  refine ⟨⟨Finpartition.indiscrete hne, by
    intro b hb
    simp only [Finpartition.indiscrete, Finset.mem_singleton] at hb
    right; rw [hb]; decide⟩, ?_⟩
  rintro ⟨P, hP⟩
  apply Subtype.ext
  apply Finpartition.ext
  change P.parts = {Finset.univ}
  have hsum : ∑ b ∈ P.parts, b.card = 3 := by
    have := P.sum_card_parts
    simpa using this
  obtain ⟨b0, hb0, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin 3))
  have hb0_3 : b0.card = 3 := by
    rcases hP b0 hb0 with h2 | h3
    · exfalso
      have hrest : ∑ b ∈ P.parts.erase b0, b.card = 1 := by
        have := Finset.add_sum_erase P.parts Finset.card hb0
        omega
      have hne_er : (P.parts.erase b0).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, Finset.sum_empty] at hrest
        omega
      rcases hne_er with ⟨b1, hb1⟩
      have hle : b1.card ≤ ∑ b ∈ P.parts.erase b0, b.card :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb1
      rcases hP b1 (Finset.mem_of_mem_erase hb1) with h12 | h13 <;> omega
    · exact h3
  have hb0_eq : b0 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ b0) (by simp [hb0_3])
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hne'
    have hdisj := P.supIndep.pairwiseDisjoint hb hb0 (by rwa [hb0_eq])
    rw [hb0_eq] at hdisj
    rcases P.nonempty_of_mem_parts hb with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
  · rintro rfl
    exact hb0_eq ▸ hb0

/-- Non-dependent fiber bijection for fixing the block containing `x0`. -/
private lemma card_fiber_eq {m : ℕ} (t : Finset (Fin (m + 3)))
    (ht_sub : t ⊆ Finset.univ.erase (Fin.last (m + 2)))
    (ht_card : t.card = 1 ∨ t.card = 2) :
    (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
      (P.1.part (Fin.last (m + 2))).erase (Fin.last (m + 2)) = t).card =
    Nat.card (P23 (Finset.univ \ insert (Fin.last (m + 2)) t)) := by
  classical
  set x0 : Fin (m + 3) := Fin.last (m + 2)
  have hx0_not : x0 ∉ t := fun h => (Finset.notMem_erase x0 Finset.univ) (ht_sub h)
  let b := insert x0 t
  let Fib := {P : P23 (Finset.univ : Finset (Fin (m + 3))) // (P.1.part x0).erase x0 = t}
  let toQ : Fib → P23 (Finset.univ \ b) := fun ⟨⟨P, hP⟩, ht⟩ =>
    have hb_eq : P.part x0 = b := by
      dsimp only [b]
      rw [← ht, Finset.insert_erase (P.mem_part (Finset.mem_univ x0))]
    have hb_mem : b ∈ P.parts := hb_eq ▸ P.part_mem.mpr (Finset.mem_univ x0)
    ⟨{ parts := P.parts.erase b
       supIndep := P.supIndep.subset (Finset.erase_subset b P.parts)
       sup_parts := by
         ext y
         simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_erase,
           Finset.mem_sdiff, Finset.mem_univ, true_and]
         constructor
         · rintro ⟨c, ⟨hcb, hc⟩, hyc⟩ hyb
           have hdisj := P.supIndep.pairwiseDisjoint hc hb_mem hcb
           exact Finset.disjoint_left.mp hdisj hyc hyb
         · intro hyb
           obtain ⟨c, hc, hyc⟩ := P.exists_mem (Finset.mem_univ y)
           exact ⟨c, ⟨fun hcb => hyb (hcb ▸ hyc), hc⟩, hyc⟩
       bot_notMem := fun h => P.bot_notMem (Finset.mem_of_mem_erase h) },
     fun c hc => hP c (Finset.mem_of_mem_erase hc)⟩
  let ofQ : P23 (Finset.univ \ b) → Fib := fun ⟨Q, hQ⟩ =>
    have hb_not_Q : b ∉ Q.parts := by
      intro hbm
      have hx0_sdiff : x0 ∈ Finset.univ \ b := Q.le hbm (Finset.mem_insert_self x0 t)
      exact (Finset.mem_sdiff.mp hx0_sdiff).2 (Finset.mem_insert_self x0 t)
    let P : Finpartition (Finset.univ : Finset (Fin (m + 3))) :=
      { parts := insert b Q.parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro c1 hc1 c2 hc2 hne
          dsimp only [Function.onFun, id_eq]
          rw [Finset.mem_coe, Finset.mem_insert] at hc1 hc2
          rcases hc1 with rfl | hc1 <;> rcases hc2 with rfl | hc2
          · exact absurd rfl hne
          · exact Finset.disjoint_left.mpr fun y hyb hyc =>
              (Finset.mem_sdiff.mp (Q.le hc2 hyc)).2 hyb
          · exact Finset.disjoint_left.mpr fun y hyc hyb =>
              (Finset.mem_sdiff.mp (Q.le hc1 hyc)).2 hyb
          · exact Q.supIndep.pairwiseDisjoint hc1 hc2 hne
        sup_parts := by
          ext y
          simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_insert,
            Finset.mem_univ, iff_true]
          by_cases hyb : y ∈ b
          · exact ⟨b, Or.inl rfl, hyb⟩
          · obtain ⟨c, hc, hyc⟩ := Q.exists_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyb⟩)
            exact ⟨c, Or.inr hc, hyc⟩
        bot_notMem := by
          rw [Finset.mem_insert]
          rintro (hb0 | hq0)
          · have hx0 : x0 ∈ (∅ : Finset (Fin (m + 3))) := by
              rw [← Finset.bot_eq_empty, hb0]
              exact Finset.mem_insert_self x0 t
            exact Finset.notMem_empty x0 hx0
          · exact Q.bot_notMem hq0 }
    have hP : ∀ c ∈ P.parts, c.card = 2 ∨ c.card = 3 := by
      intro c hc
      rw [Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · rw [Finset.card_insert_of_notMem hx0_not]
        rcases ht_card with h1 | h2
        · left; omega
        · right; omega
      · exact hQ c hc
    have hpart : P.part x0 = b := by
      by_contra hne
      have hdisj := P.supIndep.pairwiseDisjoint (P.part_mem.mpr (Finset.mem_univ x0))
        (Finset.mem_insert_self b Q.parts) hne
      exact Finset.disjoint_left.mp hdisj (P.mem_part (Finset.mem_univ x0))
        (Finset.mem_insert_self x0 t)
    ⟨⟨P, hP⟩, by rw [hpart]; exact Finset.erase_insert hx0_not⟩
  have heq : Fib ≃ P23 (Finset.univ \ b) :=
    { toFun := toQ
      invFun := ofQ
      left_inv := by
        rintro ⟨⟨P, hP⟩, ht⟩
        apply Subtype.ext
        apply Subtype.ext
        apply Finpartition.ext
        dsimp [ofQ, toQ]
        have hb_eq : P.part x0 = b := by
          dsimp only [b]
          rw [← ht, Finset.insert_erase (P.mem_part (Finset.mem_univ x0))]
        have hb_mem : b ∈ P.parts := hb_eq ▸ P.part_mem.mpr (Finset.mem_univ x0)
        exact Finset.insert_erase hb_mem
      right_inv := by
        rintro ⟨Q, hQ⟩
        apply Subtype.ext
        apply Finpartition.ext
        dsimp [toQ, ofQ]
        have hb_not_Q : b ∉ Q.parts := by
          intro hbm
          have hx0_sdiff : x0 ∈ Finset.univ \ b := Q.le hbm (Finset.mem_insert_self x0 t)
          exact (Finset.mem_sdiff.mp hx0_sdiff).2 (Finset.mem_insert_self x0 t)
        exact Finset.erase_insert hb_not_Q }
  have h1 : (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
      (P.1.part x0).erase x0 = t).card = Fintype.card Fib := by
    rw [Fintype.card_subtype]
  rw [h1, ← Nat.card_eq_fintype_card, Nat.card_congr heq]

/-- Three-term recurrence for `a`: `a (m + 3) = (m + 2) * a (m + 1) + (m + 2).choose 2 * a m`. -/
private lemma a_rec (m : ℕ) :
    a (m + 3) = (m + 2) * a (m + 1) + (m + 2).choose 2 * a m := by
  classical
  set x0 : Fin (m + 3) := Fin.last (m + 2)
  let S1 : Finset (Finset (Fin (m + 3))) := (Finset.univ.erase x0).powersetCard 1
  let S2 : Finset (Finset (Fin (m + 3))) := (Finset.univ.erase x0).powersetCard 2
  have hmaps : ∀ P ∈ (Finset.univ : Finset (P23 (Finset.univ : Finset (Fin (m + 3))))),
      (P.1.part x0).erase x0 ∈ S1 ∪ S2 := by
    intro P _
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hsub : (P.1.part x0).erase x0 ⊆ Finset.univ.erase x0 :=
      Finset.erase_subset_erase x0 (Finset.subset_univ _)
    have hx0 : x0 ∈ P.1.part x0 := P.1.mem_part (Finset.mem_univ x0)
    have hmem : P.1.part x0 ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ x0)
    have hc := Finset.card_erase_of_mem hx0
    rcases P.2 (P.1.part x0) hmem with h2 | h3
    · left; exact ⟨hsub, by omega⟩
    · right; exact ⟨hsub, by omega⟩
  have hcard : a (m + 3) = ∑ t ∈ S1 ∪ S2,
      (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
        (P.1.part x0).erase x0 = t).card := by
    rw [a, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_powersetCard] at ht1 ht2
    omega
  rw [hcard, Finset.sum_union hdisj]
  have hsum1 : ∑ t ∈ S1, (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
      (P.1.part x0).erase x0 = t).card = (m + 2) * a (m + 1) := by
    have hcongr : ∑ t ∈ S1, (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
        (P.1.part x0).erase x0 = t).card = ∑ _t ∈ S1, a (m + 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [card_fiber_eq t ht.1 (Or.inl ht.2), card_P23_eq_a]
      congr 1
      have hx0_not : x0 ∉ t := fun h => (Finset.notMem_erase x0 Finset.univ) (ht.1 h)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hx0_not, ht.2]
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin,
      show m + 3 - 1 = m + 2 by omega, Nat.choose_one_right]
  have hsum2 : ∑ t ∈ S2, (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
      (P.1.part x0).erase x0 = t).card = (m + 2).choose 2 * a m := by
    have hcongr : ∑ t ∈ S2, (Finset.univ.filter fun P : P23 (Finset.univ : Finset (Fin (m + 3))) =>
        (P.1.part x0).erase x0 = t).card = ∑ _t ∈ S2, a m := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [card_fiber_eq t ht.1 (Or.inr ht.2), card_P23_eq_a]
      congr 1
      have hx0_not : x0 ∉ t := fun h => (Finset.notMem_erase x0 Finset.univ) (ht.1 h)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hx0_not, ht.2]
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin,
      show m + 3 - 1 = m + 2 by omega]
  rw [hsum1, hsum2]

private def denom (i j : ℕ) : ℕ :=
  2 ^ i * i.factorial * 6 ^ j * j.factorial

private lemma denom_pos (i j : ℕ) : 0 < denom i j := by
  unfold denom
  positivity

private lemma denom_two_dvd (i : ℕ) : 2 ^ i * i.factorial ∣ (2 * i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (2 * (i + 1)).factorial = 2 * (i + 1) * ((2 * i + 1) * (2 * i).factorial) := by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : 2 ^ (i + 1) * (i + 1).factorial = 2 * (i + 1) * (2 ^ i * i.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    rw [h1, h2]
    exact mul_dvd_mul_left (2 * (i + 1)) (dvd_mul_of_dvd_right ih _)

private lemma denom_six_dvd (j : ℕ) : 6 ^ j * j.factorial ∣ (3 * j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (3 * (j + 1)).factorial =
        3 * (j + 1) * ((3 * j + 2) * (3 * j + 1)) * (3 * j).factorial := by
      rw [show 3 * (j + 1) = (3 * j + 2) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : 6 ^ (j + 1) * (j + 1).factorial = 6 * (j + 1) * (6 ^ j * j.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have heven : 2 ∣ (3 * j + 2) * (3 * j + 1) := by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨3 * k + 1, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨3 * k + 2, by ring⟩ _
    rcases heven with ⟨q, hq⟩
    rw [h1, hq, h2]
    have hmul : 3 * (j + 1) * (2 * q) * (3 * j).factorial =
        6 * (j + 1) * (q * (3 * j).factorial) := by ring
    rw [hmul]
    exact mul_dvd_mul_left (6 * (j + 1)) (dvd_mul_of_dvd_right ih q)

private lemma denom_dvd (i j : ℕ) : denom i j ∣ (2 * i + 3 * j).factorial := by
  have h1 : (2 * i).factorial * (3 * j).factorial ∣ (2 * i + 3 * j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (2 * i) (3 * j))
    rw [Nat.add_sub_cancel_left] at this
    exact ⟨(2 * i + 3 * j).choose (2 * i), by linarith⟩
  have h2 : denom i j ∣ (2 * i).factorial * (3 * j).factorial := by
    have : denom i j = (2 ^ i * i.factorial) * (6 ^ j * j.factorial) := by unfold denom; ring
    rw [this]
    exact mul_dvd_mul (denom_two_dvd i) (denom_six_dvd j)
  exact h2.trans h1

private def T (i j : ℕ) : ℕ := (2 * i + 3 * j).factorial / denom i j

private lemma denom_mul_T (i j : ℕ) : denom i j * T i j = (2 * i + 3 * j).factorial :=
  Nat.mul_div_cancel' (denom_dvd i j)

private def f (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), if 2 * i ≤ m ∧ 3 ∣ (m - 2 * i) then T i ((m - 2 * i) / 3) else 0

private lemma T_step {m i j : ℕ} (hm : 2 * i + 3 * j = m + 3) :
    T i j = (if 0 < i then (m + 2) * T (i - 1) j else 0) +
            (if 0 < j then (m + 2).choose 2 * T i (j - 1) else 0) := by
  apply Nat.eq_of_mul_eq_mul_left (denom_pos i j)
  rw [denom_mul_T, mul_add, hm]
  have hterm1 : denom i j * (if 0 < i then (m + 2) * T (i - 1) j else 0) =
      2 * i * (m + 2).factorial := by
    split_ifs with hi
    · have hi_eq : i = (i - 1) + 1 := by omega
      have hdm : denom i j = 2 * i * denom (i - 1) j := by
        unfold denom
        conv_lhs => rw [hi_eq, pow_succ, Nat.factorial_succ]
        rw [← hi_eq]; ring
      have harg : 2 * (i - 1) + 3 * j = m + 1 := by omega
      calc denom i j * ((m + 2) * T (i - 1) j)
          = 2 * i * (m + 2) * (denom (i - 1) j * T (i - 1) j) := by rw [hdm]; ring
        _ = 2 * i * (m + 2) * (m + 1).factorial := by rw [denom_mul_T, harg]
        _ = 2 * i * (m + 2).factorial := by rw [Nat.factorial_succ (m + 1)]; ring
    · have : i = 0 := by omega
      subst this; simp
  have hterm2 : denom i j * (if 0 < j then (m + 2).choose 2 * T i (j - 1) else 0) =
      3 * j * (m + 2).factorial := by
    split_ifs with hj
    · have hj_eq : j = (j - 1) + 1 := by omega
      have hdm : denom i j = 6 * j * denom i (j - 1) := by
        unfold denom
        conv_lhs => rw [hj_eq, pow_succ, Nat.factorial_succ]
        rw [← hj_eq]; ring
      have harg : 2 * i + 3 * (j - 1) = m := by omega
      have hch : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right]
        have hev : 2 ∣ (m + 2) * (m + 1) := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
          · exact dvd_mul_of_dvd_right ⟨k + 1, by ring⟩ _
        exact Nat.mul_div_cancel' hev
      calc denom i j * ((m + 2).choose 2 * T i (j - 1))
          = 3 * j * (2 * (m + 2).choose 2) * (denom i (j - 1) * T i (j - 1)) := by rw [hdm]; ring
        _ = 3 * j * ((m + 2) * (m + 1)) * m.factorial := by rw [hch, denom_mul_T, harg]
        _ = 3 * j * (m + 2).factorial := by
            rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring
    · have : j = 0 := by omega
      subst this; simp
  rw [hterm1, hterm2, ← add_mul, hm, Nat.factorial_succ (m + 2)]

private lemma f_rec (m : ℕ) :
    f (m + 3) = (m + 2) * f (m + 1) + (m + 2).choose 2 * f m := by
  unfold f
  have hsplit : ∑ i ∈ Finset.range (m + 4),
        (if 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) then T i ((m + 3 - 2 * i) / 3) else 0) =
      (∑ i ∈ Finset.range (m + 4),
        if 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) ∧ 0 < i
        then (m + 2) * T (i - 1) ((m + 3 - 2 * i) / 3) else 0) +
      (∑ i ∈ Finset.range (m + 4),
        if 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) ∧ 0 < (m + 3 - 2 * i) / 3
        then (m + 2).choose 2 * T i ((m + 3 - 2 * i) / 3 - 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hcond : 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i)
    · have hm : 2 * i + 3 * ((m + 3 - 2 * i) / 3) = m + 3 := by
        have := Nat.mul_div_cancel' hcond.2; omega
      rw [if_pos hcond, T_step hm]
      simp [hcond]
    · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.1⟩),
        if_neg (fun h => hcond ⟨h.1, h.2.1⟩), add_zero]
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range (m + 4),
          (if 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) ∧ 0 < i
           then (m + 2) * T (i - 1) ((m + 3 - 2 * i) / 3) else 0) =
        ∑ k ∈ Finset.range (m + 3),
          (if 2 * k ≤ m + 1 ∧ 3 ∣ (m + 1 - 2 * k)
           then (m + 2) * T k ((m + 1 - 2 * k) / 3) else 0) := by
      rw [Finset.sum_range_succ']
      simp only [lt_irrefl, and_false, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      have h1 : 2 * (k + 1) ≤ m + 3 ↔ 2 * k ≤ m + 1 := by omega
      have h2 : m + 3 - 2 * (k + 1) = m + 1 - 2 * k := by omega
      simp [h1, h2]
    rw [hshift, Finset.sum_range_succ]
    have hlast : ¬ (2 * (m + 2) ≤ m + 1 ∧ 3 ∣ (m + 1 - 2 * (m + 2))) := by omega
    rw [if_neg hlast, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  · rw [Finset.mul_sum]
    have htrim : ∑ i ∈ Finset.range (m + 4),
          (if 2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) ∧ 0 < (m + 3 - 2 * i) / 3
           then (m + 2).choose 2 * T i ((m + 3 - 2 * i) / 3 - 1) else 0) =
        ∑ i ∈ Finset.range (m + 1),
          (if 2 * i ≤ m ∧ 3 ∣ (m - 2 * i)
           then (m + 2).choose 2 * T i ((m - 2 * i) / 3) else 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have h0 : ∀ x : ℕ, m + 1 ≤ x → ¬ (2 * x ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * x) ∧ 0 < (m + 3 - 2 * x) / 3) := by
        intro x hx; omega
      rw [if_neg (h0 _ (by omega)), if_neg (h0 _ (by omega)), if_neg (h0 _ (by omega))]
      simp only [add_zero]
      apply Finset.sum_congr rfl
      intro i _
      have hiff : (2 * i ≤ m + 3 ∧ 3 ∣ (m + 3 - 2 * i) ∧ 0 < (m + 3 - 2 * i) / 3) ↔
          (2 * i ≤ m ∧ 3 ∣ (m - 2 * i)) := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hge3 : 3 ≤ m + 3 - 2 * i := by omega
          have heq : m + 3 - 2 * i = (m - 2 * i) + 3 := by omega
          rw [heq] at h2
          exact ⟨by omega, (Nat.dvd_add_left (dvd_refl 3)).mp h2⟩
        · rintro ⟨h1, h2⟩
          have heq : m + 3 - 2 * i = (m - 2 * i) + 3 := by omega
          refine ⟨by omega, by rw [heq]; exact dvd_add h2 (dvd_refl 3), by omega⟩
      by_cases hc : 2 * i ≤ m ∧ 3 ∣ (m - 2 * i)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
        have hdiv : (m + 3 - 2 * i) / 3 - 1 = (m - 2 * i) / 3 := by omega
        rw [hdiv]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    rw [htrim]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring

private lemma a_eq_f (m : ℕ) : a m = f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rw [a_zero]; decide
    | 1 => rw [a_one]; decide
    | 2 => rw [a_two]; decide
    | 3 => rw [a_three]; decide
    | k + 4 =>
      rw [a_rec (k + 1), f_rec (k + 1), ih (k + 2) (by omega), ih (k + 1) (by omega)]

private lemma prime_pow_dvd_T {p e i j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hm : p ^ e ≤ 2 * i + 3 * j) :
    p ^ e ∣ T i j := by
  have : Fact p.Prime := ⟨hp⟩
  set m := 2 * i + 3 * j with hm_def
  have hT_pos : 0 < T i j := by
    have hmul : denom i j * T i j = m.factorial := denom_mul_T i j
    have hfac : 0 < m.factorial := Nat.factorial_pos m
    by_contra h0
    have : T i j = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  rw [padicValNat_dvd_iff_le (Nat.ne_of_gt hT_pos)]
  have hval_mul : padicValNat p (denom i j) + padicValNat p (T i j) =
      padicValNat p m.factorial := by
    rw [← padicValNat.mul (Nat.ne_of_gt (denom_pos i j)) (Nat.ne_of_gt hT_pos),
      denom_mul_T]
  have hval_denom : padicValNat p (denom i j) =
      padicValNat p i.factorial + padicValNat p j.factorial := by
    unfold denom
    have h2 : padicValNat p (2 ^ i) = 0 :=
      padicValNat.eq_zero_of_not_dvd fun h => by
        have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h); omega
    have h6 : padicValNat p (6 ^ j) = 0 :=
      padicValNat.eq_zero_of_not_dvd fun h => by
        have h23 : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (by simpa using hp.dvd_of_dvd_pow h)
        rcases h23 with h2' | h3'
        · have := Nat.le_of_dvd (by omega) h2'; omega
        · have := Nat.le_of_dvd (by omega) h3'; omega
    rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero j),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero i),
      h2, h6]
    omega
  set b := m + e + 2
  have hlog_lt : ∀ x : ℕ, x ≤ m → Nat.log p x < b := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [b]
    · apply Nat.log_lt_of_lt_pow hx0
      exact lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp.one_lt).le
  have hleg_m : padicValNat p m.factorial = ∑ r ∈ Finset.Ico 1 b, m / p ^ r :=
    padicValNat_factorial (hlog_lt m le_rfl)
  have hleg_i : padicValNat p i.factorial = ∑ r ∈ Finset.Ico 1 b, i / p ^ r :=
    padicValNat_factorial (hlog_lt i (by omega))
  have hleg_j : padicValNat p j.factorial = ∑ r ∈ Finset.Ico 1 b, j / p ^ r :=
    padicValNat_factorial (hlog_lt j (by omega))
  have hterm_ge : ∀ r ∈ Finset.Ico 1 b,
      (if r ≤ e then 1 else 0) + (i / p ^ r + j / p ^ r) ≤ m / p ^ r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hpr_pos : 0 < p ^ r := by positivity
    split_ifs with hre
    · have hpr_le : p ^ r ≤ m := (Nat.pow_le_pow_right hp.pos hre).trans hm
      have hq : 1 ≤ m / p ^ r := Nat.div_pos hpr_le hpr_pos
      have h1 : (i / p ^ r) * p ^ r ≤ i := Nat.div_mul_le_self i (p ^ r)
      have h2 : (j / p ^ r) * p ^ r ≤ j := Nat.div_mul_le_self j (p ^ r)
      have h3 : m < (m / p ^ r + 1) * p ^ r := by
        have := Nat.lt_mul_div_succ m hpr_pos
        linarith
      have h4 : 2 * (i / p ^ r + j / p ^ r) * p ^ r < (m / p ^ r + 1) * p ^ r := by
        nlinarith
      have h5 : 2 * (i / p ^ r + j / p ^ r) < m / p ^ r + 1 :=
        lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
      omega
    · have h1 : (i / p ^ r) * p ^ r ≤ i := Nat.div_mul_le_self i (p ^ r)
      have h2 : (j / p ^ r) * p ^ r ≤ j := Nat.div_mul_le_self j (p ^ r)
      have h3 : (i / p ^ r + j / p ^ r) * p ^ r ≤ m := by nlinarith
      have h4 : i / p ^ r + j / p ^ r ≤ m / p ^ r := (Nat.le_div_iff_mul_le hpr_pos).mpr h3
      omega
  have hsum_le := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hleg_m, ← hleg_i, ← hleg_j] at hsum_le
  have hsum_ones : ∑ r ∈ Finset.Ico 1 b, (if r ≤ e then 1 else 0) = e := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.Ico 1 b).filter (· ≤ e) = Finset.Ico 1 (e + 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hfilt, Nat.card_Ico]
    omega
  omega

private lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ s, f p ∣ k) :
    (∏ p ∈ s, f p) ∣ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h1 : f p ∣ k := hdvd p (Finset.mem_insert_self p s)
    have h2 : (∏ q ∈ s, f q) ∣ k :=
      ih (fun q hq r hr hqr =>
        hcop q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr) hqr)
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hc : Nat.Coprime (f p) (∏ q ∈ s, f q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hcop p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private theorem main_proof (n k : ℕ) (h2 : Nat.Coprime n 2) (h3 : Nat.Coprime n 3) :
    n ∣ a (n + k) := by
  by_cases hn0 : n = 0
  · subst hn0
    have : Nat.Coprime 0 2 := h2
    simp at this
  rw [a_eq_f]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  rw [← hprod]
  apply prod_dvd_of_pairwise_coprime
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := by
        intro h; subst h
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_gcd hp_dvd_n (dvd_refl 2)
          rwa [h2] at this
        exact absurd (Nat.le_of_dvd (by omega) h21) (by omega)
      have hp3 : p ≠ 3 := by
        intro h; subst h
        have h31 : 3 ∣ 1 := by
          have := Nat.dvd_gcd hp_dvd_n (dvd_refl 3)
          rwa [h3] at this
        exact absurd (Nat.le_of_dvd (by omega) h31) (by omega)
      have hp4 : p ≠ 4 := fun h => absurd (h ▸ hp_prime) (by decide)
      have := hp_prime.two_le
      omega
    set e := n.factorization p
    have he1 : 1 ≤ e :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime hn0).mp hp_dvd_n
    have hpe_le : p ^ e ≤ n + k :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)).trans (Nat.le_add_right n k)
    unfold f
    apply Finset.dvd_sum
    intro i _
    split_ifs with hcond
    · have hm : 2 * i + 3 * ((n + k - 2 * i) / 3) = n + k := by
        have := Nat.mul_div_cancel' hcond.2; omega
      exact prime_pow_dvd_T hp_prime hp5 he1 (by omega)
    · exact dvd_zero _

end OMA.P_oeis_a227937

theorem OMA.solution : type_of% @OMA.S_oeis_a227937.main :=
  OMA.P_oeis_a227937.main_proof
