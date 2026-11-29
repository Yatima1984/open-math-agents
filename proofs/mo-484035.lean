import OMAStatements.S_mo_484035
import Mathlib

/-!
# Proof of MO 484035 (`mo-484035`)

We verify correctness of the dynamic program `(table, recover)` for partitioning `ground n = Icc 1 n`
into two nonempty subsets to maximize the minimum of their population variances:
1. `mem_table_iff`: `t ∈ table n ↔ ∃ a ⊆ ground n, stats a = t` (by induction on `n`).
2. `recover_spec`: if `t ∈ table n`, then `recover n t ⊆ ground n` and `stats (recover n t) = t`
   (by induction on `n`).
3. `stats_sdiff`: for `a ⊆ b`, `stats (b \ a) = minus (stats b) (stats a)`.
4. For `n ≥ 2`, `stats {1} ∈ feasible n`, so `feasible n` is nonempty and achieves a maximum of
   `value n`, giving `(winners n).Nonempty` and optimality of every `w ∈ winners n`.
-/

namespace OMAP_mo_484035

open OMA.S_mo_484035

private lemma stats_insert {x : ℕ} {s : Finset ℕ} (hx : x ∉ s) :
    stats (insert x s) = takeStep x (stats s) := by
  unfold stats takeStep
  simp only [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
  exact Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _))

private lemma stats_sdiff {a b : Finset ℕ} (hab : a ⊆ b) :
    stats (b \ a) = minus (stats b) (stats a) := by
  unfold stats minus
  have h1 : (b \ a).card = b.card - a.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hab]
  have h2 : ∑ x ∈ b \ a, x = (∑ x ∈ b, x) - ∑ x ∈ a, x := by
    have := Finset.sum_sdiff (f := fun x => x) hab
    omega
  have h3 : ∑ x ∈ b \ a, x ^ 2 = (∑ x ∈ b, x ^ 2) - ∑ x ∈ a, x ^ 2 := by
    have := Finset.sum_sdiff (f := fun x => x ^ 2) hab
    omega
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma ground_zero : ground 0 = ∅ := by
  unfold ground
  simp

private lemma ground_succ (n : ℕ) : ground (n + 1) = insert (n + 1) (ground n) := by
  unfold ground
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_ground (n : ℕ) : n + 1 ∉ ground n := by
  unfold ground
  simp

private lemma mem_table_iff (n : ℕ) (t : Stats) :
    t ∈ table n ↔ ∃ a : Finset ℕ, a ⊆ ground n ∧ stats a = t := by
  induction n generalizing t with
  | zero =>
    simp only [table, Finset.mem_singleton, ground_zero, Finset.subset_empty]
    constructor
    · rintro rfl
      exact ⟨∅, rfl, by simp [stats]⟩
    · rintro ⟨a, rfl, rfl⟩
      simp [stats]
  | succ n ih =>
    simp only [table, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨u, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨a, ha.trans (by rw [ground_succ]; exact Finset.subset_insert _ _), rfl⟩
      · have hnot : n + 1 ∉ a := fun h => notMem_ground n (ha h)
        refine ⟨insert (n + 1) a, ?_, stats_insert hnot⟩
        rw [ground_succ]
        exact Finset.insert_subset_insert (n + 1) ha
    · rintro ⟨a, ha, rfl⟩
      by_cases hmem : n + 1 ∈ a
      · right
        refine ⟨stats (a.erase (n + 1)), ⟨a.erase (n + 1), ?_, rfl⟩, ?_⟩
        · intro x hx
          rw [Finset.mem_erase] at hx
          have hx' := ha hx.2
          rw [ground_succ, Finset.mem_insert] at hx'
          rcases hx' with rfl | h
          · exact absurd rfl hx.1
          · exact h
        · rw [← stats_insert (Finset.notMem_erase (n + 1) a), Finset.insert_erase hmem]
      · left
        refine ⟨a, ?_, rfl⟩
        intro x hx
        have hx' := ha hx
        rw [ground_succ, Finset.mem_insert] at hx'
        rcases hx' with rfl | h
        · exact absurd hx hmem
        · exact h

private lemma minus_takeStep (x : ℕ) (u : Stats) :
    minus (takeStep x u) (1, x, x ^ 2) = u := by
  rcases u with ⟨c, s, q⟩
  unfold minus takeStep
  simp

private lemma recover_spec (n : ℕ) (t : Stats) (ht : t ∈ table n) :
    recover n t ⊆ ground n ∧ stats (recover n t) = t := by
  induction n generalizing t with
  | zero =>
    simp only [table, Finset.mem_singleton] at ht
    subst ht
    exact ⟨Finset.empty_subset _, by simp [recover, stats]⟩
  | succ n ih =>
    unfold recover
    by_cases hprev : t ∈ table n
    · rw [if_pos hprev]
      rcases ih t hprev with ⟨hsub, hst⟩
      exact ⟨hsub.trans (by rw [ground_succ]; exact Finset.subset_insert _ _), hst⟩
    · rw [if_neg hprev]
      have ht' : t ∈ (table n).image (takeStep (n + 1)) := by
        simp only [table, Finset.mem_union] at ht
        exact ht.resolve_left hprev
      rcases Finset.mem_image.mp ht' with ⟨u, hu, rfl⟩
      rw [minus_takeStep]
      rcases ih u hu with ⟨hsub, hst⟩
      have hnot : n + 1 ∉ recover n u := fun h => notMem_ground n (hsub h)
      refine ⟨?_, ?_⟩
      · rw [ground_succ]
        exact Finset.insert_subset_insert (n + 1) hsub
      · rw [stats_insert hnot, hst]

private lemma card_ground (n : ℕ) : (ground n).card = n := by
  unfold ground
  simp

private theorem main_proof : ∀ n : ℕ, 2 ≤ n → (winners n).Nonempty ∧ ∀ w ∈ winners n,
    w ⊆ ground n ∧ w.Nonempty ∧ (ground n \ w).Nonempty ∧
    ∀ a : Finset ℕ, a ⊆ ground n → a.Nonempty → (ground n \ a).Nonempty →
      min (variance (stats a)) (variance (stats (ground n \ a))) ≤
      min (variance (stats w)) (variance (stats (ground n \ w))) := by
  intro n hn
  have hfeas_ne : (feasible n).Nonempty := by
    refine ⟨stats {1}, ?_⟩
    unfold feasible
    rw [Finset.mem_filter]
    refine ⟨(mem_table_iff n _).mpr ⟨{1}, ?_, rfl⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      unfold ground
      rw [Finset.mem_Icc]
      omega
    · simp only [stats, Finset.card_singleton]
      omega
  constructor
  · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (feasible n) (value n) hfeas_ne
    refine ⟨recover n t, ?_⟩
    unfold winners
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hmax⟩, rfl⟩
  · intro w hw
    unfold winners at hw
    rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨ht_feas, ht_max⟩
    unfold feasible at ht_feas
    rw [Finset.mem_filter] at ht_feas
    rcases ht_feas with ⟨ht_tab, ht_pos, ht_lt⟩
    rcases recover_spec n t ht_tab with ⟨hw_sub, hw_st⟩
    have hw_card : (recover n t).card = t.1 := congrArg Prod.fst hw_st
    have hw_ne : (recover n t).Nonempty := Finset.card_pos.mp (by omega)
    have hcomp_ne : (ground n \ recover n t).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hw_sub, card_ground]
      omega
    refine ⟨hw_sub, hw_ne, hcomp_ne, ?_⟩
    intro a ha ha_ne hca_ne
    have ha_card_pos : 0 < a.card := Finset.card_pos.mpr ha_ne
    have ha_card_lt : a.card < n := by
      have hpos : 0 < (ground n \ a).card := Finset.card_pos.mpr hca_ne
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ha, card_ground] at hpos
      omega
    have ha_feas : stats a ∈ feasible n := by
      unfold feasible
      rw [Finset.mem_filter]
      exact ⟨(mem_table_iff n _).mpr ⟨a, ha, rfl⟩, ha_card_pos, ha_card_lt⟩
    have hle := ht_max (stats a) ha_feas
    unfold value at hle
    rw [← stats_sdiff ha, ← hw_st, ← stats_sdiff hw_sub] at hle
    exact hle

end OMAP_mo_484035

theorem OMA.solution : type_of% @OMA.S_mo_484035.main :=
  OMAP_mo_484035.main_proof
