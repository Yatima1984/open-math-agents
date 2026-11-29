import OMAStatements.S_oeis_a289386
import Mathlib

namespace OMA.P_oeis_a289386

open OMA.S_oeis_a289386

/-! ### Helper lemmas on lists -/

private lemma getLastD_append_of_ne_nil {α : Type*} (l1 l2 : List α) (d : α) (hl2 : l2 ≠ []) :
    (l1 ++ l2).getLastD d = l2.getLastD d := by
  simp [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hl2]

private lemma getLastD_replicate {α : Type*} (n : ℕ) (a : α) :
    (List.replicate n a).getLastD a = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.getLastD_cons]
    exact ih

private lemma rotate_cons_one {α : Type*} (x : α) (xs : List α) :
    (x :: xs).rotate 1 = xs ++ [x] := by
  cases xs with
  | nil => simp
  | cons y ys =>
    simp only [List.rotate, List.length_cons]
    have hmod : 1 % (ys.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp

private lemma rotate_mul_length {α : Type*} (l : List α) (c : ℕ) :
    l.rotate (l.length * c) = l := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]

/-! ### Part 1: Conjugating `roundPos` to cyclic rotation of gap lists -/

private def adjXor : Bool → List Bool → List Bool
  | _, [] => []
  | prev, b :: bs => xor prev b :: adjXor b bs

private lemma adjXor_length (prev : Bool) (l : List Bool) :
    (adjXor prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [adjXor, ih]

private lemma adjXor_append (prev : Bool) (l1 l2 : List Bool) :
    adjXor prev (l1 ++ l2) = adjXor prev l1 ++ adjXor (l1.getLastD prev) l2 := by
  induction l1 generalizing prev with
  | nil => simp [adjXor]
  | cons b bs ih =>
    simp only [List.cons_append, adjXor, List.getLastD_cons]
    rw [ih]

private lemma adjXor_not (prev : Bool) (l : List Bool) :
    adjXor (!prev) (l.map Bool.not) = adjXor prev l := by
  induction l generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, adjXor]
    have hxor : xor (!prev) (!b) = xor prev b := by cases prev <;> cases b <;> rfl
    rw [hxor, ih]

private lemma adjXor_injective (prev : Bool) : Function.Injective (adjXor prev) := by
  intro l1 l2 h
  induction l1 generalizing l2 prev with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [adjXor] at h
  | cons b1 bs1 ih =>
    cases l2 with
    | nil => simp [adjXor] at h
    | cons b2 bs2 =>
      simp only [adjXor, List.cons.injEq] at h
      have hb : b1 = b2 := by cases prev <;> cases b1 <;> cases b2 <;> simp_all
      subst hb
      exact congrArg (b1 :: ·) (ih b1 h.2)

private lemma adjXor_replicate_true (r : ℕ) :
    adjXor true (List.replicate r true) = List.replicate r false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, adjXor, ih]

private lemma adjXor_replicate_false (r : ℕ) :
    adjXor false (List.replicate r false) = List.replicate r false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, adjXor, ih]

private def E (w : List Bool) : List Bool :=
  adjXor true (w ++ [false, true])

private lemma E_injective : Function.Injective E := by
  intro w1 w2 h
  have h1 := adjXor_injective true h
  exact List.append_inj_left' h1 rfl

private lemma E_length (w : List Bool) : (E w).length = w.length + 2 := by
  simp [E, adjXor_length]

private lemma xor_fold_adjXor (prev : Bool) (l : List Bool) :
    (adjXor prev l).foldl xor false = xor prev (l.getLastD prev) := by
  have hgen : ∀ (acc prev : Bool) (l : List Bool),
      (adjXor prev l).foldl xor acc = xor acc (xor prev (l.getLastD prev)) := by
    intro acc prev l
    induction l generalizing acc prev with
    | nil => cases acc <;> cases prev <;> rfl
    | cons b bs ih =>
      simp only [adjXor, List.foldl_cons, List.getLastD_cons]
      rw [ih]
      generalize bs.getLastD b = z
      cases acc <;> cases prev <;> cases b <;> cases z <;> rfl
  simpa using hgen false prev l

private lemma foldl_xor_eq_decide_odd (l : List Bool) :
    l.foldl xor false = decide (Odd (l.count true)) := by
  have hgen : ∀ (acc : Bool) (l : List Bool),
      l.foldl xor acc = xor acc (decide (Odd (l.count true))) := by
    intro acc l
    induction l generalizing acc with
    | nil => cases acc <;> simp
    | cons b bs ih =>
      simp only [List.foldl_cons, ih]
      cases b with
      | false =>
        simp only [List.count_cons_of_ne (by decide : false ≠ true)]
        cases acc <;> simp
      | true =>
        simp only [List.count_cons_self]
        cases acc <;> by_cases h : Odd (bs.count true)
        · have hev : Even (bs.count true + 1) := h.add_one
          have hnodd : ¬ Odd (bs.count true + 1) := Nat.not_odd_iff_even.mpr hev
          simp [h, hnodd]
        · have hev : Even (bs.count true) := Nat.not_odd_iff_even.mp h
          have hodd : Odd (bs.count true + 1) := hev.add_one
          simp [h, hodd]
        · have hev : Even (bs.count true + 1) := h.add_one
          have hnodd : ¬ Odd (bs.count true + 1) := Nat.not_odd_iff_even.mpr hev
          simp [h, hnodd]
        · have hev : Even (bs.count true) := Nat.not_odd_iff_even.mp h
          have hodd : Odd (bs.count true + 1) := hev.add_one
          simp [h, hodd]
  simpa using hgen false l

private lemma E_count_even (w : List Bool) : Even ((E w).count true) := by
  have hfold := xor_fold_adjXor true (w ++ [false, true])
  have hlast : (w ++ [false, true]).getLastD true = true := by
    rw [getLastD_append_of_ne_nil _ _ _ (by simp)]
    rfl
  rw [hlast] at hfold
  change (E w).foldl xor false = false at hfold
  rw [foldl_xor_eq_decide_odd] at hfold
  exact Nat.not_odd_iff_even.mp (by simpa using hfold)

private lemma E_getLastD (w : List Bool) : (E w).getLastD false = true := by
  unfold E
  rw [adjXor_append, getLastD_append_of_ne_nil _ _ _ (by simp [adjXor])]
  cases w.getLastD true <;> rfl

private def fromGaps : List ℕ → List Bool
  | [] => []
  | r :: rs => List.replicate r false ++ [true] ++ fromGaps rs

private lemma fromGaps_length (g : List ℕ) : (fromGaps g).length = g.sum + g.length := by
  induction g with
  | nil => simp [fromGaps]
  | cons r rs ih =>
    simp [fromGaps, ih]
    omega

private lemma fromGaps_append (g1 g2 : List ℕ) :
    fromGaps (g1 ++ g2) = fromGaps g1 ++ fromGaps g2 := by
  induction g1 with
  | nil => simp [fromGaps]
  | cons r rs ih => simp [fromGaps, ih, List.append_assoc]

private lemma fromGaps_count_true (g : List ℕ) : (fromGaps g).count true = g.length := by
  induction g with
  | nil => simp [fromGaps]
  | cons r rs ih =>
    simp only [fromGaps, List.count_append, List.count_replicate, beq_self_eq_true,
      List.count_singleton, ih, List.length_cons]
    have : (false == true) = false := rfl
    simp [this]
    omega

private lemma fromGaps_getLastD {g : List ℕ} (hne : g ≠ []) :
    (fromGaps g).getLastD false = true := by
  induction g with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp only [fromGaps, List.append_nil]
      rw [getLastD_append_of_ne_nil _ _ _ (by simp)]
      rfl
    | cons r2 rs2 =>
      have hne2 : fromGaps (r2 :: rs2) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [fromGaps] at this
      rw [fromGaps, getLastD_append_of_ne_nil _ _ _ hne2]
      exact ih (List.cons_ne_nil r2 rs2)

private lemma fromGaps_injective : Function.Injective fromGaps := by
  intro g1 g2 h
  induction g1 generalizing g2 with
  | nil =>
    cases g2 with
    | nil => rfl
    | cons r rs =>
      have := congrArg List.length h
      simp [fromGaps] at this
  | cons r1 rs1 ih =>
    cases g2 with
    | nil =>
      have := congrArg List.length h
      simp [fromGaps] at this
    | cons r2 rs2 =>
      simp only [fromGaps, List.append_assoc] at h
      have hr : r1 = r2 := by
        induction r1 generalizing r2 with
        | zero =>
          cases r2 with
          | zero => rfl
          | succ r2' => simp [List.replicate_succ] at h
        | succ r1' ihr =>
          cases r2 with
          | zero => simp [List.replicate_succ] at h
          | succ r2' =>
            simp [List.replicate_succ] at h
            exact congrArg Nat.succ (ihr r2' h)
      subst hr
      have h' := List.append_cancel_left h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h'
      exact congrArg (r1 :: ·) (ih h')

private lemma exists_fromGaps_of_getLastD {u : List Bool} (hne : u ≠ [])
    (hlast : u.getLastD false = true) : ∃ g : List ℕ, fromGaps g = u := by
  have hmain : ∀ n : ℕ, ∀ u : List Bool, u.length = n → u ≠ [] →
      u.getLastD false = true → ∃ g : List ℕ, fromGaps g = u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hlen hne hlast
      have hsplit : ∃ r rest, u = List.replicate r false ++ true :: rest := by
        clear ih hlen
        induction u with
        | nil => exact absurd rfl hne
        | cons b bs ihb =>
          cases b with
          | true => exact ⟨0, bs, rfl⟩
          | false =>
            have hbs_ne : bs ≠ [] := by
              intro h; subst h; simp at hlast
            have hbs_last : bs.getLastD false = true := by
              cases bs with
              | nil => exact absurd rfl hbs_ne
              | cons c cs => simpa [List.getLastD_cons] using hlast
            obtain ⟨r, rest, hr⟩ := ihb hbs_ne hbs_last
            exact ⟨r + 1, rest, by rw [List.replicate_succ, List.cons_append, hr]⟩
      obtain ⟨r, rest, hru⟩ := hsplit
      cases rest with
      | nil => exact ⟨[r], by simp [fromGaps, hru]⟩
      | cons c cs =>
        have hlen' : (c :: cs).length < n := by
          rw [← hlen, hru]; simp; omega
        have hlast' : (c :: cs).getLastD false = true := by
          rw [hru] at hlast
          have h1 := getLastD_append_of_ne_nil (List.replicate r false ++ [true]) (c :: cs)
            false (List.cons_ne_nil c cs)
          simp only [List.append_assoc, List.singleton_append] at h1
          rw [h1] at hlast
          exact hlast
        obtain ⟨g, hg⟩ := ih (c :: cs).length hlen' (c :: cs) rfl (List.cons_ne_nil c cs) hlast'
        exact ⟨r :: g, by rw [fromGaps, hg, hru]; simp⟩
  exact hmain u.length u rfl hne hlast

private lemma roundPos_replicate_true (r : ℕ) (c : List Bool) :
    roundPos (List.replicate r true ++ c) = roundPos c ++ List.replicate r false := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, roundPos, ih, List.replicate_succ',
      List.append_assoc]

private lemma roundPos_all_true (k : ℕ) :
    roundPos (List.replicate k true) = List.replicate k false := by
  have := roundPos_replicate_true k []
  simpa [roundPos] using this

private lemma list_split_first_false (w : List Bool) :
    (∃ k, w = List.replicate k true) ∨ (∃ r c, w = List.replicate r true ++ false :: c) := by
  induction w with
  | nil => left; exact ⟨0, rfl⟩
  | cons b bs ih =>
    cases b with
    | false => right; exact ⟨0, bs, rfl⟩
    | true =>
      rcases ih with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
      · left; exact ⟨k + 1, by simp [List.replicate_succ]⟩
      · right; exact ⟨r + 1, c, by simp [List.replicate_succ]⟩

private lemma E_roundPos_eq_rotate {w : List Bool} {g : List ℕ} (h : E w = fromGaps g) :
    E (roundPos w) = fromGaps (g.rotate 1) := by
  rcases list_split_first_false w with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · have hE1 : E (List.replicate k true) = fromGaps [k, 0] := by
      unfold E
      rw [adjXor_append, adjXor_replicate_true, getLastD_replicate]
      simp [fromGaps, adjXor]
    have hg : g = [k, 0] := fromGaps_injective (h.symm.trans hE1)
    subst hg
    rw [roundPos_all_true, rotate_cons_one]
    have hE2 : E (List.replicate k false) = fromGaps [0, k] := by
      unfold E
      cases k with
      | zero => simp [fromGaps, adjXor]
      | succ k' =>
        rw [List.replicate_succ, List.cons_append, adjXor, adjXor_append,
          adjXor_replicate_false, getLastD_replicate]
        simp [fromGaps, adjXor, List.replicate_succ']
    simpa using hE2
  · rw [roundPos_replicate_true, roundPos]
    have hE1 : E (List.replicate r true ++ false :: c) =
        List.replicate r false ++ [true] ++ (adjXor false (c ++ [false]) ++ [true]) := by
      unfold E
      rw [List.append_assoc, adjXor_append, adjXor_replicate_true, getLastD_replicate]
      have hsplit2 : false :: c ++ [false, true] = false :: ((c ++ [false]) ++ [true]) := by simp
      rw [hsplit2, adjXor]
      have hlast_cf : (c ++ [false]).getLastD false = false := by
        rw [getLastD_append_of_ne_nil _ _ _ (by simp)]; rfl
      rw [adjXor_append, hlast_cf]
      simp [adjXor]
    have hE2 : E (c.map Bool.not ++ [true] ++ List.replicate r false) =
        (adjXor false (c ++ [false]) ++ [true]) ++ List.replicate r false ++ [true] := by
      unfold E
      have hmap : c.map Bool.not ++ [true] = (c ++ [false]).map Bool.not := by simp
      have hlast_cm : ((c ++ [false]).map Bool.not).getLastD true = true := by
        rw [← hmap, getLastD_append_of_ne_nil _ _ _ (by simp)]; rfl
      have hassoc : c.map Bool.not ++ [true] ++ List.replicate r false ++ [false, true] =
          (c ++ [false]).map Bool.not ++ (List.replicate r false ++ [false, true]) := by
        rw [← hmap]; simp [List.append_assoc]
      rw [hassoc, adjXor_append]
      have hnot : adjXor true ((c ++ [false]).map Bool.not) = adjXor false (c ++ [false]) := by
        simpa using adjXor_not false (c ++ [false])
      rw [hnot, hlast_cm]
      cases r with
      | zero => simp [adjXor]
      | succ r' =>
        rw [List.replicate_succ, List.cons_append, adjXor,
          adjXor_append false (List.replicate r' false) [false, true],
          adjXor_replicate_false, getLastD_replicate]
        simp [adjXor, List.append_assoc]
        rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]
        rfl
    have hlast_rest : (adjXor false (c ++ [false]) ++ [true]).getLastD false = true := by
      rw [getLastD_append_of_ne_nil _ _ _ (by simp)]; rfl
    obtain ⟨rs, hrs⟩ := exists_fromGaps_of_getLastD (by simp) hlast_rest
    have hE1' : E (List.replicate r true ++ false :: c) = fromGaps (r :: rs) := by
      rw [hE1, fromGaps, hrs]
    have hg : g = r :: rs := fromGaps_injective (h.symm.trans hE1')
    subst hg
    rw [rotate_cons_one, fromGaps_append, hrs, hE2]
    simp [fromGaps, List.append_assoc]

private lemma E_roundPos_iter {w : List Bool} {g : List ℕ} (h : E w = fromGaps g) (t : ℕ) :
    E (roundPos^[t] w) = fromGaps (g.rotate t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply', E_roundPos_eq_rotate ih, List.rotate_rotate]

private def decode : Bool → List Bool → List Bool
  | _, [] => []
  | prev, b :: bs => xor prev b :: decode (xor prev b) bs

private lemma decode_length (prev : Bool) (u : List Bool) :
    (decode prev u).length = u.length := by
  induction u generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [decode, ih]

private lemma adjXor_decode (prev : Bool) (u : List Bool) :
    adjXor prev (decode prev u) = u := by
  induction u generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    simp only [decode, adjXor, ih, List.cons.injEq, and_true]
    cases prev <;> cases b <;> rfl

private lemma exists_E_of_valid {k : ℕ} {u : List Bool} (hlen : u.length = k + 2)
    (hlast : u.getLastD false = true) (heven : Even (u.count true)) :
    ∃ w : List Bool, w.length = k ∧ E w = u := by
  let v := decode true u
  have hv_len : v.length = k + 2 := by rw [decode_length, hlen]
  have hv_adj : adjXor true v = u := adjXor_decode true u
  have hv_last : v.getLastD true = true := by
    have hfold := xor_fold_adjXor true v
    rw [hv_adj, foldl_xor_eq_decide_odd] at hfold
    have hnodd : ¬ Odd (u.count true) := Nat.not_odd_iff_even.mpr heven
    simp only [hnodd, decide_false] at hfold
    cases h : v.getLastD true <;> simp_all
  let w := v.take k
  let tail := v.drop k
  have hwt : w ++ tail = v := List.take_append_drop k v
  have hw_len : w.length = k := by simp [w, hv_len]
  have htail_len : tail.length = 2 := by simp [tail, hv_len]
  rcases List.length_eq_two.mp htail_len with ⟨a, b, htail⟩
  have hb : b = true := by
    have h1 : (w ++ [a, b]).getLastD true = b := by
      rw [getLastD_append_of_ne_nil _ _ _ (by simp)]; rfl
    rw [← htail, hwt, hv_last] at h1
    exact h1.symm
  subst hb
  have ha : a = false := by
    have hu : adjXor true (w ++ [a, true]) = u := by rwa [← htail, hwt]
    rw [adjXor_append] at hu
    have hlast_u : (adjXor (w.getLastD true) [a, true]).getLastD false = xor a true := by
      cases w.getLastD true <;> cases a <;> rfl
    have h1 := getLastD_append_of_ne_nil (adjXor true w) (adjXor (w.getLastD true) [a, true])
      false (by simp [adjXor])
    rw [hu, hlast, hlast_u] at h1
    cases a
    · rfl
    · simp at h1
  subst ha
  refine ⟨w, hw_len, ?_⟩
  unfold E
  rwa [← htail, hwt]

private lemma restores_iff (k t : ℕ) (hk : 0 < k) :
    restores k t ↔ 2 * Nat.lcmUpto ((k + 1) / 2) ∣ t := by
  constructor
  · intro hrest
    have h2m : ∀ m : ℕ, 1 ≤ m → m ≤ (k + 1) / 2 → 2 * m ∣ t := by
      intro m hm1 hm2
      let d := k + 2 - 2 * m
      have hd_pos : 1 ≤ d := by omega
      let g : List ℕ := d :: List.replicate (2 * m - 1) 0
      have hg_len : g.length = 2 * m := by simp [g]; omega
      have hg_sum : g.sum = d := by simp [g]
      let u := fromGaps g
      have hu_len : u.length = k + 2 := by
        rw [fromGaps_length, hg_sum, hg_len]; omega
      have hu_cnt : Even (u.count true) := by
        rw [fromGaps_count_true, hg_len]; exact ⟨m, by omega⟩
      have hu_last : u.getLastD false = true := fromGaps_getLastD (List.cons_ne_nil _ _)
      obtain ⟨w, hw_len, hEw⟩ := exists_E_of_valid hu_len hu_last hu_cnt
      have hfix : roundPos^[t] w = w := hrest w hw_len
      have hrot : g.rotate t = g := by
        have h1 := E_roundPos_iter hEw t
        rw [hfix, hEw] at h1
        exact fromGaps_injective h1.symm
      have hget : (g.rotate t)[0]'(by simp [hg_len]; omega) = g[0]'(by simp [hg_len]; omega) := by
        simp [hrot]
      rw [List.getElem_rotate] at hget
      simp only [zero_add, hg_len] at hget
      have hmod0 : t % (2 * m) = 0 := by
        cases hj : t % (2 * m) with
        | zero => rfl
        | succ j' =>
          have hjlt : j' + 1 < 2 * m := hj ▸ Nat.mod_lt t (by omega)
          simp only [hj] at hget
          have hval0 : g[0]'(by simp [hg_len]; omega) = d := rfl
          have hvalk : g[j' + 1]'(by simp [hg_len]; omega) = 0 := by
            simp [g]
          omega
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod0
    have h2dvd : 2 ∣ t := by
      have := h2m 1 le_rfl (by omega)
      simpa using this
    rcases h2dvd with ⟨q, rfl⟩
    apply mul_dvd_mul_left 2
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) (h2m m hm.1 hm.2)
  · intro hdvd w hw_len
    have hne : E w ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      rw [E_length] at hlen
      simp at hlen
    obtain ⟨g, hg⟩ := exists_fromGaps_of_getLastD hne (E_getLastD w)
    have hlen_sum : g.sum + g.length = k + 2 := by
      rw [← fromGaps_length, hg, E_length, hw_len]
    have hlen_even : Even g.length := by
      rw [← fromGaps_count_true, hg]; exact E_count_even w
    have hlen_pos : 0 < g.length := by
      rcases g with _ | ⟨r, rs⟩
      · simp [fromGaps] at hg; exact absurd hg hne
      · simp
    apply E_injective
    rw [E_roundPos_iter hg.symm t, ← hg]
    congr 1
    by_cases hall : g.length = k + 2
    · have hsum0 : g.sum = 0 := by omega
      have hall0 : ∀ x ∈ g, x = 0 := by
        intro x hx
        have := List.le_sum_of_mem hx
        omega
      have hrep : g = List.replicate g.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
      rw [hrep, List.rotate_replicate]
    · rcases hlen_even with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have hm2 : m ≤ (k + 1) / 2 := by omega
      have hm_dvd : m ∣ Nat.lcmUpto ((k + 1) / 2) := by
        unfold Nat.lcmUpto
        exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)
      have hglen_dvd : g.length ∣ t := by
        have h1 : g.length = 2 * m := by omega
        rw [h1]
        exact (mul_dvd_mul_left 2 hm_dvd).trans hdvd
      rcases hglen_dvd with ⟨c, rfl⟩
      exact rotate_mul_length g c

/-! ### Part 2: Elementary Chebyshev-type upper bound `Nat.lcmUpto (6^r) ^ 5 ≤ 432 ^ (6^r)` -/

private def multinom6 (m : ℕ) : ℕ :=
  (6 * m).factorial / ((3 * m).factorial * (2 * m).factorial * m.factorial)

private lemma multinom6_eq_choose (m : ℕ) :
    multinom6 m = (6 * m).choose (3 * m) * (3 * m).choose m := by
  have h1 : (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial = (6 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    rwa [show 6 * m - 3 * m = 3 * m by omega] at this
  have h2 : (3 * m).choose m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rwa [show 3 * m - m = 2 * m by omega] at this
  have hmul : ((3 * m).factorial * (2 * m).factorial * m.factorial) *
      ((6 * m).choose (3 * m) * (3 * m).choose m) = (6 * m).factorial := by
    calc ((3 * m).factorial * (2 * m).factorial * m.factorial) *
            ((6 * m).choose (3 * m) * (3 * m).choose m)
        = (6 * m).choose (3 * m) * (3 * m).factorial *
            ((3 * m).choose m * m.factorial * (2 * m).factorial) := by ring
      _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h2]
      _ = (6 * m).factorial := h1
  unfold multinom6
  rw [← hmul, Nat.mul_div_cancel_left _ (by positivity)]

private lemma multinom6_mul_denom (m : ℕ) :
    ((3 * m).factorial * (2 * m).factorial * m.factorial) * multinom6 m = (6 * m).factorial := by
  have h1 : (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial = (6 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    rwa [show 6 * m - 3 * m = 3 * m by omega] at this
  have h2 : (3 * m).choose m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rwa [show 3 * m - m = 2 * m by omega] at this
  rw [multinom6_eq_choose]
  calc ((3 * m).factorial * (2 * m).factorial * m.factorial) *
          ((6 * m).choose (3 * m) * (3 * m).choose m)
      = (6 * m).choose (3 * m) * (3 * m).factorial *
          ((3 * m).choose m * m.factorial * (2 * m).factorial) := by ring
    _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h2]
    _ = (6 * m).factorial := h1

private lemma multinom6_le (m : ℕ) : multinom6 m ≤ 432 ^ m := by
  have hch1 : (6 * m).choose (3 * m) ≤ 64 ^ m := by
    have hsum : (6 * m).choose (3 * m) ≤ ∑ k ∈ Finset.range (6 * m + 1), (6 * m).choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at hsum
    have hpow : 2 ^ (6 * m) = 64 ^ m := by rw [pow_mul]; norm_num
    omega
  have hch2 : (3 * m).choose m * 4 ^ m ≤ 27 ^ m := by
    have hadd := add_pow (1 : ℕ) 2 (3 * m)
    simp only [Nat.cast_id] at hadd
    have hterm : 1 ^ m * 2 ^ (3 * m - m) * (3 * m).choose m ≤
        ∑ k ∈ Finset.range (3 * m + 1), 1 ^ k * 2 ^ (3 * m - k) * (3 * m).choose k :=
      Finset.single_le_sum (f := fun k => 1 ^ k * 2 ^ (3 * m - k) * (3 * m).choose k)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (show m < 3 * m + 1 by omega))
    rw [← hadd, one_pow, one_mul, show 3 * m - m = 2 * m by omega] at hterm
    have h2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    have h3 : (1 + 2) ^ (3 * m) = 27 ^ m := by rw [show 1 + 2 = 3 by norm_num, pow_mul]; norm_num
    rw [h2, h3, mul_comm] at hterm
    exact hterm
  have hmul : multinom6 m * 4 ^ m ≤ 432 ^ m * 4 ^ m := by
    rw [multinom6_eq_choose]
    calc (6 * m).choose (3 * m) * (3 * m).choose m * 4 ^ m
        = (6 * m).choose (3 * m) * ((3 * m).choose m * 4 ^ m) := by ring
      _ ≤ 64 ^ m * 27 ^ m := Nat.mul_le_mul hch1 hch2
      _ = 432 ^ m * 4 ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma floor_strict_six {m q : ℕ} (hq1 : m < q) (hq2 : q ≤ 6 * m) :
    3 * m / q + 2 * m / q + m / q + 1 ≤ 6 * m / q := by
  have hq_pos : 0 < q := by omega
  have hm0 : m / q = 0 := Nat.div_eq_of_lt hq1
  have h3_le : 3 * m / q ≤ 2 := by
    by_contra hge
    have : 3 ≤ 3 * m / q := by omega
    have := (Nat.le_div_iff_mul_le hq_pos).mp this
    omega
  have h2_le : 2 * m / q ≤ 1 := by
    by_contra hge
    have : 2 ≤ 2 * m / q := by omega
    have := (Nat.le_div_iff_mul_le hq_pos).mp this
    omega
  by_cases h4 : 4 * q ≤ 6 * m
  · have : 4 ≤ 6 * m / q := (Nat.le_div_iff_mul_le hq_pos).mpr h4
    omega
  · by_cases h3 : 3 * q ≤ 6 * m
    · have h6 : 3 ≤ 6 * m / q := (Nat.le_div_iff_mul_le hq_pos).mpr h3
      have h3v : 3 * m / q ≤ 1 := by
        by_contra hge
        have : 2 ≤ 3 * m / q := by omega
        have := (Nat.le_div_iff_mul_le hq_pos).mp this
        omega
      omega
    · by_cases h2 : 2 * q ≤ 6 * m
      · have h6 : 2 ≤ 6 * m / q := (Nat.le_div_iff_mul_le hq_pos).mpr h2
        have h3v : 3 * m / q ≤ 1 := by
          by_contra hge
          have : 2 ≤ 3 * m / q := by omega
          have := (Nat.le_div_iff_mul_le hq_pos).mp this
          omega
        have h2v : 2 * m / q = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · have h6 : 1 ≤ 6 * m / q := Nat.div_pos hq2 hq_pos
        have h3v : 3 * m / q = 0 := Nat.div_eq_of_lt (by omega)
        have h2v : 2 * m / q = 0 := Nat.div_eq_of_lt (by omega)
        omega

private lemma lcmUpto_six_mul_dvd (m : ℕ) (hm : 1 ≤ m) :
    Nat.lcmUpto (6 * m) ∣ Nat.lcmUpto m * multinom6 m := by
  have hM_pos : 0 < multinom6 m := by
    have hmul := multinom6_mul_denom m
    have hfac : 0 < (6 * m).factorial := Nat.factorial_pos (6 * m)
    by_contra h0
    have : multinom6 m = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  rw [← hprod]
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      Nat.Coprime (p ^ k.factorization p) (q ^ k.factorization q)) →
      (∀ p ∈ s, p ^ k.factorization p ∣ (Finset.Icc 1 m).lcm id * multinom6 m) →
      (∏ p ∈ s, p ^ k.factorization p) ∣ (Finset.Icc 1 m).lcm id * multinom6 m := by
    intro s hcop hdvd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have h1 := hdvd p (Finset.mem_insert_self p s)
      have h2 := ih (fun q hq r hr hqr => hcop q (Finset.mem_insert_of_mem hq) r
        (Finset.mem_insert_of_mem hr) hqr) (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
      have hc : Nat.Coprime (p ^ k.factorization p) (∏ q ∈ s, q ^ k.factorization q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact hcop p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq)
          (fun h => hp (h ▸ hq))
      exact hc.mul_dvd_of_dvd_of_dvd h1 h2
  apply hprod_dvd
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    set e := k.factorization p
    have he1 : 1 ≤ e :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega : k ≠ 0)).mp
        (Nat.dvd_of_mem_primeFactors hp)
    have hpe_le : p ^ e ≤ 6 * m :=
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)).trans hk.2
    by_cases hle : p ^ e ≤ m
    · apply dvd_mul_of_dvd_left
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.one_le_pow e p hp_prime.pos, hle⟩)
    · set a := Nat.log p m
      have hpa_le : p ^ a ≤ m := Nat.pow_log_le_self p (by omega)
      have ha_lt : a < e := by
        by_contra hge
        have : p ^ e ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos (by omega)
        exact hle (this.trans hpa_le)
      have hpa_dvd : p ^ a ∣ (Finset.Icc 1 m).lcm id :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.one_le_pow a p hp_prime.pos, hpa_le⟩)
      have hpe_sub : p ^ (e - a) ∣ multinom6 m := by
        rw [padicValNat_dvd_iff_le (Nat.ne_of_gt hM_pos)]
        have hvm : padicValNat p ((3 * m).factorial * (2 * m).factorial * m.factorial) +
            padicValNat p (multinom6 m) = padicValNat p (6 * m).factorial := by
          rw [← padicValNat.mul (by positivity) (Nat.ne_of_gt hM_pos), multinom6_mul_denom]
        have hvd : padicValNat p ((3 * m).factorial * (2 * m).factorial * m.factorial) =
            padicValNat p (3 * m).factorial + padicValNat p (2 * m).factorial +
            padicValNat p m.factorial := by
          rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero m),
            padicValNat.mul (Nat.factorial_ne_zero (3 * m)) (Nat.factorial_ne_zero (2 * m))]
        set b := 6 * m + e + 2
        have hlog : ∀ x : ℕ, x ≤ 6 * m → Nat.log p x < b := by
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0; simp [b]
          · exact Nat.log_lt_of_lt_pow hx0
              (lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_prime.one_lt).le)
        have h6 := padicValNat_factorial (p := p) (hlog (6 * m) le_rfl)
        have h3 := padicValNat_factorial (p := p) (hlog (3 * m) (by omega))
        have h2 := padicValNat_factorial (p := p) (hlog (2 * m) (by omega))
        have h1 := padicValNat_factorial (p := p) (hlog m (by omega))
        have hterm : ∀ r ∈ Finset.Ico 1 b,
            (if a < r ∧ r ≤ e then 1 else 0) +
              (3 * m / p ^ r + 2 * m / p ^ r + m / p ^ r) ≤ 6 * m / p ^ r := by
          intro r hr
          rw [Finset.mem_Ico] at hr
          have hpr_pos : 0 < p ^ r := Nat.pow_pos hp_prime.pos
          split_ifs with hcond
          · have hpr_gt : m < p ^ r := Nat.lt_pow_of_log_lt hp_prime.one_lt hcond.1
            have hpr_le : p ^ r ≤ 6 * m := (Nat.pow_le_pow_right hp_prime.pos hcond.2).trans hpe_le
            have := floor_strict_six hpr_gt hpr_le
            omega
          · have hbase : 3 * m / p ^ r + 2 * m / p ^ r + m / p ^ r ≤ 6 * m / p ^ r := by
              apply (Nat.le_div_iff_mul_le hpr_pos).mpr
              have h3' := Nat.div_mul_le_self (3 * m) (p ^ r)
              have h2' := Nat.div_mul_le_self (2 * m) (p ^ r)
              have h1' := Nat.div_mul_le_self m (p ^ r)
              linarith
            omega
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← h6, ← h3, ← h2, ← h1] at hsum
        have hones : ∑ r ∈ Finset.Ico 1 b, (if a < r ∧ r ≤ e then 1 else 0) = e - a := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul, mul_one]
          have hfilt : (Finset.Ico 1 b).filter (fun r => a < r ∧ r ≤ e) =
              Finset.Ico (a + 1) (e + 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]; omega
        omega
      have hpow_eq : p ^ e = p ^ a * p ^ (e - a) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_eq]
      exact mul_dvd_mul hpa_dvd hpe_sub

private lemma lcmUpto_pos (n : ℕ) : 0 < Nat.lcmUpto n := by
  by_contra h0
  have hzero : (Finset.Icc 1 n).lcm id = 0 := by
    unfold Nat.lcmUpto at h0; omega
  rcases Finset.lcm_eq_zero_iff.mp hzero with ⟨x, hx, hx0⟩
  rw [Finset.mem_Icc] at hx
  dsimp at hx0
  omega

private lemma lcmUpto_six_pow_bound (r : ℕ) :
    (Nat.lcmUpto (6 ^ r)) ^ 5 ≤ 432 ^ (6 ^ r) := by
  induction r with
  | zero =>
    have : Nat.lcmUpto 1 = 1 := by decide
    simp [this]
  | succ r ih =>
    have h6r_pos : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
    have hpos : 0 < Nat.lcmUpto (6 ^ r) * multinom6 (6 ^ r) := by
      have hl : 0 < Nat.lcmUpto (6 ^ r) := lcmUpto_pos (6 ^ r)
      have hM : 0 < multinom6 (6 ^ r) := by
        have hmul := multinom6_mul_denom (6 ^ r)
        have hfac := Nat.factorial_pos (6 * 6 ^ r)
        by_contra h0
        have : multinom6 (6 ^ r) = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      exact Nat.mul_pos hl hM
    have hdvd : Nat.lcmUpto (6 ^ (r + 1)) ∣ Nat.lcmUpto (6 ^ r) * multinom6 (6 ^ r) := by
      rw [pow_succ']
      exact lcmUpto_six_mul_dvd (6 ^ r) h6r_pos
    have hle1 : Nat.lcmUpto (6 ^ (r + 1)) ≤ Nat.lcmUpto (6 ^ r) * 432 ^ (6 ^ r) :=
      (Nat.le_of_dvd hpos hdvd).trans (Nat.mul_le_mul_left _ (multinom6_le (6 ^ r)))
    calc (Nat.lcmUpto (6 ^ (r + 1))) ^ 5
        ≤ (Nat.lcmUpto (6 ^ r) * 432 ^ (6 ^ r)) ^ 5 := Nat.pow_le_pow_left hle1 5
      _ = (Nat.lcmUpto (6 ^ r)) ^ 5 * (432 ^ (6 ^ r)) ^ 5 := mul_pow _ _ 5
      _ ≤ 432 ^ (6 ^ r) * (432 ^ (6 ^ r)) ^ 5 := Nat.mul_le_mul_right _ ih
      _ = 432 ^ (6 ^ (r + 1)) := by rw [← pow_mul, ← pow_add, pow_succ']; ring_nf

private lemma exists_lt_two_pow (M : ℕ) :
    ∃ k ≥ M, ∃ t : ℕ, 0 < t ∧ t < 2 ^ k ∧ restores k t := by
  let r := M + 1
  let k := 2 * 6 ^ r
  let t := 2 * Nat.lcmUpto (6 ^ r)
  have hk_ge : M ≤ k := by
    have : r < 6 ^ r := Nat.lt_pow_self (by omega : 1 < 6)
    omega
  have hk_pos : 0 < k := by positivity
  have hdiv : (k + 1) / 2 = 6 ^ r := by omega
  have ht_pos : 0 < t := by
    have hl := lcmUpto_pos (6 ^ r)
    omega
  have ht_lt : t < 2 ^ k := by
    have h5 : t ^ 5 < (2 ^ k) ^ 5 := by
      have h6r : 6 ≤ 6 ^ r := by
        calc 6 = 6 ^ 1 := (pow_one 6).symm
          _ ≤ 6 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have h32 : 32 ≤ 2 ^ (6 ^ r) := by
        calc 32 ≤ 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (6 ^ r) := Nat.pow_le_pow_right (by omega) h6r
      calc t ^ 5
          = 32 * (Nat.lcmUpto (6 ^ r)) ^ 5 := by dsimp [t]; ring
        _ ≤ 32 * 432 ^ (6 ^ r) := Nat.mul_le_mul_left 32 (lcmUpto_six_pow_bound r)
        _ ≤ 2 ^ (6 ^ r) * 432 ^ (6 ^ r) := Nat.mul_le_mul_right _ h32
        _ = 864 ^ (6 ^ r) := by rw [← mul_pow]; norm_num
        _ < 1024 ^ (6 ^ r) := Nat.pow_lt_pow_left (by norm_num) (by positivity)
        _ = (2 ^ k) ^ 5 := by
            dsimp [k]
            rw [← pow_mul, show 2 * 6 ^ r * 5 = 10 * 6 ^ r by ring, pow_mul]
            norm_num
    by_contra hge
    have : (2 ^ k) ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have hrest : restores k t := by
    rw [restores_iff k t hk_pos, hdiv]
  exact ⟨k, hk_ge, t, ht_pos, ht_lt, hrest⟩

end OMA.P_oeis_a289386

theorem OMA.solution : type_of% @OMA.S_oeis_a289386.main :=
  ⟨OMA.P_oeis_a289386.restores_iff, OMA.P_oeis_a289386.exists_lt_two_pow⟩
