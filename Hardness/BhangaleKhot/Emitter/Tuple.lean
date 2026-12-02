import Hardness.BhangaleKhot.Emitter.Class
import Mathlib.Data.Finset.Sort

/-!
# Tuple indices are the sorted legitimate tuples

A valid tuple index `t` is the base-`m` numeral of the increasing enumeration of `Uof t`
(`eqF_eq_orderEmbOfFin`), so it is determined by `Uof t` (`eq_of_Uof_eq`), and every legitimate
`k`-tuple has one (`validT_tOf`, `Uof_tOf`).  The same digit arithmetic (`digEnc`, `eq_of_digits`)
handles restriction codes in base `4`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

/-! ## Digits -/

/-- The base-`b` numeral with digits `d 0, d 1, …, d (k-1)`. -/
def digEnc (b : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d 0 + b * digEnc b (fun j => d (j + 1)) k

theorem digEnc_lt {b : ℕ} (hb : 0 < b) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ j < k, d j < b) → digEnc b d k < b ^ k
  | 0, d, _ => by simp [digEnc]
  | k + 1, d, h => by
    have ih := digEnc_lt hb k (fun j => d (j + 1)) (fun j hj => h (j + 1) (by omega))
    have h0 := h 0 (by omega)
    simp only [digEnc, pow_succ]
    have : digEnc b (fun j => d (j + 1)) k + 1 ≤ b ^ k := ih
    nlinarith

theorem digEnc_digit {b : ℕ} (hb : 0 < b) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ j < k, d j < b) → ∀ j < k, digEnc b d k / b ^ j % b = d j
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, d, h, j, hj => by
    simp only [digEnc]
    have h0 := h 0 (by omega)
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0,
        zero_add]
      exact digEnc_digit hb k (fun j => d (j + 1)) (fun j hj => h (j + 1) (by omega)) j (by omega)

/-- **A number below `b^k` is determined by its `k` digits.** -/
theorem eq_of_digits {b : ℕ} (hb : 0 < b) :
    ∀ (k t t' : ℕ), t < b ^ k → t' < b ^ k → (∀ j < k, t / b ^ j % b = t' / b ^ j % b) → t = t'
  | 0, t, t', ht, ht', _ => by simp at ht ht'; omega
  | k + 1, t, t', ht, ht', h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : t / b = t' / b := by
      refine eq_of_digits hb k _ _ ?_ ?_ fun j hj => ?_
      · rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact ht
      · rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact ht'
      · have := h (j + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod t b, ← Nat.div_add_mod t' b, hq, h0]

/-! ## Tuple indices -/

variable {I : BundledThreeLin} {k : ℕ} (hk : 0 < k)

theorem eqF_strictMono {t : ℕ} (ht : validT I k t = true) :
    StrictMono fun j : Fin k => eqF (m_pos_of_validT hk ht) t (j : ℕ) := by
  intro j j' hjj
  exact eqOf_strictMono ht hjj j'.2

theorem eqF_eq_orderEmbOfFin {t : ℕ} (ht : validT I k t = true) (j : Fin k) :
    eqF (m_pos_of_validT hk ht) t (j : ℕ) = (Uof hk ht).orderEmbOfFin (card_Uof hk ht) j := by
  have := Finset.orderEmbOfFin_unique (card_Uof hk ht)
    (f := fun j : Fin k => eqF (m_pos_of_validT hk ht) t (j : ℕ))
    (fun j => (mem_Uof hk ht).2 ⟨j, j.2, rfl⟩) (eqF_strictMono hk ht)
  exact congrFun this j

/-- **A valid tuple index is determined by its set of equations.** -/
theorem eq_of_Uof_eq {t t' : ℕ} (ht : validT I k t = true) (ht' : validT I k t' = true)
    (h : Uof hk ht = Uof hk ht') : t = t' := by
  have hm := m_pos_of_validT hk ht
  refine eq_of_digits hm k t t' (validT_spec ht).1 (validT_spec ht').1 fun j hj => ?_
  have h1 := eqF_eq_orderEmbOfFin hk ht ⟨j, hj⟩
  have h2 := eqF_eq_orderEmbOfFin hk ht' ⟨j, hj⟩
  have h3 : (Uof hk ht).orderEmbOfFin (card_Uof hk ht) ⟨j, hj⟩
      = (Uof hk ht').orderEmbOfFin (card_Uof hk ht') ⟨j, hj⟩ := by
    have key : ∀ {s s' : Finset (Fin I.m)} (_hs : s = s') (h1 : s.card = k) (h2 : s'.card = k),
        s.orderEmbOfFin h1 ⟨j, hj⟩ = s'.orderEmbOfFin h2 ⟨j, hj⟩ := by
      intro s s' hs h1 h2
      subst hs
      rfl
    exact key h _ _
  have := congrArg Fin.val (h1.trans (h3.trans h2.symm))
  exact this

/-! ## Every legitimate tuple has an index -/

/-- The index of a `k`-element set of equations: the base-`m` numeral whose digits are its
equations in increasing order. -/
def tOf (U : Finset (Fin I.m)) (hU : U.card = k) : ℕ :=
  digEnc I.m (fun j => if h : j < k then (U.orderEmbOfFin hU ⟨j, h⟩ : ℕ) else 0) k

include hk

theorem m_pos_of_card {U : Finset (Fin I.m)} (hU : U.card = k) : 0 < I.m := by
  obtain ⟨e, -⟩ := Finset.card_pos.1 (hU ▸ hk : 0 < U.card)
  exact lt_of_le_of_lt (Nat.zero_le _) e.2

theorem eqOf_tOf {U : Finset (Fin I.m)} (hU : U.card = k) {j : ℕ} (hj : j < k) :
    eqOf I (tOf U hU) j = (U.orderEmbOfFin hU ⟨j, hj⟩ : ℕ) := by
  unfold eqOf tOf
  rw [digEnc_digit (m_pos_of_card hk hU) k _ (fun j hj => by simp [hj]) j hj, dif_pos hj]

theorem tOf_lt {U : Finset (Fin I.m)} (hU : U.card = k) : tOf U hU < I.m ^ k :=
  digEnc_lt (m_pos_of_card hk hU) k _ fun j hj => by simp [hj]

theorem validT_tOf {U : Finset (Fin I.m)} (hU : U ∈ legitTuples I.inst k) :
    validT I k (tOf U (mem_legitTuples.1 hU).1) = true := by
  classical
  obtain ⟨hcard, hleg, hlegB⟩ := mem_legitTuples.1 hU
  set t := tOf U hcard
  have hm := m_pos_of_card hk hcard
  -- the `j`-th equation
  have heq : ∀ j (hj : j < k), eqF hm t j = U.orderEmbOfFin hcard ⟨j, hj⟩ := fun j hj =>
    Fin.ext (eqOf_tOf hk hcard hj)
  have hmemU : ∀ j (hj : j < k), eqF hm t j ∈ U := fun j hj => by
    rw [heq j hj]; exact Finset.orderEmbOfFin_mem _ _ _
  -- slot variables are variables of their equation
  have hslot : ∀ s, slotVar I t s ∈ varsN I (eqF hm t (s / 3)) := fun s =>
    varOf_mem _ (Nat.mod_lt _ (by norm_num))
  unfold validT
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨tOf_lt hk hcard, ?_⟩, ?_⟩, ?_⟩
  · -- increasing
    unfold incr
    rw [List.all_eq_true]
    intro j hj
    have hj := List.mem_range.1 hj
    simp only [decide_eq_true_eq]
    rw [eqOf_tOf hk hcard (by omega), eqOf_tOf hk hcard (by omega)]
    exact (U.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
  · -- distinct
    unfold distinctV
    rw [List.all_eq_true]
    intro s hs
    rw [List.all_eq_true]
    intro s' hs'
    have hs := List.mem_range.1 hs
    have hs' := List.mem_range.1 hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq]
    by_cases hss : s = s'
    · exact Or.inl hss
    right
    intro hv
    by_cases hb : s / 3 = s' / 3
    · apply hss
      have := varOf_injective (eqF hm t (s / 3)) (Nat.mod_lt s (by norm_num))
        (Nat.mod_lt s' (by norm_num)) (by unfold slotVar at hv; rw [hb] at hv ⊢; exact hv)
      omega
    · have hne : eqF hm t (s / 3) ≠ eqF hm t (s' / 3) := by
        intro h
        apply hb
        rw [heq _ (by omega), heq _ (by omega)] at h
        have := (U.orderEmbOfFin hcard).injective h
        simpa using this
      have hd := hleg _ (hmemU _ (by omega)) _ (hmemU _ (by omega)) hne
      have h1 := hslot s
      have h2 := hslot s'
      rw [hv] at h1
      have hlt := lt_of_mem_varsN h2
      have hm1 := (mem_varsN_iff (i := ⟨slotVar I t s', hlt⟩)).1 h1
      have hm2 := (mem_varsN_iff (i := ⟨slotVar I t s', hlt⟩)).1 h2
      exact Finset.disjoint_left.1 hd hm1 hm2
  · -- `LegitB`
    unfold legitBV
    rw [List.all_eq_true]
    intro s hs
    rw [List.all_eq_true]
    intro s' hs'
    have hs := List.mem_range.1 hs
    have hs' := List.mem_range.1 hs'
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    by_cases hb : s / 3 = s' / 3
    · exact Or.inl hb
    right
    intro f hf
    have hf := List.mem_range.1 hf
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_contra hcon
    simp only [not_or, Bool.not_eq_false] at hcon
    have hne : eqF hm t (s / 3) ≠ eqF hm t (s' / 3) := by
      intro h
      apply hb
      rw [heq _ (by omega), heq _ (by omega)] at h
      have := (U.orderEmbOfFin hcard).injective h
      simpa using this
    have hl1 := lt_of_mem_varsN (hslot s)
    have hl2 := lt_of_mem_varsN (hslot s')
    refine hlegB _ (hmemU _ (by omega)) _ (hmemU _ (by omega)) hne ⟨_, hl1⟩
      (mem_varsN_iff.1 (hslot s)) ⟨_, hl2⟩ (mem_varsN_iff.1 (hslot s')) ⟨f, hf⟩ ?_ ?_
    · exact mem_varsN_iff.1 ((bitV_eq_true_iff (e := ⟨f, hf⟩)).1 hcon.1)
    · exact mem_varsN_iff.1 ((bitV_eq_true_iff (e := ⟨f, hf⟩)).1 hcon.2)

theorem Uof_tOf {U : Finset (Fin I.m)} (hU : U ∈ legitTuples I.inst k) :
    Uof hk (validT_tOf hk hU) = U := by
  ext e
  rw [mem_Uof]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have : eqF (m_pos_of_validT hk (validT_tOf hk hU)) (tOf U (mem_legitTuples.1 hU).1) j
        = U.orderEmbOfFin (mem_legitTuples.1 hU).1 ⟨j, hj⟩ :=
      Fin.ext (eqOf_tOf hk _ hj)
    rw [this]
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro he
    have hr : e ∈ Set.range (U.orderEmbOfFin (mem_legitTuples.1 hU).1) := by
      rw [Finset.range_orderEmbOfFin]; exact he
    obtain ⟨j, rfl⟩ := hr
    exact ⟨j, j.2, Fin.ext (eqOf_tOf hk _ j.2)⟩

end Hardness.BhangaleKhot.Poly.FE
