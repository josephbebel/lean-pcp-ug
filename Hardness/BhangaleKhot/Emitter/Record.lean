import Hardness.BhangaleKhot.Emitter.Search
import UniqueGames.DKKMS.Reduction.Vertices

/-!
# Reading a tuple index back as a legitimate tuple

For a tuple index `t` with `validT I k t`, this file builds the global objects the folded game is
made of and relates them to the local model:

* `Uof I k t`, the set of its equations — a legitimate `k`-tuple (`Uof_mem_legitTuples`);
* `μ I k t ht : Fin (3k) → Fin n`, its slot variables, injective with range the variables of
  `Uof` (`μ_injective`, `mem_range_μ`);
* `emb (μ …)` sends the local equation indicators to the equation vectors (`emb_blkVec`), the
  local equation space onto `H_U` (`map_emb_Hloc`) and everything into `X_U`
  (`map_emb_le_varSpace`).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

open scoped BigOperators
open Boolean

variable (I : BundledThreeLin)

/-! ## The variables of an equation -/

/-- The variables of `e`, as natural numbers. -/
def varsN (e : Fin I.m) : Finset ℕ := (I.inst.vars e).map Fin.valEmbedding

variable {I}

theorem bitV_eq_true_iff {e : Fin I.m} {i : ℕ} : bitV I e i = true ↔ i ∈ varsN I e := by
  unfold bitV varsN
  constructor
  · intro h
    split_ifs at h with hh
    · exact Finset.mem_map.2 ⟨⟨i, hh.2⟩, of_decide_eq_true h, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h
    rw [dif_pos ⟨e.2, x.2⟩]
    exact decide_eq_true hx

theorem card_varsN (e : Fin I.m) : (varsN I e).card = 3 := by
  rw [varsN, Finset.card_map, I.inst.card_vars e]

theorem lt_of_mem_varsN {e : Fin I.m} {i : ℕ} (h : i ∈ varsN I e) : i < I.n := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
  exact x.2

theorem mem_varsN_iff {e : Fin I.m} {i : Fin I.n} : (i : ℕ) ∈ varsN I e ↔ i ∈ I.inst.vars e := by
  unfold varsN
  constructor
  · intro h
    obtain ⟨x, hx, hxi⟩ := Finset.mem_map.1 h
    rwa [show x = i from Fin.ext hxi] at hx
  · intro h
    exact Finset.mem_map.2 ⟨i, h, rfl⟩

/-- **The three variables of an equation, in increasing order, and nothing else.** -/
theorem var_spec (e : Fin I.m) :
    var0 I e < var1 I e ∧ var1 I e < var2 I e ∧ var2 I e < I.n ∧
      ∀ i, i ∈ varsN I e ↔ (i = var0 I e ∨ i = var1 I e ∨ i = var2 I e) := by
  classical
  set S := varsN I e with hS
  have hcard : S.card = 3 := card_varsN e
  have hlt : ∀ i ∈ S, i < I.n := fun i hi => lt_of_mem_varsN hi
  have hbit : ∀ i, bitV I e i = true ↔ i ∈ S := fun i => bitV_eq_true_iff
  -- first variable
  have hex0 : ∃ i < I.n, bitV I e i = true := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    exact ⟨i, hlt i hi, (hbit i).2 hi⟩
  have h0lt : var0 I e < I.n := ffind_lt_of_exists hex0
  have h0mem : var0 I e ∈ S := (hbit _).1 (ffind_prop_of_exists hex0)
  have h0min : ∀ i ∈ S, var0 I e ≤ i := fun i hi => ffind_le_of (hlt i hi) ((hbit i).2 hi)
  -- second
  have hex1 : ∃ i < I.n, (bitV I e i && decide (var0 I e < i)) = true := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem h0mem]; omega : 0 < (S.erase (var0 I e)).card)
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.1 hi
    refine ⟨i, hlt i hiS, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(hbit i).2 hiS, lt_of_le_of_ne (h0min i hiS) (Ne.symm hne)⟩
  have h1lt : var1 I e < I.n := ffind_lt_of_exists hex1
  have h1p := ffind_prop_of_exists hex1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1p
  have h1mem : var1 I e ∈ S := (hbit _).1 h1p.1
  have h01 : var0 I e < var1 I e := h1p.2
  have h1min : ∀ i ∈ S, var0 I e < i → var1 I e ≤ i := fun i hi h =>
    ffind_le_of (hlt i hi) (by simp [(hbit i).2 hi, h])
  -- third
  have hex2 : ∃ i < I.n, (bitV I e i && decide (var1 I e < i)) = true := by
    have hsub : ({var0 I e, var1 I e} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0mem
      · exact h1mem
    have hc2 : ({var0 I e, var1 I e} : Finset ℕ).card = 2 :=
      Finset.card_pair (Nat.ne_of_lt h01)
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset hsub]; omega : 0 < (S \ {var0 I e, var1 I e}).card)
    obtain ⟨hiS, hni⟩ := Finset.mem_sdiff.1 hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    refine ⟨i, hlt i hiS, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(hbit i).2 hiS, ?_⟩
    have := h0min i hiS
    have := h1min i hiS (lt_of_le_of_ne (h0min i hiS) (Ne.symm hni.1))
    omega
  have h2lt : var2 I e < I.n := ffind_lt_of_exists hex2
  have h2p := ffind_prop_of_exists hex2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2p
  have h2mem : var2 I e ∈ S := (hbit _).1 h2p.1
  have h12 : var1 I e < var2 I e := h2p.2
  refine ⟨h01, h12, h2lt, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · by_contra hne
    simp only [not_or] at hne
    have hsub : ({var0 I e, var1 I e, var2 I e, i} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0mem
      · exact h1mem
      · exact h2mem
      · exact hi
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at hc
    omega
  · rintro (rfl | rfl | rfl)
    · exact h0mem
    · exact h1mem
    · exact h2mem

theorem varOf_mem (e : Fin I.m) {s : ℕ} (hs : s < 3) : varOf I e s ∈ varsN I e := by
  obtain ⟨-, -, -, h⟩ := var_spec e
  unfold varOf
  split_ifs
  · exact (h _).2 (Or.inl rfl)
  · exact (h _).2 (Or.inr (Or.inl rfl))
  · exact (h _).2 (Or.inr (Or.inr rfl))

theorem varOf_lt (e : Fin I.m) {s : ℕ} (hs : s < 3) : varOf I e s < I.n :=
  lt_of_mem_varsN (varOf_mem e hs)

theorem varOf_injective (e : Fin I.m) {s s' : ℕ} (hs : s < 3) (hs' : s' < 3)
    (h : varOf I e s = varOf I e s') : s = s' := by
  obtain ⟨h01, h12, -, -⟩ := var_spec e
  unfold varOf at h
  split_ifs at h <;> omega

theorem mem_varsN_iff_varOf (e : Fin I.m) (i : ℕ) :
    i ∈ varsN I e ↔ ∃ s < 3, varOf I e s = i := by
  obtain ⟨-, -, -, h⟩ := var_spec e
  rw [h]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by simp [varOf]⟩
    · exact ⟨1, by norm_num, by simp [varOf]⟩
    · exact ⟨2, by norm_num, by simp [varOf]⟩
  · rintro ⟨s, hs, rfl⟩
    unfold varOf
    split_ifs <;> simp

/-! ## Valid tuple indices -/

variable {k t : ℕ}

theorem validT_spec (ht : validT I k t = true) :
    t < I.m ^ k ∧ incr I k t = true ∧ distinctV I k t = true ∧ legitBV I k t = true := by
  unfold validT at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

theorem m_pos_of_validT (hk : 0 < k) (ht : validT I k t = true) : 0 < I.m := by
  have := (validT_spec ht).1
  rcases Nat.eq_zero_or_pos I.m with h | h
  · rw [h, zero_pow (by omega)] at this; omega
  · exact h

theorem eqOf_lt (hm : 0 < I.m) (j : ℕ) : eqOf I t j < I.m := Nat.mod_lt _ hm

/-- The `j`-th equation, as an index. -/
def eqF (hm : 0 < I.m) (t j : ℕ) : Fin I.m := ⟨eqOf I t j, eqOf_lt hm j⟩

theorem eqOf_strictMono (ht : validT I k t = true) {j j' : ℕ} (hj : j < j') (hj' : j' < k) :
    eqOf I t j < eqOf I t j' := by
  have hinc := (validT_spec ht).2.1
  unfold incr at hinc
  rw [List.all_eq_true] at hinc
  have step : ∀ i, i + 1 < k → eqOf I t i < eqOf I t (i + 1) := fun i hi => by
    have := hinc i (List.mem_range.2 (by omega))
    simpa using this
  induction j' with
  | zero => omega
  | succ j' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact (ih h (by omega)).trans (step j' hj')
    · rw [h]; exact step j' hj'

theorem eqOf_inj (ht : validT I k t = true) {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (h : eqOf I t j = eqOf I t j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (eqOf_strictMono ht hlt hj'))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (eqOf_strictMono ht hgt hj))

variable (hk : 0 < k) (ht : validT I k t = true)
include hk ht

theorem slotVar_lt (s : Fin (3 * k)) : slotVar I t s < I.n := by
  unfold slotVar
  exact varOf_lt (eqF (m_pos_of_validT hk ht) t (s / 3)) (Nat.mod_lt _ (by norm_num))

theorem slotVar_mem (s : ℕ) : slotVar I t s ∈ varsN I (eqF (m_pos_of_validT hk ht) t (s / 3)) :=
  varOf_mem _ (Nat.mod_lt _ (by norm_num))

/-- The slot variables of a valid tuple index are distinct. -/
theorem slotVar_inj {s s' : ℕ} (hs : s < 3 * k) (hs' : s' < 3 * k)
    (h : slotVar I t s = slotVar I t s') : s = s' := by
  have hd := (validT_spec ht).2.2.1
  unfold distinctV at hd
  rw [List.all_eq_true] at hd
  have := hd s (List.mem_range.2 hs)
  rw [List.all_eq_true] at this
  have := this s' (List.mem_range.2 hs')
  simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at this
  tauto

omit hk in
/-- `LegitB`, read off `legitBV`: for two slots of a valid tuple index in different equations, no
equation `f` of the instance contains both slot variables. -/
theorem legitBV_spec {s s' : ℕ} (hs : s < 3 * k) (hs' : s' < 3 * k) (hne : s / 3 ≠ s' / 3)
    {f : ℕ} (hf : f < I.m) :
    ¬ (bitV I f (slotVar I t s) = true ∧ bitV I f (slotVar I t s') = true) := by
  have hb := (validT_spec ht).2.2.2
  unfold legitBV at hb
  rw [List.all_eq_true] at hb
  have := hb s (List.mem_range.2 hs)
  rw [List.all_eq_true] at this
  have := this s' (List.mem_range.2 hs')
  simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, List.all_eq_true] at this
  have := this f (List.mem_range.2 hf)
  rintro ⟨h1, h2⟩
  rw [h1, h2] at this
  exact Bool.noConfusion this

/-- The slot variables, as variables. -/
def μ : Fin (3 * k) → Fin I.n := fun s => ⟨slotVar I t s, slotVar_lt hk ht s⟩

theorem μ_val (s : Fin (3 * k)) : (μ hk ht s : ℕ) = slotVar I t s := rfl

theorem μ_injective : Function.Injective (μ hk ht) := by
  intro s s' h
  exact Fin.ext (slotVar_inj hk ht s.2 s'.2 (congrArg Fin.val h))

/-- The set of equations of a tuple index. -/
def Uof : Finset (Fin I.m) :=
  (Finset.univ : Finset (Fin k)).image fun j : Fin k => eqF (m_pos_of_validT hk ht) t (j : ℕ)

theorem mem_Uof {e : Fin I.m} :
    e ∈ Uof hk ht ↔ ∃ j < k, eqF (m_pos_of_validT hk ht) t j = e := by
  unfold Uof
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

theorem card_Uof : (Uof hk ht).card = k := by
  unfold Uof
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j j' h
  exact Fin.ext (eqOf_inj ht j.2 j'.2 (congrArg Fin.val h))

/-- The variables of the `j`-th equation are the slot variables of block `j`. -/
theorem mem_vars_eqF {j : ℕ} (hj : j < k) (i : Fin I.n) :
    i ∈ I.inst.vars (eqF (m_pos_of_validT hk ht) t j) ↔ ∃ s : Fin (3 * k), (s : ℕ) / 3 = j ∧ μ hk ht s = i := by
  rw [← mem_varsN_iff, mem_varsN_iff_varOf]
  constructor
  · rintro ⟨s, hs, hsi⟩
    refine ⟨⟨3 * j + s, by omega⟩, by simp only; omega, Fin.ext ?_⟩
    rw [μ_val, slotVar]
    have h1 : (3 * j + s) / 3 = j := by omega
    have h2 : (3 * j + s) % 3 = s := by omega
    rw [h1, h2]
    exact hsi
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s : ℕ) % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [μ_val, slotVar, hs]
    rfl

theorem legit_Uof : I.inst.Legit (Uof hk ht) := by
  intro e he e' he' hne
  obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 he
  obtain ⟨j', hj', rfl⟩ := (mem_Uof hk ht).1 he'
  rw [Finset.disjoint_left]
  intro i hi hi'
  have hi := (mem_vars_eqF hk ht hj i).1 hi
  have hi' := (mem_vars_eqF hk ht hj' i).1 hi'
  obtain ⟨s, hs, rfl⟩ := hi
  obtain ⟨s', hs', hss'⟩ := hi'
  have := μ_injective hk ht hss'
  subst this
  apply hne
  have : j = j' := by omega
  subst this
  rfl

theorem legitB_Uof : I.inst.LegitB (Uof hk ht) := by
  intro e he e' he' hne x hx y hy f hxf hyf
  obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 he
  obtain ⟨j', hj', rfl⟩ := (mem_Uof hk ht).1 he'
  obtain ⟨s, hs, rfl⟩ := (mem_vars_eqF hk ht hj x).1 hx
  obtain ⟨s', hs', rfl⟩ := (mem_vars_eqF hk ht hj' y).1 hy
  have hjj : j ≠ j' := by
    rintro rfl
    exact hne rfl
  apply legitBV_spec ht s.2 s'.2 (by omega) f.2
  refine ⟨?_, ?_⟩
  · have : bitV I (f : ℕ) (μ hk ht s : ℕ) = true :=
      (bitV_eq_true_iff (e := f)).2 ((mem_varsN_iff).2 hxf)
    exact this
  · have : bitV I (f : ℕ) (μ hk ht s' : ℕ) = true :=
      (bitV_eq_true_iff (e := f)).2 ((mem_varsN_iff).2 hyf)
    exact this

theorem Uof_mem_legitTuples : Uof hk ht ∈ legitTuples I.inst k := by
  classical
  rw [mem_legitTuples]
  exact ⟨card_Uof hk ht, legit_Uof hk ht, legitB_Uof hk ht⟩

/-- The slot variables are exactly the variables of the tuple. -/
theorem mem_biUnion_iff_μ (i : Fin I.n) :
    i ∈ (Uof hk ht).biUnion I.inst.vars ↔ ∃ s, μ hk ht s = i := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hi⟩
    obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 he
    obtain ⟨s, -, hs⟩ := (mem_vars_eqF hk ht hj i).1 hi
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    have hj : (s : ℕ) / 3 < k := by have := s.2; omega
    refine ⟨eqF (m_pos_of_validT hk ht) t ((s : ℕ) / 3), (mem_Uof hk ht).2 ⟨_, hj, rfl⟩, ?_⟩
    exact (mem_vars_eqF hk ht hj _).2 ⟨s, rfl, rfl⟩

/-! ## The local model, embedded -/

theorem emb_blkVec {j : ℕ} (hj : j < k) :
    emb (μ hk ht) (blkVec k j) = I.inst.eqVec (eqF (m_pos_of_validT hk ht) t j) := by
  funext i
  rw [eqVec_apply]
  by_cases hi : i ∈ I.inst.vars (eqF (m_pos_of_validT hk ht) t j)
  · rw [if_pos hi]
    obtain ⟨s, hs, rfl⟩ := (mem_vars_eqF hk ht hj i).1 hi
    rw [emb_apply_self (μ_injective hk ht), blkVec, if_pos hs]
  · rw [if_neg hi, emb_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : μ hk ht s = i
    · have h2 : ¬ ((s : ℕ) / 3 = j) := fun h2 => hi ((mem_vars_eqF hk ht hj i).2 ⟨s, h2, h1⟩)
      rw [if_pos h1, blkVec, if_neg h2]
    · rw [if_neg h1]

theorem map_emb_Hloc : (Hloc k).map (emb (μ hk ht)) = I.inst.eqSpace (Uof hk ht) := by
  rw [Hloc, Submodule.map_span, eqSpace]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨eqF (m_pos_of_validT hk ht) t j, Finset.mem_coe.2 ((mem_Uof hk ht).2 ⟨j, j.2, rfl⟩),
      (emb_blkVec hk ht j.2).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_Uof hk ht).1 (Finset.mem_coe.1 he)
    exact ⟨blkVec k j, ⟨⟨j, hj⟩, rfl⟩, emb_blkVec hk ht hj⟩

theorem emb_mem_varSpace (x : Fin (3 * k) → F2) :
    emb (μ hk ht) x ∈ I.inst.varSpace (Uof hk ht) := by
  rw [varSpace_eq_coordSpace]
  intro i hi
  refine emb_apply_of_forall_ne x fun s hs => hi ?_
  rw [mem_biUnion_iff_μ]
  exact ⟨s, hs⟩

theorem map_emb_le_varSpace (W : Submodule F2 (Fin (3 * k) → F2)) :
    W.map (emb (μ hk ht)) ≤ I.inst.varSpace (Uof hk ht) := by
  rintro _ ⟨x, -, rfl⟩
  exact emb_mem_varSpace hk ht x

theorem finrank_map_emb (W : Submodule F2 (Fin (3 * k) → F2)) :
    Module.finrank F2 (W.map (emb (μ hk ht))) = Module.finrank F2 W :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (emb_injective (μ_injective hk ht)) W).symm

theorem map_emb_injective :
    Function.Injective (Submodule.map (emb (μ hk ht)) :
      Submodule F2 (Fin (3 * k) → F2) → Submodule F2 (Space (Fin I.n))) :=
  Submodule.map_injective_of_injective (emb_injective (μ_injective hk ht))

/-- Every vector of `X_U` is embedded. -/
theorem exists_emb_of_mem_varSpace {v : Space (Fin I.n)} (hv : v ∈ I.inst.varSpace (Uof hk ht)) :
    ∃ x, emb (μ hk ht) x = v := by
  refine ⟨fun s => v (μ hk ht s), funext fun i => ?_⟩
  by_cases hi : ∃ s, μ hk ht s = i
  · obtain ⟨s, rfl⟩ := hi
    rw [emb_apply_self (μ_injective hk ht)]
  · push Not at hi
    rw [emb_apply_of_forall_ne _ hi]
    rw [varSpace_eq_coordSpace] at hv
    refine (hv i fun h => ?_).symm
    obtain ⟨s, hs⟩ := (mem_biUnion_iff_μ hk ht i).1 h
    exact hi s hs

/-- Every subspace of `X_U` is embedded. -/
theorem exists_map_emb_eq {L : Submodule F2 (Space (Fin I.n))}
    (hL : L ≤ I.inst.varSpace (Uof hk ht)) :
    ∃ W : Submodule F2 (Fin (3 * k) → F2), W.map (emb (μ hk ht)) = L := by
  refine ⟨L.comap (emb (μ hk ht)), ?_⟩
  refine le_antisymm (Submodule.map_comap_le _ _) fun v hv => ?_
  obtain ⟨x, rfl⟩ := exists_emb_of_mem_varSpace hk ht (hL hv)
  exact ⟨x, hv, rfl⟩

/-! ## Kept variables -/

/-- The kept variables of a restriction code. -/
def Vset (r : ℕ) : Finset (Fin I.n) :=
  (Finset.univ.filter fun s : Fin (3 * k) => Vmask r s).image (μ hk ht)

theorem mem_Vset (r : ℕ) (i : Fin I.n) :
    i ∈ Vset hk ht r ↔ ∃ s : Fin (3 * k), Vmask r s ∧ μ hk ht s = i := by
  unfold Vset
  simp

theorem map_emb_XV_le (r : ℕ) :
    (XV k r).map (emb (μ hk ht)) ≤ coordSpace (Vset hk ht r) := by
  rintro _ ⟨x, hx, rfl⟩
  intro i hi
  rw [emb_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h
  · refine hx s fun hs => hi ?_
    rw [mem_Vset]
    exact ⟨s, hs, h⟩
  · rfl

end Hardness.BhangaleKhot.Poly.FE
