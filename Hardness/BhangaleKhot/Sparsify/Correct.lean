import Hardness.BhangaleKhot.Sparsify.Map

/-!
# Soundness of the post-processing ([AKS11] §4, Steps 2–3)

The post-processing theorem of [AKS11] (Austrin–Khot–Safra, Section 4) turns a weighted graph
into a bounded-degree unweighted one. Its soundness: for a binary instance `T` satisfying
`FracNo Γ ε κ` (fractional density and near-regularity) and parameters satisfying explicit
numerical conditions, with probability `≥ 2/3` over the coins the output graph has no
independent set of density `> 3β`.

* **One sample** (`Block`): the constraint is within a factor `1 ± 2⁻⁷` of `cw`, each copy within
  `1 ± 2⁻⁷` of uniform (`selC_prob_*`, `copy_prob_*`).  Hence a sample lands inside `S' × S'`
  with probability `≥ (1-2⁻⁷)³ · cFracEdge δ` (`δ_v` the fraction of copies of `v` in `S'`), the
  two copies coincide with probability `≤ (1+2⁻⁷)³ (1/R + κ)`, and a copy of `v` is hit with
  probability `≤ (1+2⁻⁷)² (margL v + margR v) / copies v`.
* **Step 2** (`prob_indep_le`, in `Hardness.BhangaleKhot.Sparsify.Sound`): union bound over the
  `C(N, s)` sets of size `s = ⌈βN⌉`.
* **Step 3** (`prob_many_bad_le`, in `Hardness.BhangaleKhot.Sparsify.Sound`): binomial tail per
  regular copy and Markov over copies; irregular vertices (`margL + margR > 4 vw`) carry `≤ κ/2`
  of the vertex weight.

This file proves the one-sample estimates; `Hardness.BhangaleKhot.Sparsify.Sound` assembles
Steps 2 and 3.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open Finset UniqueGames.DKKMS BhangaleKhot.Poly.Apps

variable (P : Params) {T : WeightedTupleInstance}

/-! ## Moduli are small against `2^bitsPer` -/

/-- `ε₀ = 2⁻⁷`, the sampling distortion. -/
def eps0 : ℝ := 1 / 128

theorem two_pow_bitsPer_ge (n : ℕ) (hn : n ≤ ctot T + nCopies P T) :
    128 * n < 2 ^ bitsPer P T := by
  unfold bitsPer
  have h := Nat.lt_two_pow_self (n := ctot T + nCopies P T)
  rw [pow_add]
  have : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [this]
  nlinarith

theorem ratio_le_eps0 {n : ℕ} (hn : n ≤ ctot T + nCopies P T) :
    (n : ℝ) / (2 ^ bitsPer P T : ℕ) ≤ eps0 := by
  have h := two_pow_bitsPer_ge P n hn
  have hpos : (0 : ℝ) < (2 ^ bitsPer P T : ℕ) := by positivity
  rw [div_le_iff₀ hpos, eps0]
  have : (128 * n : ℝ) < (2 ^ bitsPer P T : ℕ) := by exact_mod_cast h
  linarith

theorem copies_le (v : Fin T.nV) : copies P T v ≤ ctot T + nCopies P T := by
  have : copies P T v ≤ nCopies P T :=
    single_le_sum (f := fun v => copies P T v) (fun _ _ => Nat.zero_le _) (mem_univ v)
  omega

/-! ## One uniform number -/

theorem card_idx {α : Type*} [DecidableEq α] (l : List α) (c : α) :
    ((range l.length).filter fun y => l[y]? = some c).card = l.count c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, range_add_one', filter_insert, filter_map, List.count_cons]
    have hf : ((range l.length).filter ((fun y => (a :: l)[y]? = some c) ∘
        ⇑(⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ)))
        = (range l.length).filter fun y => l[y]? = some c := by
      congr 1
    rw [hf]
    by_cases h : a = c
    · subst h
      rw [if_pos (by simp), card_insert_of_notMem (by simp), card_map, ih]; simp
    · rw [if_neg (by simpa using h), card_map, ih]; simp [h]

/-- The residues selecting constraint `c`. -/
def selSet (T : WeightedTupleInstance) (c : Fin T.nC) : Finset ℕ :=
  (range (ctot T)).filter fun y => (units T)[y]? = some c

theorem card_selSet (c : Fin T.nC) : (selSet T c).card = T.cmult c := by
  unfold selSet
  rw [← length_units, card_idx, count_units]

theorem selC_eq_iff (x : ℕ) (c : Fin T.nC) : selC T x = c ↔ x % ctot T ∈ selSet T c := by
  unfold selC selSet
  have hlt : x % ctot T < (units T).length := by
    rw [length_units]; exact Nat.mod_lt _ (ctot_pos T)
  rw [mem_filter, mem_range, List.getElem?_eq_getElem hlt, Option.some_inj]
  constructor
  · intro h; exact ⟨Nat.mod_lt _ (ctot_pos T), h⟩
  · intro h; exact h.2

theorem cw_eq (c : Fin T.nC) : T.cw c = (T.cmult c : ℝ) / ctot T := rfl

theorem selC_prob_ge (c : Fin T.nC) :
    T.cw c * (1 - eps0) ≤ probU (fun x : Fin (2 ^ bitsPer P T) => selC T x.val = c) := by
  have h := probU_mod_mem_ge' (N := 2 ^ bitsPer P T) (ctot_pos T) (by positivity) (selSet T c)
    (fun r hr => (mem_range.1 (mem_filter.1 hr).1))
  rw [card_selSet] at h
  have hr := ratio_le_eps0 P (T := T) (n := ctot T) (by omega)
  have hcw : 0 ≤ T.cw c := T.cw_nonneg c
  calc T.cw c * (1 - eps0) ≤ T.cw c * (1 - (ctot T : ℝ) / (2 ^ bitsPer P T : ℕ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcw
    _ ≤ _ := by
        rw [cw_eq]
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (probU_congr fun x =>
          (selC_eq_iff x.val c).symm)))
        push_cast; ring

theorem selC_prob_le (c : Fin T.nC) :
    probU (fun x : Fin (2 ^ bitsPer P T) => selC T x.val = c) ≤ T.cw c * (1 + eps0) := by
  have h := probU_mod_mem_le' (N := 2 ^ bitsPer P T) (ctot_pos T) (by positivity) (selSet T c)
  rw [card_selSet] at h
  have hr := ratio_le_eps0 P (T := T) (n := ctot T) (by omega)
  have hcw : 0 ≤ T.cw c := T.cw_nonneg c
  calc _ = probU (fun x : Fin (2 ^ bitsPer P T) => x.val % ctot T ∈ selSet T c) :=
        probU_congr fun x => selC_eq_iff x.val c
    _ ≤ _ := h
    _ = T.cw c * (1 + (ctot T : ℝ) / (2 ^ bitsPer P T : ℕ)) := by rw [cw_eq]
    _ ≤ T.cw c * (1 + eps0) := mul_le_mul_of_nonneg_left (by linarith) hcw

theorem copy_prob_ge (v : Fin T.nV) (A : Finset ℕ) (hA : ∀ r ∈ A, r < copies P T v) :
    (A.card : ℝ) / copies P T v * (1 - eps0)
      ≤ probU (fun x : Fin (2 ^ bitsPer P T) => x.val % copies P T v ∈ A) := by
  have h := probU_mod_mem_ge' (N := 2 ^ bitsPer P T) (copies_pos P T v) (by positivity) A hA
  have hr := ratio_le_eps0 P (copies_le P v)
  have h0 : 0 ≤ (A.card : ℝ) / copies P T v := by positivity
  refine le_trans ?_ h
  push_cast at hr ⊢
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem copy_prob_le (v : Fin T.nV) (A : Finset ℕ) :
    probU (fun x : Fin (2 ^ bitsPer P T) => x.val % copies P T v ∈ A)
      ≤ (A.card : ℝ) / copies P T v * (1 + eps0) := by
  have h := probU_mod_mem_le' (N := 2 ^ bitsPer P T) (copies_pos P T v) (by positivity) A
  have hr := ratio_le_eps0 P (copies_le P v)
  have h0 : 0 ≤ (A.card : ℝ) / copies P T v := by positivity
  refine h.trans ?_
  push_cast at hr ⊢
  exact mul_le_mul_of_nonneg_left (by linarith) h0

/-! ## One block -/

theorem probU_block (Q0 Q1 Q2 : Fin (2 ^ bitsPer P T) → Prop) :
    probU (fun b : Block P T => Q0 (b 0) ∧ Q1 (b 1) ∧ Q2 (b 2))
      = probU Q0 * probU Q1 * probU Q2 := by
  classical
  have h := probU_pi (ι := Fin 3) (B := Fin (2 ^ bitsPer P T)) ![Q0, Q1, Q2]
  rw [Fin.prod_univ_three] at h
  refine (probU_congr fun b => ⟨fun ⟨h0, h1, h2⟩ i => ?_, fun h => ⟨h 0, h 1, h 2⟩⟩).trans
    (h.trans rfl)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Splitting an event along the selected constraint. -/
theorem probU_fiber {Ω ι : Type*} [Fintype Ω] [Fintype ι] (g : Ω → ι) (Φ : ι → Ω → Prop) :
    probU (fun ω => Φ (g ω) ω) = ∑ c, probU (fun ω => g ω = c ∧ Φ c ω) := by
  classical
  simp_rw [probU_eq]
  rw [← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  congr 2
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩

/-! ## One sample -/

/-- The copy indices of `v` lying in `S'`. -/
def aset (S' : Finset (Copy P T)) (v : Fin T.nV) : Finset ℕ :=
  (univ.filter fun i : Fin (copies P T v) => (⟨v, i⟩ : Copy P T) ∈ S').map Fin.valEmbedding

/-- The fraction of the copies of `v` lying in `S'`. -/
def frac (S' : Finset (Copy P T)) (v : Fin T.nV) : ℝ := ((aset P S' v).card : ℝ) / copies P T v

theorem aset_lt (S' : Finset (Copy P T)) (v : Fin T.nV) : ∀ r ∈ aset P S' v, r < copies P T v := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := mem_map.1 hr
  exact i.2

theorem mem_aset (S' : Finset (Copy P T)) (v : Fin T.nV) (i : Fin (copies P T v)) :
    i.val ∈ aset P S' v ↔ (⟨v, i⟩ : Copy P T) ∈ S' := by
  unfold aset
  rw [mem_map]
  constructor
  · rintro ⟨j, hj, hji⟩
    have : j = i := Fin.ext hji
    subst this
    exact (mem_filter.1 hj).2
  · intro h; exact ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

theorem frac_nonneg (S' : Finset (Copy P T)) (v : Fin T.nV) : 0 ≤ frac P S' v := by
  unfold frac; positivity

theorem frac_le_one (S' : Finset (Copy P T)) (v : Fin T.nV) : frac P S' v ≤ 1 := by
  unfold frac
  rw [div_le_one (by exact_mod_cast copies_pos P T v)]
  have : (aset P S' v).card ≤ copies P T v := by
    unfold aset; rw [card_map]
    exact (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

theorem eps0_nonneg : (0 : ℝ) ≤ eps0 := by norm_num [eps0]
theorem one_sub_eps0_nonneg : (0 : ℝ) ≤ 1 - eps0 := by norm_num [eps0]

variable (hk : T.k = 2)

/-- The first endpoint of the binary constraint `c`. -/
abbrev av (c : Fin T.nC) : Fin T.nV := T.vtx c (WeightedTupleInstance.slot0 hk)
/-- The second endpoint of the binary constraint `c`. -/
abbrev bv (c : Fin T.nC) : Fin T.nV := T.vtx c (WeightedTupleInstance.slot1 hk)

/-- **A sample lands inside `S' × S'` with probability `≥ (1-ε₀)³ cFracEdge (frac S')`.** -/
theorem prob_inside_ge (S' : Finset (Copy P T)) :
    (1 - eps0) ^ 3 * cFracEdge T hk (frac P S')
      ≤ probU (fun b : Block P T => (sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S') := by
  let Φ : Fin T.nC → Block P T → Prop := fun c b =>
    (b 1 : Fin _).val % copies P T (av hk c) ∈ aset P S' (av hk c) ∧
      (b 2 : Fin _).val % copies P T (bv hk c) ∈ aset P S' (bv hk c)
  have hev : ∀ b : Block P T, ((sample P hk b).1 ∈ S' ∧ (sample P hk b).2 ∈ S') ↔
      Φ (selC T (b 0).val) b := by
    intro b
    simp only [sample, Φ]
    rw [mem_aset P S' _ ⟨_, Nat.mod_lt _ (copies_pos _ _ _)⟩,
      mem_aset P S' _ ⟨_, Nat.mod_lt _ (copies_pos _ _ _)⟩]
  rw [probU_congr hev, probU_fiber (fun b : Block P T => selC T (b 0).val) Φ]
  unfold cFracEdge
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  have hblk := probU_block P (T := T) (fun x => selC T x.val = c)
    (fun x => x.val % copies P T (av hk c) ∈ aset P S' (av hk c))
    (fun x => x.val % copies P T (bv hk c) ∈ aset P S' (bv hk c))
  rw [show (fun b : Block P T => selC T (b 0) = c ∧
      ((b 1 : Fin _).val % copies P T (av hk c) ∈ aset P S' (av hk c) ∧
        (b 2 : Fin _).val % copies P T (bv hk c) ∈ aset P S' (bv hk c))) =
      fun b : Block P T => selC T (b 0).val = c ∧
        (b 1).val % copies P T (av hk c) ∈ aset P S' (av hk c) ∧
        (b 2).val % copies P T (bv hk c) ∈ aset P S' (bv hk c) from rfl, hblk]
  have h0 := selC_prob_ge P c
  have h1 := copy_prob_ge P (av hk c) (aset P S' (av hk c)) (aset_lt P S' _)
  have h2 := copy_prob_ge P (bv hk c) (aset P S' (bv hk c)) (aset_lt P S' _)
  have e := one_sub_eps0_nonneg
  have hc := T.cw_nonneg c
  have fa := frac_nonneg P S' (av hk c)
  have fb := frac_nonneg P S' (bv hk c)
  unfold frac at fa fb
  calc (1 - eps0) ^ 3 * (T.cw c * frac P S' (av hk c) * frac P S' (bv hk c))
      = (T.cw c * (1 - eps0)) * ((aset P S' (av hk c)).card / copies P T (av hk c) * (1 - eps0)) *
          ((aset P S' (bv hk c)).card / copies P T (bv hk c) * (1 - eps0)) := by
        unfold frac; ring
    _ ≤ _ := by
        apply mul_le_mul (mul_le_mul h0 h1 (by positivity) (probU_nonneg _)) h2 (by positivity)
        exact mul_nonneg (probU_nonneg _) (probU_nonneg _)

theorem probU_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : probU (fun _ : Ω => True) = 1 := by
  unfold probU
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_true]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **The two copies of a sample coincide with probability `≤ (1+ε₀)³ Σ_c [a=b] cw / copies`.** -/
theorem prob_same_le :
    probU (fun b : Block P T => (sample P hk b).1 = (sample P hk b).2)
      ≤ (1 + eps0) ^ 3 * ∑ c, if av hk c = bv hk c then T.cw c / copies P T (av hk c) else 0 := by
  let Φ : Fin T.nC → Block P T → Prop := fun c b =>
    av hk c = bv hk c ∧ ∃ i ∈ range (copies P T (av hk c)),
      (b 1 : Fin _).val % copies P T (av hk c) ∈ ({i} : Finset ℕ) ∧
        (b 2 : Fin _).val % copies P T (av hk c) ∈ ({i} : Finset ℕ)
  have hev : ∀ b : Block P T, (sample P hk b).1 = (sample P hk b).2 → Φ (selC T (b 0).val) b := by
    intro b h
    have h1 : av hk (selC T (b 0).val) = bv hk (selC T (b 0).val) := congrArg Sigma.fst h
    have h2 := congrArg (fun u : Copy P T => u.2.val) h
    simp only [sample] at h2
    refine ⟨h1, _, mem_range.2 (Nat.mod_lt _ (copies_pos P T _)), mem_singleton.2 rfl, ?_⟩
    rw [mem_singleton]
    calc (b 2).val % copies P T (av hk (selC T (b 0).val))
        = (b 2).val % copies P T (bv hk (selC T (b 0).val)) := by rw [h1]
      _ = _ := h2.symm
  refine (probU_mono hev).trans ?_
  rw [probU_fiber (fun b : Block P T => selC T (b 0).val) Φ, mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hab : av hk c = bv hk c
  · rw [if_pos hab]
    have hstep : probU (fun b : Block P T => selC T (b 0).val = c ∧ Φ c b) ≤
        ∑ i ∈ range (copies P T (av hk c)), probU (fun b : Block P T =>
          selC T (b 0).val = c ∧ (b 1).val % copies P T (av hk c) ∈ ({i} : Finset ℕ) ∧
            (b 2).val % copies P T (av hk c) ∈ ({i} : Finset ℕ)) := by
      refine (probU_mono fun b hb => ?_).trans (probU_union_le _ _)
      obtain ⟨h0, -, i, hi, h1, h2⟩ := hb
      exact ⟨i, hi, h0, h1, h2⟩
    refine hstep.trans ?_
    have hterm : ∀ i ∈ range (copies P T (av hk c)), probU (fun b : Block P T =>
          selC T (b 0).val = c ∧ (b 1).val % copies P T (av hk c) ∈ ({i} : Finset ℕ) ∧
            (b 2).val % copies P T (av hk c) ∈ ({i} : Finset ℕ))
        ≤ (T.cw c * (1 + eps0)) * (1 / copies P T (av hk c) * (1 + eps0)) *
            (1 / copies P T (av hk c) * (1 + eps0)) := by
      intro i _
      have hb := probU_block P (T := T) (fun x => selC T x.val = c)
        (fun x => x.val % copies P T (av hk c) ∈ ({i} : Finset ℕ))
        (fun x => x.val % copies P T (av hk c) ∈ ({i} : Finset ℕ))
      refine hb.le.trans ?_
      have h0 := selC_prob_le P c
      have h1 := copy_prob_le P (av hk c) {i}
      rw [card_singleton, Nat.cast_one] at h1
      have hcw := T.cw_nonneg c
      have he := eps0_nonneg
      exact mul_le_mul (mul_le_mul h0 h1 (probU_nonneg _) (by positivity)) h1 (probU_nonneg _)
        (by positivity)
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have hc : (copies P T (av hk c) : ℝ) ≠ 0 := by exact_mod_cast (copies_pos P T _).ne'
    field_simp
  · rw [if_neg hab, mul_zero]
    calc probU (fun b : Block P T => selC T (b 0).val = c ∧ Φ c b)
        ≤ probU (fun _ : Block P T => False) := probU_mono fun b hb => hab hb.2.1
      _ = 0 := by unfold probU; simp

/-- One endpoint of a sample is a given copy, generically in the slot. -/
theorem prob_slot_le (u : Copy P T) (sl : Fin T.nC → Fin T.nV) (j : Fin 3) (hj : j ≠ 0)
    (E : Block P T → Prop)
    (hE : ∀ b, E b → sl (selC T (b 0).val) = u.1 ∧ (b j).val % copies P T u.1 = u.2.val) :
    probU E ≤ (1 + eps0) ^ 2 * (∑ c, if sl c = u.1 then T.cw c else 0) / copies P T u.1 := by
  let Φ : Fin T.nC → Block P T → Prop := fun c b =>
    sl c = u.1 ∧ (b j).val % copies P T u.1 ∈ ({u.2.val} : Finset ℕ)
  refine (probU_mono (Q := fun b => Φ (selC T (b 0).val) b) fun b hb =>
    ⟨(hE b hb).1, mem_singleton.2 (hE b hb).2⟩).trans ?_
  rw [probU_fiber (fun b : Block P T => selC T (b 0).val) Φ, mul_sum, sum_div]
  refine sum_le_sum fun c _ => ?_
  by_cases hs : sl c = u.1
  · rw [if_pos hs]
    have h0 := selC_prob_le P c
    have h1 := copy_prob_le P u.1 {u.2.val}
    rw [card_singleton, Nat.cast_one] at h1
    have hcw := T.cw_nonneg c
    have he := eps0_nonneg
    have key : probU (fun b : Block P T => selC T (b 0).val = c ∧ Φ c b)
        ≤ probU (fun x : Fin (2 ^ bitsPer P T) => selC T x.val = c) *
          probU (fun x : Fin (2 ^ bitsPer P T) => x.val % copies P T u.1 ∈ ({u.2.val} : Finset ℕ)) := by
      have hfin : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
      rcases hfin with rfl | rfl
      · have := probU_block P (T := T) (fun x => selC T x.val = c)
          (fun x => x.val % copies P T u.1 ∈ ({u.2.val} : Finset ℕ)) (fun _ => True)
        rw [probU_true, mul_one] at this
        rw [← this]
        exact probU_mono fun b hb => ⟨hb.1, hb.2.2, trivial⟩
      · have := probU_block P (T := T) (fun x => selC T x.val = c) (fun _ => True)
          (fun x => x.val % copies P T u.1 ∈ ({u.2.val} : Finset ℕ))
        rw [probU_true, mul_one] at this
        rw [← this]
        exact probU_mono fun b hb => ⟨hb.1, trivial, hb.2.2⟩
    refine key.trans ((mul_le_mul h0 h1 (probU_nonneg _) (by positivity)).trans (le_of_eq ?_))
    ring
  · rw [if_neg hs, mul_zero, zero_div]
    calc probU (fun b : Block P T => selC T (b 0).val = c ∧ Φ c b)
        ≤ probU (fun _ : Block P T => False) := probU_mono fun b hb => hs hb.2.1
      _ = 0 := by unfold probU; simp

/-- **A copy is hit by one sample with probability `≤ (1+ε₀)² (margL + margR) / copies`.** -/
theorem prob_hit_le (u : Copy P T) :
    probU (fun b : Block P T => (sample P hk b).1 = u ∨ (sample P hk b).2 = u)
      ≤ (1 + eps0) ^ 2 * (margL T hk u.1 + margR T hk u.1) / copies P T u.1 := by
  refine (probU_or_le _ _).trans ?_
  have hL := prob_slot_le P u (av hk) 1 (by decide) (fun b => (sample P hk b).1 = u) fun b h => by
    have h1 : av hk (selC T (b 0).val) = u.1 := congrArg Sigma.fst h
    have h2 := congrArg (fun w : Copy P T => w.2.val) h
    simp only [sample] at h2
    refine ⟨h1, ?_⟩
    calc (b 1).val % copies P T u.1 = (b 1).val % copies P T (av hk (selC T (b 0).val)) := by
          rw [h1]
      _ = _ := h2
  have hR := prob_slot_le P u (bv hk) 2 (by decide) (fun b => (sample P hk b).2 = u) fun b h => by
    have h1 : bv hk (selC T (b 0).val) = u.1 := congrArg Sigma.fst h
    have h2 := congrArg (fun w : Copy P T => w.2.val) h
    simp only [sample] at h2
    refine ⟨h1, ?_⟩
    calc (b 2).val % copies P T u.1 = (b 2).val % copies P T (bv hk (selC T (b 0).val)) := by
          rw [h1]
      _ = _ := h2
  calc _ ≤ _ := add_le_add hL hR
    _ = _ := by unfold margL margR; ring

end Hardness.BhangaleKhot.Sparsify
