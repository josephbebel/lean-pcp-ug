import PCP.GoldreichSudan.Codes.TruncatedFS
import PCP.Polynomial.SchwartzZippel

/-!
# A truncated FS tester with uniform query marginals

The codeword test of Goldreich–Sudan (GS) §3.2 for the randomly truncated Friedl–Sudan (FS) code
picks a point and two of the sampled lines through it. Its two queries are only almost uniformly
distributed over the sampled lines, because the number of sampled lines through a point varies.
This file builds a variant whose two line queries are each exactly uniform, and proves GS
Lemma 3.1 for it.

The randomness is a marked entry `(j, t)` (sampled line `R j` at parameter `t`, i.e. the point
`(R j)(t)`) together with a padding index in `Fin H`. For a point `r` whose number of marked
entries is in the window `[μ/2, 3μ/2]` around its mean `μ` (`RegularIncidence`), the second entry
is obtained by exchanging the entry index with the padding index inside the fiber over `r`
(`paddedFiberSwap`); for other points, and for padding indices beyond the fiber size, the second
entry equals the first. The resulting map is a permutation of the randomness, so the second query
has the same distribution as the first, and both entries always name the same point.

## Main results

* `avg_paperRegularizedTruncTester_firstQuery_eq`, `avg_paperRegularizedTruncTester_secondQuery_eq`:
  both queries of `paperRegularizedTruncTester` are uniform over the sampled lines.
* `paperRegularizedTruncTester_perfectCompleteness`: perfect completeness on the truncated code.
* `one_third_mul_avg_regularConditionalMismatch_le_paperRejProb`: the tester detects one third of
  the same-point mismatch mass on regular points.
* `truncBlockCode_relativeDistance_ge_of_exceptionalIncidence`: the distance of the truncated code
  when few marked entries lie over irregular points.
* `paperRegularized_lemma3_1_of_tail_budget`,
  `paperScale_good_paperRegularizedTruncTester_of_card_bounds`: GS Lemma 3.1 for this tester,
  and the existence of a good line family at GS's line count.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

variable {F : Type*} [Fintype F] [Field F] [DecidableEq F]
variable {m n : ℕ}

/-- The mean number `μ = n |F| / |F|^m` of marked entries `(line, parameter)` over one point. -/
def incidenceMeanCard (F : Type*) [Fintype F] (n m : ℕ) : ℝ :=
  (n : ℝ) * Fintype.card F / (Fintype.card F : ℝ) ^ m

/-- The point `r` is regular: its number of marked entries lies in `[μ/2, 3μ/2]`, the window of
GS §3.2, with `μ = incidenceMeanCard F n m`. -/
def RegularIncidence (R : Fin n → Line F m) (r : Fin m → F) : Prop :=
  (1 / 2 : ℝ) * incidenceMeanCard F n m ≤ (markedAt R r).card ∧
    ((markedAt R r).card : ℝ) ≤ (3 / 2 : ℝ) * incidenceMeanCard F n m

/-- The padding width `⌈3μ/2⌉`, the upper end of the regular window. -/
def regularizedPaddingWidth (F : Type*) [Fintype F] (n m : ℕ) : ℕ :=
  ⌈(3 / 2 : ℝ) * incidenceMeanCard F n m⌉₊

/-- The padding width is positive when `n > 0`. -/
theorem regularizedPaddingWidth_pos (hn : 0 < n) :
    0 < regularizedPaddingWidth F n m := by
  apply Nat.ceil_pos.mpr
  unfold incidenceMeanCard
  positivity

/-- A regular point has at most `regularizedPaddingWidth F n m` marked entries. -/
theorem regularIncidence_card_le_paddingWidth
    (R : Fin n → Line F m) (r : Fin m → F) (hr : RegularIncidence R r) :
    (markedAt R r).card ≤ regularizedPaddingWidth F n m := by
  unfold regularizedPaddingWidth
  have hreal : ((markedAt R r).card : ℝ) ≤
      (⌈(3 / 2 : ℝ) * incidenceMeanCard F n m⌉₊ : ℝ) :=
    hr.2.trans (Nat.le_ceil _)
  exact_mod_cast hreal

/-- The padding width is at most three times the number of marked entries of a regular point. -/
theorem regularizedPaddingWidth_le_three_mul_card
    (R : Fin n → Line F m) (r : Fin m → F) (hr : RegularIncidence R r) :
    regularizedPaddingWidth F n m ≤ 3 * (markedAt R r).card := by
  unfold regularizedPaddingWidth
  rw [Nat.ceil_le]
  have hlower := hr.1
  have hmean : 0 ≤ incidenceMeanCard F n m := by
    unfold incidenceMeanCard
    positivity
  norm_num at hlower ⊢
  nlinarith

/-- The marked entries `(j, t)` with `(R j)(t) = r`; a line through `r` at several parameters
gives several entries. -/
abbrev MarkedEntry (R : Fin n → Line F m) (r : Fin m → F) :=
  {jt : Fin n × F // jt ∈ markedAt R r}

/-- Padded entries `((j, t), h)` correspond to triples `(r, marked entry over r, h)`, with
`r = (R j)(t)`. -/
def entryPaddingByPointEquiv (R : Fin n → Line F m) (H : ℕ) :
    (Fin n × F) × Fin H ≃ Σ r : Fin m → F, MarkedEntry R r × Fin H where
  toFun x :=
    ⟨(R x.1.1).eval x.1.2, ⟨x.1, mem_markedAt.mpr rfl⟩, x.2⟩
  invFun x := (x.2.1.1, x.2.2)
  left_inv x := rfl
  right_inv x := by
    rcases x with ⟨r, ⟨jt, hjt⟩, j⟩
    simp only [mem_markedAt] at hjt
    subst r
    rfl

/-- Entries `(j, t)` correspond to pairs `(r, marked entry over r)`, with `r = (R j)(t)`. -/
def entryByPointEquiv (R : Fin n → Line F m) :
    Fin n × F ≃ Σ r : Fin m → F, MarkedEntry R r where
  toFun x := ⟨(R x.1).eval x.2, ⟨x, mem_markedAt.mpr rfl⟩⟩
  invFun x := x.2.1
  left_inv x := rfl
  right_inv x := by
    rcases x with ⟨r, ⟨jt, hjt⟩⟩
    simp only [mem_markedAt] at hjt
    subst r
    rfl

/-- For `|S| ≤ H`, the involution of `S × Fin H` exchanging `(s, h)` with `(s', h')`, where
`s'` is the element of `S` numbered `h` and `h'` is the number of `s`, for `h < |S|`; pairs with
`h ≥ |S|` are fixed. -/
def paddedFiberSwap (S : Type*) [Fintype S] (H : ℕ)
    (hcard : Fintype.card S ≤ H) : S × Fin H ≃ S × Fin H where
  toFun x :=
    if hj : x.2.val < Fintype.card S then
      ((Fintype.equivFin S).symm ⟨x.2.val, hj⟩,
        Fin.castLE hcard (Fintype.equivFin S x.1))
    else x
  invFun x :=
    if hj : x.2.val < Fintype.card S then
      ((Fintype.equivFin S).symm ⟨x.2.val, hj⟩,
        Fin.castLE hcard (Fintype.equivFin S x.1))
    else x
  left_inv x := by
    classical
    by_cases hj : x.2.val < Fintype.card S
    · simp only [hj, ↓reduceDIte, Fin.val_castLE, Equiv.apply_symm_apply]
      simp
    · simp [hj]
  right_inv x := by
    classical
    by_cases hj : x.2.val < Fintype.card S
    · simp only [hj, ↓reduceDIte, Fin.val_castLE, Equiv.apply_symm_apply]
      simp
    · simp [hj]

/-- The padding indices `h < |S|` correspond to `Fin |S|`. -/
def activePaddedFinEquiv (S : Type*) [Fintype S] (H : ℕ)
    (hcard : Fintype.card S ≤ H) :
    {j : Fin H // j.val < Fintype.card S} ≃ Fin (Fintype.card S) where
  toFun j := ⟨j.1.val, j.2⟩
  invFun k := ⟨Fin.castLE hcard k, by simpa using k.2⟩
  left_inv j := by ext; rfl
  right_inv k := by ext; rfl

/-- Summing a mismatch indicator over `(s, h)` and its image under `paddedFiberSwap` counts every
ordered pair `(s, s')` of `S` exactly once; padding indices `h ≥ |S|` contribute only pairs
`(s, s)`. -/
theorem sum_paddedFiberSwap_mismatch_eq
    {S A : Type*} [Fintype S] [DecidableEq A]
    (H : ℕ) (hcard : Fintype.card S ≤ H) (g : S → A) :
    (∑ x : S, ∑ j : Fin H,
      if g x ≠ g (paddedFiberSwap S H hcard (x, j)).1 then (1 : ℝ) else 0) =
      ∑ x : S, ∑ y : S, if g x ≠ g y then (1 : ℝ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  let f : Fin H → ℝ := fun j =>
    if g x ≠ g (paddedFiberSwap S H hcard (x, j)).1 then 1 else 0
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (p := fun j : Fin H => j.val < Fintype.card S) f
  have hinactive :
      (∑ j : {j : Fin H // ¬j.val < Fintype.card S}, f j.1) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [f, paddedFiberSwap, j.2]
  have hactive :
      (∑ j : {j : Fin H // j.val < Fintype.card S}, f j.1) =
        ∑ y : S, if g x ≠ g y then (1 : ℝ) else 0 := by
    calc
      (∑ j : {j : Fin H // j.val < Fintype.card S}, f j.1) =
          ∑ k : Fin (Fintype.card S),
            f ((activePaddedFinEquiv S H hcard).symm k).1 := by
        exact ((activePaddedFinEquiv S H hcard).symm.sum_comp
          (fun j => f j.1)).symm
      _ = ∑ k : Fin (Fintype.card S),
            if g x ≠ g ((Fintype.equivFin S).symm k) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        simp [f, activePaddedFinEquiv, paddedFiberSwap]
      _ = ∑ y : S, if g x ≠ g y then (1 : ℝ) else 0 := by
        exact (Fintype.equivFin S).symm.sum_comp
          (fun y => if g x ≠ g y then (1 : ℝ) else 0)
  rw [← hsplit, hinactive, add_zero, hactive]

/-- The permutation of `Σ r, MarkedEntry R r × Fin H` that applies `paddedFiberSwap` over every
regular point `r` and is the identity over the other points. -/
def regularizedPointFiberSwap (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H) :
    (Σ r : Fin m → F, MarkedEntry R r × Fin H) ≃
      Σ r : Fin m → F, MarkedEntry R r × Fin H := by
  classical
  exact Equiv.sigmaCongrRight fun r =>
    if hr : Regular r then
      paddedFiberSwap (MarkedEntry R r) H (by
        simpa only [Fintype.card_coe] using hupper r hr)
    else Equiv.refl _

/-- The marked entry in the image of `z` under `regularizedPointFiberSwap`, written by cases on
whether the point is regular. -/
def regularizedPointFiberSecond (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (z : Σ r : Fin m → F, MarkedEntry R r × Fin H) : Fin n × F := by
  classical
  exact if hr : Regular z.1 then
    (paddedFiberSwap (MarkedEntry R z.1) H (by
      simpa only [Fintype.card_coe] using hupper z.1 hr) z.2).1.1
  else z.2.1.1

/-- `regularizedPointFiberSecond` is the marked entry of the image under
`regularizedPointFiberSwap`. -/
theorem regularizedPointFiberSecond_eq (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (z : Σ r : Fin m → F, MarkedEntry R r × Fin H) :
    regularizedPointFiberSecond R H Regular hupper z =
      (regularizedPointFiberSwap R H Regular hupper z).2.1.1 := by
  classical
  by_cases hr : Regular z.1
  · unfold regularizedPointFiberSecond regularizedPointFiberSwap
    rw [Equiv.sigmaCongrRight_apply]
    simp [hr]
  · unfold regularizedPointFiberSecond regularizedPointFiberSwap
    rw [Equiv.sigmaCongrRight_apply]
    simp [hr]

/-- The permutation of the padded entries `(Fin n × F) × Fin H` obtained from
`regularizedPointFiberSwap`. -/
def regularizedEntrySwap (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H) :
    (Fin n × F) × Fin H ≃ (Fin n × F) × Fin H :=
  (entryPaddingByPointEquiv R H).trans <|
    (regularizedPointFiberSwap R H Regular hupper).trans <|
    (entryPaddingByPointEquiv R H).symm

/-- The second entry queried by the regularized tester on randomness `x`. -/
def regularizedSecondEntry (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (x : (Fin n × F) × Fin H) : Fin n × F :=
  (regularizedEntrySwap R H Regular hupper x).1

/-- `regularizedSecondEntry` computed through the fiber permutation. -/
theorem regularizedSecondEntry_eq_pointFiberSwap (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (x : (Fin n × F) × Fin H) :
    regularizedSecondEntry R H Regular hupper x =
      (regularizedPointFiberSwap R H Regular hupper
        (entryPaddingByPointEquiv R H x)).2.1.1 := rfl

/-- The second entry names the same point as the first, also when several sampled lines pass
through it. -/
theorem regularizedSecondEntry_eval_eq (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (x : (Fin n × F) × Fin H) :
    (R (regularizedSecondEntry R H Regular hupper x).1).eval
        (regularizedSecondEntry R H Regular hupper x).2 =
      (R x.1.1).eval x.1.2 := by
  let z := regularizedPointFiberSwap R H Regular hupper
    (entryPaddingByPointEquiv R H x)
  have hz : z.2.1.1 ∈ markedAt R z.1 := z.2.1.2
  have hzfirst : z.1 = (R x.1.1).eval x.1.2 := rfl
  change (R z.2.1.1.1).eval z.2.1.1.2 = (R x.1.1).eval x.1.2
  exact (mem_markedAt.mp hz).trans hzfirst

/-- The second entry has the same distribution as the first. -/
theorem avg_regularizedSecondEntry_eq (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (f : Fin n × F → ℝ) :
    Probability.avg (fun x : (Fin n × F) × Fin H =>
      f (regularizedSecondEntry R H Regular hupper x)) =
    Probability.avg (fun x : (Fin n × F) × Fin H => f x.1) := by
  simpa only [regularizedSecondEntry] using
    Probability.avg_equiv (regularizedEntrySwap R H Regular hupper) (fun x => f x.1)

/-- For `n > 0` and `H > 0`, the line index of a uniform padded entry is uniform on `Fin n`. -/
theorem avg_paddedFirstLine_eq (hn : 0 < n) (hH : 0 < H) (f : Fin n → ℝ) :
    Probability.avg (fun x : (Fin n × F) × Fin H => f x.1.1) = Probability.avg f := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : Nonempty (Fin H) := Fin.pos_iff_nonempty.mp hH
  calc
    Probability.avg (fun x : (Fin n × F) × Fin H => f x.1.1) =
        Probability.avg (fun u : Fin n × F => Probability.avg (fun _j : Fin H => f u.1)) :=
      Probability.avg_prod_eq_avg_avg (fun u : Fin n × F => fun _j : Fin H => f u.1)
    _ = Probability.avg (fun u : Fin n × F => f u.1) := by
      apply congrArg Probability.avg
      funext u
      unfold Probability.avg
      simp [Nat.ne_of_gt hH]
    _ = Probability.avg (fun i : Fin n => Probability.avg (fun _t : F => f i)) :=
      Probability.avg_prod_eq_avg_avg (fun i : Fin n => fun _t : F => f i)
    _ = Probability.avg f := by
      apply congrArg Probability.avg
      funext i
      unfold Probability.avg
      simp [Fintype.card_ne_zero]

/-- The line index of the second entry is uniform on `Fin n`. -/
theorem avg_regularizedSecondLine_eq (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (hn : 0 < n) (hH : 0 < H) (f : Fin n → ℝ) :
    Probability.avg (fun x : (Fin n × F) × Fin H =>
      f (regularizedSecondEntry R H Regular hupper x).1) = Probability.avg f := by
  calc
    Probability.avg (fun x : (Fin n × F) × Fin H =>
        f (regularizedSecondEntry R H Regular hupper x).1) =
        Probability.avg (fun x : (Fin n × F) × Fin H => f x.1.1) :=
      avg_regularizedSecondEntry_eq R H Regular hupper (fun u => f u.1)
    _ = Probability.avg f := avg_paddedFirstLine_eq hn hH f

/-- The row of the single linear condition `q'(t') - q''(t'') = 0` checked by the regularized
tester, where `(j', t')` and `(j'', t'')` are the two entries. -/
def regularizedTruncRow (d : ℕ) (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (x : (Fin n × F) × Fin H) (i : Fin (2 * (d + 1))) : F :=
  if (finProdFinEquiv.symm i).1 = 0 then
    x.1.2 ^ ((finProdFinEquiv.symm i).2 : ℕ)
  else
    -((regularizedSecondEntry R H Regular hupper x).2 ^
      ((finProdFinEquiv.symm i).2 : ℕ))

/-- The regularized two-query tester for the truncated FS code: on randomness `x` it reads the
symbols of the lines of the first entry and of `regularizedSecondEntry`, and checks that the two
univariate polynomials agree at the common point. -/
def regularizedTruncTester (d : ℕ) (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H) :
    LinearCodewordTester F n (d + 1) 2 ((Fin n × F) × Fin H) where
  query x := ![x.1.1, (regularizedSecondEntry R H Regular hupper x).1]
  cond x := ⟨Matrix.of fun row i =>
    if row = 0 then regularizedTruncRow d R H Regular hupper x i else 0⟩

/-- The regularized tester has perfect completeness on the truncated FS code. -/
theorem regularizedTruncTester_perfectCompleteness (d : ℕ)
    (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H) :
    (regularizedTruncTester d R H Regular hupper).PerfectCompleteness
      (truncCodewords d R) := by
  rintro w ⟨p, hp, rfl⟩ x
  show (Matrix.of fun row i =>
    if row = 0 then regularizedTruncRow d R H Regular hupper x i else 0).mulVec _ = 0
  funext row
  by_cases hrow : row = 0
  · subst hrow
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
    simp only [regularizedTruncRow, regularizedTruncTester,
      LinearCodewordTester.view, Equiv.symm_apply_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
    rw [sum_truncEncode_eq hp R x.1.1 x.1.2,
      sum_truncEncode_eq hp R (regularizedSecondEntry R H Regular hupper x).1
        (regularizedSecondEntry R H Regular hupper x).2,
      regularizedSecondEntry_eval_eq]
    simp
  · simp [Matrix.mulVec, dotProduct, hrow]

/-- The regularized tester accepts `w` on `x` iff the values the two entries assign to their common
point agree. -/
theorem regularizedTruncTester_accepts_iff (d : ℕ) (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (w : Fin n → Sym F (d + 1)) (x : (Fin n × F) × Fin H) :
    (regularizedTruncTester d R H Regular hupper).accepts w x ↔
      pointValue w x.1 = pointValue w
        (regularizedSecondEntry R H Regular hupper x) := by
  have heval (jt : Fin n × F) :
      (∑ i : Fin (d + 1), jt.2 ^ (i : ℕ) * w jt.1 i) = pointValue w jt := by
    rw [pointValue, symEval]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  show (Matrix.of fun row i =>
    if row = 0 then regularizedTruncRow d R H Regular hupper x i else 0).mulVec _ = 0 ↔ _
  constructor
  · intro h
    have hzero := congrFun h (0 : Fin (2 * (d + 1)))
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] at hzero
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))] at hzero
    simp only [regularizedTruncRow, regularizedTruncTester,
      LinearCodewordTester.view, Equiv.symm_apply_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib] at hzero
    rw [heval x.1, heval (regularizedSecondEntry R H Regular hupper x)] at hzero
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hzero)
  · intro h
    funext row
    by_cases hrow : row = 0
    · subst hrow
      simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [regularizedTruncRow, regularizedTruncTester,
        LinearCodewordTester.view, Equiv.symm_apply_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
      rw [heval x.1, heval (regularizedSecondEntry R H Regular hupper x), h]
      simp
    · simp [Matrix.mulVec, dotProduct, hrow]

/-- The rejection probability is the average over padded entries of the indicator that the two
values differ. -/
theorem regularizedTruncTester_rejProb_eq (d : ℕ) (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop)
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (w : Fin n → Sym F (d + 1)) :
    (regularizedTruncTester d R H Regular hupper).rejProb w =
      Probability.avg (fun x : (Fin n × F) × Fin H =>
        if pointValue w x.1 ≠ pointValue w
            (regularizedSecondEntry R H Regular hupper x) then (1 : ℝ) else 0) := by
  unfold LinearCodewordTester.rejProb Probability.eventProb
  apply congrArg Probability.avg
  funext x
  have hx := regularizedTruncTester_accepts_iff d R H Regular hupper w x
  by_cases h : pointValue w x.1 =
      pointValue w (regularizedSecondEntry R H Regular hupper x)
  · have ha := hx.mpr h
    simp [ha, h]
  · have ha : ¬(regularizedTruncTester d R H Regular hupper).accepts w x :=
      fun ha => h (hx.mp ha)
    simp [ha, h]

set_option maxHeartbeats 800000 in
/-- The number of padded entries on which the two values differ equals the sum, over regular
points `r`, of the number of ordered pairs of marked entries over `r` with different values. -/
theorem sum_regularizedMismatch_eq_sum_regularFibers
    (R : Fin n → Line F m) (H : ℕ)
    (Regular : (Fin m → F) → Prop) [DecidablePred Regular]
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (w : Fin n → Sym F (d + 1)) :
    (∑ x : (Fin n × F) × Fin H,
      if pointValue w x.1 ≠
          pointValue w (regularizedSecondEntry R H Regular hupper x)
        then (1 : ℝ) else 0) =
      ∑ r : Fin m → F, if Regular r then
        ∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
          if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0
        else 0 := by
  classical
  let fiberMismatch :
      (Σ r : Fin m → F, MarkedEntry R r × Fin H) → ℝ := fun z =>
    if pointValue w z.2.1.1 ≠ pointValue w
        (regularizedPointFiberSecond R H Regular hupper z) then 1 else 0
  calc
    (∑ x : (Fin n × F) × Fin H,
        if pointValue w x.1 ≠
            pointValue w (regularizedSecondEntry R H Regular hupper x)
          then (1 : ℝ) else 0) =
        ∑ x : (Fin n × F) × Fin H,
          fiberMismatch (entryPaddingByPointEquiv R H x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [regularizedSecondEntry_eq_pointFiberSwap,
        ← regularizedPointFiberSecond_eq]
      rfl
    _ = ∑ z : Σ r : Fin m → F, MarkedEntry R r × Fin H, fiberMismatch z :=
      (entryPaddingByPointEquiv R H).sum_comp fiberMismatch
    _ = ∑ r : Fin m → F, if Regular r then
          ∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
            if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0
          else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : Regular r
      · rw [ite_eq_left hr]
        simp only [fiberMismatch, regularizedPointFiberSecond, hr, dite_true]
        change (∑ x : MarkedEntry R r × Fin H,
          if pointValue w x.1.1 ≠ pointValue w
              (paddedFiberSwap (MarkedEntry R r) H _ x).1.1
            then (1 : ℝ) else 0) = _
        rw [Fintype.sum_prod_type]
        exact sum_paddedFiberSwap_mismatch_eq H
          (by simpa only [Fintype.card_coe] using hupper r hr)
          (fun u : MarkedEntry R r => pointValue w u.1)
      · rw [ite_eq_right hr]
        simp only [fiberMismatch, regularizedPointFiberSecond, hr, dite_false]
        change (∑ x : MarkedEntry R r × Fin H,
          if pointValue w x.1.1 ≠ pointValue w x.1.1 then (1 : ℝ) else 0) = 0
        simp

/-- If `H ≤ c · (marked entries over r)` for every regular `r`, then `1/c` times the sum over
regular points of the ordered-pair mismatch count divided by the fiber size is at most the padded
mismatch count divided by `H`. -/
theorem one_div_mul_sum_regularPair_div_card_le_paddedMismatch
    (R : Fin n → Line F m) (H c : ℕ)
    (Regular : (Fin m → F) → Prop) [DecidablePred Regular]
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (hH : 0 < H) (hc : 0 < c)
    (hlower : ∀ r, Regular r → H ≤ c * (markedAt R r).card)
    (w : Fin n → Sym F (d + 1)) :
    (1 / (c : ℝ)) *
        (∑ r : Fin m → F, if Regular r then
          (∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
            if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0) /
              (markedAt R r).card
          else 0) ≤
      (∑ x : (Fin n × F) × Fin H,
        if pointValue w x.1 ≠
            pointValue w (regularizedSecondEntry R H Regular hupper x)
          then (1 : ℝ) else 0) / H := by
  classical
  rw [sum_regularizedMismatch_eq_sum_regularFibers]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : Regular r
  · rw [ite_eq_left hr, ite_eq_left hr]
    let M : ℝ := ∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
      if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0
    have hM : 0 ≤ M := by
      dsimp [M]
      positivity
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
    have hcReal : (c : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
    have hsReal : ((markedAt R r).card : ℝ) ≠ 0 := by
      have hs : 0 < (markedAt R r).card := by
        by_contra hs0
        have hsZero : (markedAt R r).card = 0 := Nat.eq_zero_of_not_pos hs0
        have hl := hlower r hr
        rw [hsZero, mul_zero] at hl
        exact (Nat.lt_irrefl 0) (hH.trans_le hl)
      exact_mod_cast Nat.ne_of_gt hs
    have hden : (H : ℝ) ≤ (c : ℝ) * (markedAt R r).card := by
      exact_mod_cast hlower r hr
    change (1 / (c : ℝ)) * (M / (markedAt R r).card) ≤ M / H
    rw [show (1 / (c : ℝ)) * (M / (markedAt R r).card) =
        M / ((c : ℝ) * (markedAt R r).card) by
      field_simp]
    exact div_le_div_of_nonneg_left hM hHreal hden
  · rw [ite_eq_right hr, ite_eq_right hr]
    norm_num

/-- The normalized form of `one_div_mul_sum_regularPair_div_card_le_paddedMismatch`: the left
side is divided by the number `n |F|` of entries, and the right side is the rejection probability
of the regularized tester. -/
theorem one_div_mul_regularPairMass_le_regularizedTruncTester_rejProb
    (R : Fin n → Line F m) (H c : ℕ)
    (Regular : (Fin m → F) → Prop) [DecidablePred Regular]
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (hn : 0 < n) (hH : 0 < H) (hc : 0 < c)
    (hlower : ∀ r, Regular r → H ≤ c * (markedAt R r).card)
    (w : Fin n → Sym F (d + 1)) :
    (1 / (c : ℝ)) *
        ((∑ r : Fin m → F, if Regular r then
          (∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
            if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0) /
              (markedAt R r).card
          else 0) /
            ((n : ℝ) * Fintype.card F)) ≤
      (regularizedTruncTester d R H Regular hupper).rejProb w := by
  classical
  let S : ℝ := ∑ r : Fin m → F, if Regular r then
    (∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
      if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0) /
        (markedAt R r).card
    else 0
  let M : ℝ := ∑ x : (Fin n × F) × Fin H,
    if pointValue w x.1 ≠
        pointValue w (regularizedSecondEntry R H Regular hupper x)
      then (1 : ℝ) else 0
  have hraw : (1 / (c : ℝ)) * S ≤ M / H := by
    simpa only [S, M] using
      one_div_mul_sum_regularPair_div_card_le_paddedMismatch
        R H c Regular hupper hH hc hlower w
  have hnq : (0 : ℝ) < (n : ℝ) * Fintype.card F := by
    positivity
  have hHreal : (H : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hH
  rw [regularizedTruncTester_rejProb_eq]
  unfold Probability.avg
  simp only [Fintype.card_prod, Fintype.card_fin]
  change (1 / (c : ℝ)) * (S / ((n : ℝ) * Fintype.card F)) ≤
    M / ((n * Fintype.card F * H : ℕ) : ℝ)
  calc
    (1 / (c : ℝ)) * (S / ((n : ℝ) * Fintype.card F)) =
        ((1 / (c : ℝ)) * S) / ((n : ℝ) * Fintype.card F) := by ring
    _ ≤ (M / H) / ((n : ℝ) * Fintype.card F) :=
      div_le_div_of_nonneg_right hraw hnq.le
    _ = M / ((n * Fintype.card F * H : ℕ) : ℝ) := by
      push_cast
      field_simp

/-- The average over entries `(j, t)` of the fraction of marked entries over the same regular point
with a different value equals the normalized regular-fiber mismatch mass of
`one_div_mul_regularPairMass_le_regularizedTruncTester_rejProb`. -/
theorem avg_regularConditionalMismatch_eq_regularPairMass
    (R : Fin n → Line F m) (H c : ℕ)
    (Regular : (Fin m → F) → Prop) [DecidablePred Regular]
    (hH : 0 < H)
    (hlower : ∀ r, Regular r → H ≤ c * (markedAt R r).card)
    (w : Fin n → Sym F (d + 1)) :
    Probability.avg (fun jt : Fin n × F =>
      let r := (R jt.1).eval jt.2
      if Regular r then
        Probability.avg (fun v : MarkedEntry R r =>
          if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
      else 0) =
      (∑ r : Fin m → F, if Regular r then
        (∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
          if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0) /
            (markedAt R r).card
        else 0) / ((n : ℝ) * Fintype.card F) := by
  classical
  let fiberTerm : (Σ r : Fin m → F, MarkedEntry R r) → ℝ := fun z =>
    if Regular z.1 then
      Probability.avg (fun v : MarkedEntry R z.1 =>
        if pointValue w z.2.1 ≠ pointValue w v.1 then (1 : ℝ) else 0)
    else 0
  have hsum :
      (∑ jt : Fin n × F,
        let r := (R jt.1).eval jt.2
        if Regular r then
          Probability.avg (fun v : MarkedEntry R r =>
            if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
        else 0) =
      ∑ r : Fin m → F, if Regular r then
        (∑ u : MarkedEntry R r, ∑ v : MarkedEntry R r,
          if pointValue w u.1 ≠ pointValue w v.1 then (1 : ℝ) else 0) /
            (markedAt R r).card
        else 0 := by
    calc
      _ = ∑ jt : Fin n × F, fiberTerm (entryByPointEquiv R jt) := by
        apply Finset.sum_congr rfl
        intro jt _
        rfl
      _ = ∑ z : Σ r : Fin m → F, MarkedEntry R r, fiberTerm z :=
        (entryByPointEquiv R).sum_comp fiberTerm
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : Regular r
        · rw [ite_eq_left hr]
          simp only [fiberTerm, hr, dite_true, ite_true]
          have hs : (markedAt R r).card ≠ 0 := by
            apply Nat.ne_of_gt
            by_contra hs0
            have hsZero : (markedAt R r).card = 0 := Nat.eq_zero_of_not_pos hs0
            have hl := hlower r hr
            rw [hsZero, mul_zero] at hl
            exact (Nat.lt_irrefl 0) (hH.trans_le hl)
          unfold Probability.avg
          simp only [Fintype.card_coe]
          rw [Finset.sum_div]
        · rw [ite_eq_right hr]
          simp [fiberTerm, hr]
  change
    (∑ jt : Fin n × F,
      let r := (R jt.1).eval jt.2
      if Regular r then
        Probability.avg (fun v : MarkedEntry R r =>
          if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
      else 0) / (Fintype.card (Fin n × F) : ℝ) = _
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- If `H ≤ c · (marked entries over r)` for every regular `r`, the tester rejects with probability
at least `1/c` times the average over entries of the fraction of marked entries over the same
regular point with a different value. -/
theorem one_div_mul_avg_regularConditionalMismatch_le_rejProb
    (R : Fin n → Line F m) (H c : ℕ)
    (Regular : (Fin m → F) → Prop) [DecidablePred Regular]
    (hupper : ∀ r, Regular r → (markedAt R r).card ≤ H)
    (hn : 0 < n) (hH : 0 < H) (hc : 0 < c)
    (hlower : ∀ r, Regular r → H ≤ c * (markedAt R r).card)
    (w : Fin n → Sym F (d + 1)) :
    (1 / (c : ℝ)) * Probability.avg (fun jt : Fin n × F =>
      let r := (R jt.1).eval jt.2
      if Regular r then
        Probability.avg (fun v : MarkedEntry R r =>
          if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
      else 0) ≤
      (regularizedTruncTester d R H Regular hupper).rejProb w := by
  rw [avg_regularConditionalMismatch_eq_regularPairMass R H c Regular hH hlower w]
  exact one_div_mul_regularPairMass_le_regularizedTruncTester_rejProb
    R H c Regular hupper hn hH hc hlower w

/-! ### The tester at the window `[μ/2, 3μ/2]` -/

/-- The randomness of `paperRegularizedTruncTester`: an entry and a padding index below
`regularizedPaddingWidth F n m`. -/
abbrev PaperRegularizedTruncRand (F : Type*) [Fintype F] (n m : ℕ) :=
  (Fin n × F) × Fin (regularizedPaddingWidth F n m)

/-- The regularized tester with regular points given by `RegularIncidence` (the window
`[μ/2, 3μ/2]`) and padding width `⌈3μ/2⌉`. -/
def paperRegularizedTruncTester (d : ℕ) (R : Fin n → Line F m) :
    LinearCodewordTester F n (d + 1) 2 (PaperRegularizedTruncRand F n m) :=
  regularizedTruncTester d R (regularizedPaddingWidth F n m)
    (RegularIncidence R) (regularIncidence_card_le_paddingWidth R)

/-- `paperRegularizedTruncTester` has perfect completeness on the truncated FS code. -/
theorem paperRegularizedTruncTester_perfectCompleteness (d : ℕ)
    (R : Fin n → Line F m) :
    (paperRegularizedTruncTester d R).PerfectCompleteness (truncCodewords d R) := by
  exact regularizedTruncTester_perfectCompleteness d R
    (regularizedPaddingWidth F n m) (RegularIncidence R)
    (regularIncidence_card_le_paddingWidth R)

/-- The first query of `paperRegularizedTruncTester` is uniform over the sampled lines. -/
theorem avg_paperRegularizedTruncTester_firstQuery_eq
    (R : Fin n → Line F m) (hn : 0 < n) (f : Fin n → ℝ) :
    Probability.avg (fun x : PaperRegularizedTruncRand F n m =>
      f ((paperRegularizedTruncTester d R).query x 0)) = Probability.avg f := by
  simpa [paperRegularizedTruncTester, regularizedTruncTester] using
    (avg_paddedFirstLine_eq (F := F) hn (regularizedPaddingWidth_pos (F := F) hn) f)

/-- The second query of `paperRegularizedTruncTester` is uniform over the sampled lines. -/
theorem avg_paperRegularizedTruncTester_secondQuery_eq
    (R : Fin n → Line F m) (hn : 0 < n) (f : Fin n → ℝ) :
    Probability.avg (fun x : PaperRegularizedTruncRand F n m =>
      f ((paperRegularizedTruncTester d R).query x 1)) = Probability.avg f := by
  simpa [paperRegularizedTruncTester, regularizedTruncTester] using
    (avg_regularizedSecondLine_eq R (regularizedPaddingWidth F n m)
      (RegularIncidence R) (regularIncidence_card_le_paddingWidth R) hn
      (regularizedPaddingWidth_pos (F := F) hn) f)

/-! ### Distance of the truncated code -/

/-- If the marked-entry mass over irregular points is at most `rho · n/|F|^m`, then for a nonzero
polynomial `p` of total degree at most `d`, the fraction of sampled lines on which `p` vanishes
identically is at most `(3/2) d/|F| + rho`. -/
theorem avg_lineRestrictionZero_le_of_exceptionalIncidence
    {d : ℕ} {R : Fin n → Line F m} (rho : ℝ) (hn : 0 < n)
    (p : MvPolynomial (Fin m) F) (hp : p ≠ 0) (hpdeg : p.totalDegree ≤ d)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let z := ((markedAt R r).card : ℝ) / Fintype.card F
        if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
          then z else 0) ≤
        rho * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.avg (fun i : Fin n =>
      if ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0 then (1 : ℝ) else 0) ≤
      (3 / 2 : ℝ) * ((d : ℝ) / Fintype.card F) + rho := by
  classical
  let q : ℝ := Fintype.card F
  let mu : ℝ := (n : ℝ) / q ^ m
  let pointZero (r : Fin m → F) : ℝ :=
    if MvPolynomial.eval r p = 0 then 1 else 0
  let lineZero (i : Fin n) : ℝ :=
    if ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0 then 1 else 0
  let incidence (r : Fin m → F) : ℝ := ((markedAt R r).card : ℝ) / q
  let bad (r : Fin m → F) : Prop :=
    incidence r < (1 / 2 : ℝ) * mu ∨ (3 / 2 : ℝ) * mu < incidence r
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hmupos : 0 < mu := by
    dsimp [mu]
    positivity
  have hlinePoint (i : Fin n) :
      lineZero i ≤ Probability.avg (fun t : F => pointZero ((R i).eval t)) := by
    by_cases hi : ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0
    · have hpoint : (fun t : F => pointZero ((R i).eval t)) = fun _ => 1 := by
        funext t
        simp [pointZero, hi t]
      have hconst : Probability.avg (fun t : F => pointZero ((R i).eval t)) = 1 := by
        rw [hpoint, Probability.avg_const]
      rw [show lineZero i = 1 by simp [lineZero, hi], hconst]
    · have hnonneg : 0 ≤ Probability.avg (fun t : F => pointZero ((R i).eval t)) := by
        apply Probability.avg_nonneg
        intro t
        simp only [pointZero]
        split <;> norm_num
      simpa [lineZero, hi] using hnonneg
  have havgProd : Probability.avg lineZero ≤
      Probability.avg (fun jt : Fin n × F => pointZero ((R jt.1).eval jt.2)) := by
    calc
      Probability.avg lineZero ≤
          Probability.avg (fun i : Fin n => Probability.avg (fun t : F => pointZero ((R i).eval t))) :=
        Probability.avg_le_avg hlinePoint
      _ = Probability.avg (fun jt : Fin n × F => pointZero ((R jt.1).eval jt.2)) :=
        (Probability.avg_prod_eq_avg_avg (fun i : Fin n =>
          fun t : F => pointZero ((R i).eval t))).symm
  have hlocal (r : Fin m → F) :
      incidence r * Probability.avgOn (markedAt R r) (fun _ => pointZero r) =
        incidence r * pointZero r := by
    unfold incidence Probability.avgOn
    by_cases hc : (markedAt R r).card = 0
    · simp [hc]
    · by_cases hz : MvPolynomial.eval r p = 0 <;>
        simp [hc, pointZero, hz, q]
  have hincidence :
      mu * Probability.avg (fun jt : Fin n × F => pointZero ((R jt.1).eval jt.2)) =
        Probability.avg (fun r : Fin m → F => incidence r * pointZero r) := by
    have h := meanMarkedCard_mul_avg_prod_eq_avg_normalizedCard_mul_avgOn
      (R := R) hn (fun r _jt => pointZero r)
    rw [show Probability.avg (fun r : Fin m → F =>
        ((markedAt R r).card : ℝ) / Fintype.card F *
          Probability.avgOn (markedAt R r) (fun _ => pointZero r)) =
        Probability.avg (fun r : Fin m → F => incidence r * pointZero r) by
      apply congrArg Probability.avg
      funext r
      simpa [incidence, q] using hlocal r] at h
    simpa [mu, q] using h
  have hpointBound (r : Fin m → F) :
      incidence r * pointZero r ≤
        ((3 / 2 : ℝ) * mu) * pointZero r +
          incidence r * (if bad r then 1 else 0) := by
    by_cases hb : bad r
    · by_cases hz : MvPolynomial.eval r p = 0
      · have hmnonneg : 0 ≤ mu := hmupos.le
        simp [pointZero, hz, hb]
        positivity
      · have hincnonneg : 0 ≤ incidence r := by
          dsimp [incidence, q]
          positivity
        simpa [pointZero, hz, hb] using hincnonneg
    · have hb' : (1 / 2 : ℝ) * mu ≤ incidence r ∧
          incidence r ≤ (3 / 2 : ℝ) * mu := by
        simpa [bad, not_or, not_lt] using hb
      by_cases hz : MvPolynomial.eval r p = 0
      · simp [pointZero, hz, hb, hb'.2]
      · simp [pointZero, hz, hb]
  have hsz : Probability.avg pointZero ≤ (d : ℝ) / q := by
    calc
      Probability.avg pointZero = Probability.eventProb
          (fun r : Fin m → F => MvPolynomial.eval r p = 0) := by
        apply congrArg Probability.avg
        funext r
        by_cases hz : MvPolynomial.eval r p = 0 <;>
          simp [pointZero, hz]
      _ ≤ (d : ℝ) / Fintype.card F :=
        PCP.mvPolynomial_zero_eventProb_le_degree_div_card p hp hpdeg
      _ = (d : ℝ) / q := by rfl
  have hexceptional' :
      Probability.avg (fun r : Fin m → F => incidence r * (if bad r then 1 else 0)) ≤
        rho * mu := by
    simpa [incidence, bad, mu, q, mul_ite, div_eq_mul_inv, mul_assoc] using
      hexceptional
  have hweighted :
      Probability.avg (fun r : Fin m → F => incidence r * pointZero r) ≤
        (3 / 2 : ℝ) * mu * ((d : ℝ) / q) + rho * mu := by
    calc
      Probability.avg (fun r : Fin m → F => incidence r * pointZero r) ≤
          Probability.avg (fun r : Fin m → F =>
            ((3 / 2 : ℝ) * mu) * pointZero r +
              incidence r * (if bad r then 1 else 0)) :=
        Probability.avg_le_avg hpointBound
      _ = ((3 / 2 : ℝ) * mu) * Probability.avg pointZero +
          Probability.avg (fun r : Fin m → F =>
            incidence r * (if bad r then 1 else 0)) := by
        rw [Probability.avg_add, Probability.avg_mul_left]
      _ ≤ (3 / 2 : ℝ) * mu * ((d : ℝ) / q) + rho * mu := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hsz (by positivity)) hexceptional'
  have hscaled : mu * Probability.avg lineZero ≤
      mu * ((3 / 2 : ℝ) * ((d : ℝ) / q) + rho) := by
    calc
      mu * Probability.avg lineZero ≤
          mu * Probability.avg (fun jt : Fin n × F => pointZero ((R jt.1).eval jt.2)) :=
        mul_le_mul_of_nonneg_left havgProd hmupos.le
      _ = Probability.avg (fun r : Fin m → F => incidence r * pointZero r) := hincidence
      _ ≤ (3 / 2 : ℝ) * mu * ((d : ℝ) / q) + rho * mu := hweighted
      _ = mu * ((3 / 2 : ℝ) * ((d : ℝ) / q) + rho) := by ring
  have hfinal : Probability.avg lineZero ≤
      (3 / 2 : ℝ) * ((d : ℝ) / q) + rho := by
    nlinarith
  simpa [lineZero, q] using hfinal

/-- Under the same hypothesis on irregular points, the encodings of two distinct messages by the
truncated FS block code have relative distance at least `1 - ((3/2) d/|F| + rho)`. This is the
distance bound used in the composition of §5.4. -/
theorem truncBlockCode_relativeDistance_ge_of_exceptionalIncidence
    {d : ℕ} {R : Fin n → Line F m} (rho : ℝ) (hn : 0 < n)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let z := ((markedAt R r).card : ℝ) / Fintype.card F
        if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
          then z else 0) ≤
        rho * ((n : ℝ) / (Fintype.card F : ℝ) ^ m))
    {x y : Fin (Fintype.card (ExpLE m d)) → F} (hxy : x ≠ y) :
    1 - ((3 / 2 : ℝ) * ((d : ℝ) / Fintype.card F) + rho) ≤
      PCP.RobustLTC.relativeDistance
        ((truncBlockCode d R).encode x) ((truncBlockCode d R).encode y) := by
  classical
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let cx : ExpLE m d → F := fun e => x (Fintype.equivFin (ExpLE m d) e)
  let cy : ExpLE m d → F := fun e => y (Fintype.equivFin (ExpLE m d) e)
  let px := msgPoly d cx
  let py := msgPoly d cy
  let p := px - py
  have hpxy : px ≠ py := by
    intro hpoly
    apply hxy
    funext i
    let e : ExpLE m d := (Fintype.equivFin (ExpLE m d)).symm i
    have hcoeff := congrArg (fun f : MvPolynomial (Fin m) F => f.coeff e.toMono) hpoly
    simpa [px, py, cx, cy, e, msgPoly_coeff] using hcoeff
  have hp : p ≠ 0 := sub_ne_zero.mpr hpxy
  have hpdeg : p.totalDegree ≤ d := by
    exact (MvPolynomial.totalDegree_sub px py).trans
      (max_le (msgPoly_totalDegree_le cx) (msgPoly_totalDegree_le cy))
  have hzeroBound := avg_lineRestrictionZero_le_of_exceptionalIncidence
    rho hn p hp hpdeg hexceptional
  have hblockZero (i : Fin n)
      (hi : (truncBlockCode d R).encode x i = (truncBlockCode d R).encode y i) :
      ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0 := by
    intro t
    have hx := symEval_fsEncode (msgPoly_totalDegree_le cx) (R i) t
    have hy := symEval_fsEncode (msgPoly_totalDegree_le cy) (R i) t
    have hi' : fsEncode d px (R i) = fsEncode d py (R i) := by
      simpa [truncBlockCode, truncEncode, px, py, cx, cy] using hi
    calc
      MvPolynomial.eval ((R i).eval t) p =
          MvPolynomial.eval ((R i).eval t) px -
            MvPolynomial.eval ((R i).eval t) py := by simp [p]
      _ = symEval (fsEncode d px (R i)) t -
            symEval (fsEncode d py (R i)) t := by rw [hx, hy]
      _ = 0 := by rw [hi']; simp
  have hpoint (i : Fin n) :
      1 - (if ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0 then (1 : ℝ) else 0) ≤
        (if (truncBlockCode d R).encode x i = (truncBlockCode d R).encode y i
          then (0 : ℝ) else 1) := by
    by_cases hi : (truncBlockCode d R).encode x i = (truncBlockCode d R).encode y i
    · have hz := hblockZero i hi
      simp [hi, hz]
    · by_cases hz : ∀ t : F, MvPolynomial.eval ((R i).eval t) p = 0 <;>
        simp [hi, hz]
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_sub, Probability.avg_const] at havg
  have hdistance :
      Probability.avg (fun i : Fin n =>
        if (truncBlockCode d R).encode x i = (truncBlockCode d R).encode y i
          then (0 : ℝ) else 1) =
        PCP.RobustLTC.relativeDistance
          ((truncBlockCode d R).encode x) ((truncBlockCode d R).encode y) := by
    calc
      Probability.avg (fun i : Fin n =>
          if (truncBlockCode d R).encode x i = (truncBlockCode d R).encode y i
            then (0 : ℝ) else 1) =
          Probability.avg (fun i : Fin n =>
            if (truncBlockCode d R).encode x i ≠ (truncBlockCode d R).encode y i
              then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext i
        by_cases hi : (truncBlockCode d R).encode x i =
            (truncBlockCode d R).encode y i <;> simp [hi]
      _ = PCP.RobustLTC.relativeDistance
          ((truncBlockCode d R).encode x) ((truncBlockCode d R).encode y) := by
        unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
        rw [Finset.sum_boole]
  rw [← hdistance]
  linarith

/-- For an entry `(j, t)` over a regular point `r`, the fraction of marked entries over `r` whose
value differs from that of `(j, t)`; `0` over irregular points. -/
def paperRegularConditionalMismatch (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (jt : Fin n × F) : ℝ := by
  classical
  let r := (R jt.1).eval jt.2
  exact if RegularIncidence R r then
    Probability.avg (fun v : MarkedEntry R r =>
      if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
  else 0

/-- `paperRegularizedTruncTester` rejects with probability at least one third of the average of
`paperRegularConditionalMismatch`. -/
theorem one_third_mul_avg_regularConditionalMismatch_le_paperRejProb
    (R : Fin n → Line F m) (hn : 0 < n)
    (w : Fin n → Sym F (d + 1)) :
    (1 / 3 : ℝ) * Probability.avg (paperRegularConditionalMismatch R w) ≤
      (paperRegularizedTruncTester d R).rejProb w := by
  classical
  change (1 / 3 : ℝ) * Probability.avg (fun jt : Fin n × F =>
    let r := (R jt.1).eval jt.2
    if RegularIncidence R r then
      Probability.avg (fun v : MarkedEntry R r =>
        if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
    else 0) ≤ _
  simpa [paperRegularizedTruncTester] using
    (one_div_mul_avg_regularConditionalMismatch_le_rejProb
      (d := d) R (regularizedPaddingWidth F n m) 3 (RegularIncidence R)
      (regularIncidence_card_le_paddingWidth R) hn
      (regularizedPaddingWidth_pos (F := F) hn) (by norm_num)
      (regularizedPaddingWidth_le_three_mul_card R) w)

/-- If the marked-entry mass over irregular points is at most `ρ · n/|F|^m`, then the average over
choices `σ` of one marked entry per covered point of the sampled-line disagreement of the function
`pointFirstRandomFn R w σ` is at most `3 · rejProb w + ρ`. This links the analysis of GS
Lemma 3.1 to the regularized tester. -/
theorem avg_pointFirstSampledLineDisagree_le_three_paperRej_add_exceptional
    {R : Fin n → Line F m} (ρ : ℝ) (hn : 0 < n)
    (w : Fin n → Sym F (d + 1))
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.avg (fun σ : CoveredPointChoice R =>
        Probability.avg (fun i : Fin n =>
          lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
      3 * (paperRegularizedTruncTester d R).rejProb w + ρ := by
  classical
  have hcovered : Nonempty (CoveredPoint R) := by
    let j : Fin n := ⟨0, hn⟩
    refine ⟨⟨(R j).eval 0, ?_⟩⟩
    exact ⟨⟨j, 0⟩, mem_markedAt.mpr rfl⟩
  letI : Nonempty (CoveredPoint R) := hcovered
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let sampledDisagreement (σ : CoveredPointChoice R) (jt : Fin n × F) : ℝ :=
    if pointValue w jt ≠
        pointFirstRandomFn R w σ ((R jt.1).eval jt.2) then (1 : ℝ) else 0
  let fullConditionalMismatch (jt : Fin n × F) : ℝ :=
    Probability.avg (fun v : MarkedEntry R ((R jt.1).eval jt.2) =>
      if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0)
  let exceptionalEntry (jt : Fin n × F) : ℝ :=
    if ¬RegularIncidence R ((R jt.1).eval jt.2) then (1 : ℝ) else 0
  have hlineBase (σ : CoveredPointChoice R) :
      Probability.avg (fun i : Fin n =>
        lineDisagree d (pointFirstRandomFn R w σ) (R i)) ≤
        Probability.avg (sampledDisagreement σ) := by
    rw [Probability.avg_prod_eq_avg_avg
      (fun i : Fin n => fun t : F => sampledDisagreement σ (i, t))]
    apply Probability.avg_le_avg
    intro i
    unfold lineDisagree
    have hbest := Finset.inf'_le
      (s := (Finset.univ : Finset (Sym F (d + 1))))
      (f := fun a => Probability.eventProb fun t : F =>
        symEval a t ≠ pointFirstRandomFn R w σ ((R i).eval t))
      (Finset.mem_univ (w i))
    calc
      _ ≤ Probability.eventProb (fun t : F =>
          symEval (w i) t ≠ pointFirstRandomFn R w σ ((R i).eval t)) := hbest
      _ = Probability.eventProb (fun t : F =>
          pointValue w (i, t) ≠ pointFirstRandomFn R w σ ((R i).eval t)) := by
        apply congrArg Probability.eventProb
        funext t
        rfl
      _ = Probability.avg (fun t : F => sampledDisagreement σ (i, t)) := by
        unfold Probability.eventProb Probability.avg
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : pointValue w (i, t) ≠
            pointFirstRandomFn R w σ ((R i).eval t) <;>
          simp [sampledDisagreement, ht]
  have hcoordinateAverage (jt : Fin n × F) :
      Probability.avg (fun σ : CoveredPointChoice R => sampledDisagreement σ jt) =
        fullConditionalMismatch jt := by
    let r : Fin m → F := (R jt.1).eval jt.2
    have hr : (markedAt R r).Nonempty :=
      ⟨jt, mem_markedAt.mpr rfl⟩
    let rc : CoveredPoint R := ⟨r, hr⟩
    calc
      Probability.avg (fun σ : CoveredPointChoice R => sampledDisagreement σ jt) =
          Probability.avg (fun σ : CoveredPointChoice R =>
            if pointValue w jt ≠ pointValue w (σ rc).1 then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext σ
        simp only [sampledDisagreement]
        rw [show pointFirstRandomFn R w σ ((R jt.1).eval jt.2) =
            pointValue w (σ rc).1 by
          simp [pointFirstRandomFn, r, rc, hr]]
      _ = Probability.avgOn (markedAt R r) (fun v : Fin n × F =>
            if pointValue w jt ≠ pointValue w v then (1 : ℝ) else 0) := by
        simpa [rc] using
          (avg_coveredPointChoice_eval (R := R) rc (fun v : Fin n × F =>
            if pointValue w jt ≠ pointValue w v then (1 : ℝ) else 0))
      _ = Probability.avg (fun v : MarkedEntry R r =>
            if pointValue w jt ≠ pointValue w v.1 then (1 : ℝ) else 0) := by
        exact (avg_coeFinset_eq_avgOn (markedAt R r) hr
          (fun v : Fin n × F =>
            if pointValue w jt ≠ pointValue w v then (1 : ℝ) else 0)).symm
      _ = fullConditionalMismatch jt := by rfl
  have havgSampled :
      Probability.avg (fun σ : CoveredPointChoice R => Probability.avg (sampledDisagreement σ)) =
        Probability.avg fullConditionalMismatch := by
    calc
      _ = Probability.avg (fun jt : Fin n × F =>
          Probability.avg (fun σ : CoveredPointChoice R => sampledDisagreement σ jt)) :=
        Probability.avg_avg_comm _
      _ = Probability.avg fullConditionalMismatch := by
        apply congrArg Probability.avg
        funext jt
        exact hcoordinateAverage jt
  have hfull_le_one (jt : Fin n × F) : fullConditionalMismatch jt ≤ 1 := by
    let u : MarkedEntry R ((R jt.1).eval jt.2) :=
      ⟨jt, mem_markedAt.mpr rfl⟩
    letI : Nonempty (MarkedEntry R ((R jt.1).eval jt.2)) := ⟨u⟩
    calc
      fullConditionalMismatch jt ≤
          Probability.avg (fun _ : MarkedEntry R ((R jt.1).eval jt.2) => (1 : ℝ)) := by
        apply Probability.avg_le_avg
        intro v
        split <;> norm_num
      _ = 1 := Probability.avg_const (1 : ℝ)
  have hsplitPointwise (jt : Fin n × F) :
      fullConditionalMismatch jt ≤
        paperRegularConditionalMismatch R w jt + exceptionalEntry jt := by
    by_cases hr : RegularIncidence R ((R jt.1).eval jt.2)
    · simp [fullConditionalMismatch, paperRegularConditionalMismatch,
        exceptionalEntry, hr]
    · simpa [paperRegularConditionalMismatch, exceptionalEntry, hr] using
        hfull_le_one jt
  have havgSplit :
      Probability.avg fullConditionalMismatch ≤
        Probability.avg (paperRegularConditionalMismatch R w) + Probability.avg exceptionalEntry := by
    calc
      Probability.avg fullConditionalMismatch ≤
          Probability.avg (fun jt : Fin n × F =>
            paperRegularConditionalMismatch R w jt + exceptionalEntry jt) :=
        Probability.avg_le_avg hsplitPointwise
      _ = Probability.avg (paperRegularConditionalMismatch R w) +
          Probability.avg exceptionalEntry := by rw [Probability.avg_add]
  let μ : ℝ := (n : ℝ) / (Fintype.card F : ℝ) ^ m
  let x (r : Fin m → F) : ℝ :=
    ((markedAt R r).card : ℝ) / Fintype.card F
  let bad (r : Fin m → F) : Prop :=
    x r < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x r
  have hμpos : 0 < μ := by
    dsimp [μ]
    positivity
  have hregular_iff (r : Fin m → F) :
      RegularIncidence R r ↔
        (1 / 2 : ℝ) * μ ≤ x r ∧ x r ≤ (3 / 2 : ℝ) * μ := by
    have hq : (0 : ℝ) < Fintype.card F := by positivity
    have hmean :
        incidenceMeanCard F n m = (Fintype.card F : ℝ) * μ := by
      unfold incidenceMeanCard
      dsimp [μ]
      ring
    unfold RegularIncidence
    constructor
    · rintro ⟨hl, hu⟩
      constructor
      · apply (le_div_iff₀ hq).2
        calc
          (1 / 2 : ℝ) * μ * Fintype.card F =
              (1 / 2 : ℝ) * incidenceMeanCard F n m := by rw [hmean]; ring
          _ ≤ (markedAt R r).card := hl
      · apply (div_le_iff₀ hq).2
        calc
          ((markedAt R r).card : ℝ) ≤
              (3 / 2 : ℝ) * incidenceMeanCard F n m := hu
          _ = (3 / 2 : ℝ) * μ * Fintype.card F := by rw [hmean]; ring
    · rintro ⟨hl, hu⟩
      constructor
      · calc
          (1 / 2 : ℝ) * incidenceMeanCard F n m =
              (1 / 2 : ℝ) * μ * Fintype.card F := by rw [hmean]; ring
          _ ≤ (markedAt R r).card := (le_div_iff₀ hq).1 hl
      · calc
          ((markedAt R r).card : ℝ) ≤
              (3 / 2 : ℝ) * μ * Fintype.card F := (div_le_iff₀ hq).1 hu
          _ = (3 / 2 : ℝ) * incidenceMeanCard F n m := by rw [hmean]; ring
  have hbad_iff (r : Fin m → F) : ¬RegularIncidence R r ↔ bad r := by
    rw [hregular_iff]
    simp only [not_and_or, not_le]
    have hhalf :
        (1 / 2 : ℝ) * μ =
          (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m := by
      dsimp [μ]
      ring
    have hthree :
        (3 / 2 : ℝ) * μ =
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m := by
      dsimp [μ]
      ring
    rw [hhalf, hthree]
  have hfiberExceptional (r : Fin m → F) :
      x r * Probability.avgOn (markedAt R r)
          (fun _ => if ¬RegularIncidence R r then (1 : ℝ) else 0) =
        x r * (if bad r then (1 : ℝ) else 0) := by
    by_cases hs : (markedAt R r).Nonempty
    · have hcard : (markedAt R r).card ≠ 0 := Finset.card_ne_zero.mpr hs
      by_cases hr : ¬RegularIncidence R r
      · have hb : bad r := (hbad_iff r).mp hr
        simp [Probability.avgOn, hcard, hr, hb]
      · have hb : ¬bad r := fun hb => hr ((hbad_iff r).mpr hb)
        simp [Probability.avgOn, hcard, hr, hb]
    · have hzero : (markedAt R r).card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp hs
      simp [x, hzero]
  have hexceptional' :
      Probability.avg (fun r : Fin m → F => x r * if bad r then (1 : ℝ) else 0) ≤
        ρ * μ := by
    simpa [x, bad, μ, mul_ite] using hexceptional
  have hmassExceptional :
      μ * Probability.avg exceptionalEntry =
        Probability.avg (fun r : Fin m → F =>
          x r * if bad r then (1 : ℝ) else 0) := by
    calc
      μ * Probability.avg exceptionalEntry =
          Probability.avg (fun r : Fin m → F =>
            x r * Probability.avgOn (markedAt R r)
              (fun _ => if ¬RegularIncidence R r then (1 : ℝ) else 0)) := by
        simpa only [μ, x, exceptionalEntry] using
          (meanMarkedCard_mul_avg_prod_eq_avg_normalizedCard_mul_avgOn
            (R := R) hn
            (g := fun r (_ : Fin n × F) =>
              if ¬RegularIncidence R r then (1 : ℝ) else 0))
      _ = Probability.avg (fun r : Fin m → F =>
          x r * if bad r then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext r
        exact hfiberExceptional r
  have hexceptionalEntry : Probability.avg exceptionalEntry ≤ ρ := by
    have hmul : μ * Probability.avg exceptionalEntry ≤ μ * ρ := by
      calc
        μ * Probability.avg exceptionalEntry =
            Probability.avg (fun r : Fin m → F =>
              x r * if bad r then (1 : ℝ) else 0) := hmassExceptional
        _ ≤ ρ * μ := hexceptional'
        _ = μ * ρ := by ring
    exact le_of_mul_le_mul_left hmul hμpos
  have hregularMismatch :
      Probability.avg (paperRegularConditionalMismatch R w) ≤
        3 * (paperRegularizedTruncTester d R).rejProb w := by
    have h := one_third_mul_avg_regularConditionalMismatch_le_paperRejProb
      (d := d) R hn w
    norm_num at h ⊢
    linarith
  calc
    Probability.avg (fun σ : CoveredPointChoice R =>
        Probability.avg (fun i : Fin n =>
          lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
        Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (sampledDisagreement σ)) := Probability.avg_le_avg hlineBase
    _ = Probability.avg fullConditionalMismatch := havgSampled
    _ ≤ Probability.avg (paperRegularConditionalMismatch R w) +
        Probability.avg exceptionalEntry := havgSplit
    _ ≤ 3 * (paperRegularizedTruncTester d R).rejProb w + ρ :=
      add_le_add hregularMismatch hexceptionalEntry

/-- The lower bound on rejection in GS Lemma 3.1: if the function `pointFirstRandomFn R w σ` is
`δ`-close to degree `d` for at most an `η` fraction of choices `σ`, and every `δ`-far function has
sampled-line disagreement at least `δ/32`, then the tester rejects `w` with probability at least
`δ(1 - η)/96 - ρ/3`. -/
theorem paperRegularizedTruncTester_rejProb_lower_bound_of_twoStage
    {R : Fin n → Line F m} (ρ η δ : ℝ) (hn : 0 < n)
    (w : Fin n → Sym F (d + 1)) (hδ : 0 ≤ δ)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m))
    (hclose : Probability.eventProb (fun σ : CoveredPointChoice R =>
        distToLowDegree F m d (pointFirstRandomFn R w σ) < δ) ≤ η)
    (hsample : ∀ f : (Fin m → F) → F,
      δ ≤ distToLowDegree F m d f →
        (1 / 32 : ℝ) * δ ≤
          Probability.avg (fun i : Fin n => lineDisagree d f (R i))) :
    (1 / 96 : ℝ) * δ * (1 - η) - (1 / 3 : ℝ) * ρ ≤
      (paperRegularizedTruncTester d R).rejProb w := by
  have hcovered : Nonempty (CoveredPoint R) := by
    let j : Fin n := ⟨0, hn⟩
    refine ⟨⟨(R j).eval 0, ?_⟩⟩
    exact ⟨⟨j, 0⟩, mem_markedAt.mpr rfl⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (CoveredPoint R) := hcovered
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let bad (σ : CoveredPointChoice R) : Prop :=
    distToLowDegree F m d (pointFirstRandomFn R w σ) < δ
  let sampledAverage (σ : CoveredPointChoice R) : ℝ :=
    Probability.avg (fun i : Fin n => lineDisagree d (pointFirstRandomFn R w σ) (R i))
  have hscale : 0 ≤ (1 / 32 : ℝ) * δ := mul_nonneg (by norm_num) hδ
  have hpoint (σ : CoveredPointChoice R) :
      (1 / 32 : ℝ) * δ * (if ¬bad σ then (1 : ℝ) else 0) ≤ sampledAverage σ := by
    by_cases hbad : bad σ
    · rw [ite_eq_right (not_not.mpr hbad), mul_zero]
      exact Probability.avg_nonneg fun i =>
        lineDisagree_nonneg (pointFirstRandomFn R w σ) (R i)
    · rw [ite_eq_left hbad]
      simpa only [mul_one, sampledAverage] using
        hsample (pointFirstRandomFn R w σ) (le_of_not_gt hbad)
  have htransport :=
    avg_pointFirstSampledLineDisagree_le_three_paperRej_add_exceptional
      (d := d) (R := R) ρ hn w hexceptional
  have hmain :
      (1 / 32 : ℝ) * δ * (1 - η) ≤
        3 * (paperRegularizedTruncTester d R).rejProb w + ρ := by
    calc
      (1 / 32 : ℝ) * δ * (1 - η) ≤
          (1 / 32 : ℝ) * δ * (1 - Probability.eventProb bad) := by
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hclose 1) hscale
      _ = (1 / 32 : ℝ) * δ * Probability.eventProb (fun σ => ¬bad σ) := by
        rw [Probability.eventProb_not_eq_one_sub]
      _ = Probability.avg (fun σ : CoveredPointChoice R =>
            (1 / 32 : ℝ) * δ * (if ¬bad σ then (1 : ℝ) else 0)) := by
        unfold Probability.eventProb
        rw [Probability.avg_mul_left]
        apply congrArg (fun z : ℝ => (1 / 32 : ℝ) * δ * z)
        apply congrArg Probability.avg
        funext σ
        by_cases hbad : bad σ <;> simp [hbad]
      _ ≤ Probability.avg sampledAverage := Probability.avg_le_avg hpoint
      _ ≤ 3 * (paperRegularizedTruncTester d R).rejProb w + ρ := htransport
  linarith

set_option maxHeartbeats 800000 in
/-- GS Lemma 3.1 for the regularized tester, with explicit tail bounds: under the hypotheses
`hfield`, `hfirst`, `hincidence` and `hsampled`, the probability over a uniform line family `R`
that `paperRegularizedTruncTester` fails `RejectsFar` with constants `1/4096` and `γ`, or that the
mass over irregular points is at least `(γ/10) n/|F|^m`, is at most `γ`. Since the queries are
exactly uniform, there is no term for uncovered points. -/
theorem paperRegularized_lemma3_1_of_tail_budget
    {d : ℕ} (γ : ℝ) (hγ : 0 < γ) (hn : 0 < n)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F)
    (hfirst :
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
          Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤
        1 / 2)
    (hincidence :
      ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
          Real.exp (-((1 / 10 : ℝ) *
            ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
        ((γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) ≤ γ / 3)
    (hsampled :
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
          Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3) :
    Probability.eventProb (fun R : Fin n → Line F m =>
      ¬ (paperRegularizedTruncTester d R).RejectsFar
          (truncCodewords d R) (1 / 4096) γ ∨
        (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
          Probability.avg (fun r : Fin m → F =>
            let x := ((markedAt R r).card : ℝ) / Fintype.card F
            if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
              then x else 0)) ≤ γ := by
  let ρ : ℝ := γ / 10
  let incidenceBad (R : Fin n → Line F m) : Prop :=
    ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0)
  let sampledBad (R : Fin n → Line F m) : Prop :=
    ∃ f : (Fin m → F) → F,
      γ ≤ distToLowDegree F m d f ∧
        ∑ i : Fin n, lineDisagree d f (R i) <
          (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hIncidenceProb : Probability.eventProb incidenceBad ≤ γ / 3 := by
    dsimp [incidenceBad]
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let x := ((markedAt R r).card : ℝ) / Fintype.card F
              if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
                then x else 0)) ≤
          ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
            Real.exp (-((1 / 10 : ℝ) *
              ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
            (ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :=
        randomLines_exceptionalIncidenceMass_tail_le (n := n) ρ hρ hn
      _ ≤ γ / 3 := by
        simpa [ρ] using hincidence
  have hSampleProb : Probability.eventProb sampledBad ≤ γ / 3 := by
    dsimp [sampledBad]
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ∃ f : (Fin m → F) → F,
            γ ≤ distToLowDegree F m d f ∧
              ∑ i : Fin n, lineDisagree d f (R i) <
                (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)) ≤
          (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
            Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) :=
        randomLines_exists_far_relative_lineDisagree_le
          (n := n) (d := d) γ hγ.le hfield
      _ ≤ γ / 3 := hsampled
  have hbadProb :
      Probability.eventProb (fun R : Fin n → Line F m =>
        incidenceBad R ∨ sampledBad R) ≤ γ := by
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          incidenceBad R ∨ sampledBad R) ≤
          Probability.eventProb incidenceBad + Probability.eventProb sampledBad :=
        Probability.eventProb_or_le _ _
      _ ≤ γ / 3 + γ / 3 := add_le_add hIncidenceProb hSampleProb
      _ ≤ γ := by linarith
  have hdF : d ≤ Fintype.card F := by
    have hfieldNat : 8192 * d ≤ Fintype.card F := by
      exact_mod_cast hfield
    omega
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hratio : (d : ℝ) / Fintype.card F ≤ 1 / 8192 := by
    apply (div_le_iff₀ hqpos).2
    nlinarith [hfield]
  have hfactor : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) / Fintype.card F := by
    nlinarith [hratio]
  have hgoodReject (R : Fin n → Line F m)
      (hR : ¬(incidenceBad R ∨ sampledBad R)) :
      (paperRegularizedTruncTester d R).RejectsFar
        (truncCodewords d R) (1 / 4096) γ := by
    have hincGood : ¬incidenceBad R := by
      intro h
      exact hR (Or.inl h)
    have hsampleGood : ¬sampledBad R := by
      intro h
      exact hR (Or.inr h)
    have hIncidence :
        Probability.avg (fun r : Fin m → F =>
          let x := ((markedAt R r).card : ℝ) / Fintype.card F
          if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
            then x else 0) ≤
          ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
      apply le_of_not_ge
      intro hbad
      exact hincGood hbad
    intro w
    let D : ℝ := PCP.RobustLTC.distanceToCode (truncCodewords d R) w
    have hDnonneg : 0 ≤ D := by
      dsimp [D]
      exact PCP.RobustLTC.distanceToCode_nonneg _ _
    change (1 / 4096 : ℝ) * D - γ ≤
      (paperRegularizedTruncTester d R).rejProb w
    by_cases hsmall : D ≤ 4096 * γ
    · have hrej : 0 ≤ (paperRegularizedTruncTester d R).rejProb w :=
        Probability.eventProb_nonneg _
      nlinarith
    · have hDlarge : 4096 * γ < D := lt_of_not_ge hsmall
      let δ : ℝ := (1 / 2 : ℝ) * (2 / 3 : ℝ) *
        ((1 - (d : ℝ) / Fintype.card F) * D - ρ)
      have hAD :
          (1 / 2 : ℝ) * D ≤ (1 - (d : ℝ) / Fintype.card F) * D :=
        mul_le_mul_of_nonneg_right hfactor hDnonneg
      have hgap : 3 * γ ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        dsimp [ρ]
        nlinarith [hAD, hDlarge]
      have hgapOne : γ ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        nlinarith [hgap]
      have hδfloor : γ ≤ δ := by
        dsimp [δ]
        nlinarith [hgap]
      have hδ : 0 ≤ δ := hγ.le.trans hδfloor
      have hρD : ρ ≤ D / 4 := by
        dsimp [ρ]
        nlinarith [hDlarge, hγ]
      have hADgap : D / 4 ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        nlinarith [hAD, hρD]
      have hδD : D / 12 ≤ δ := by
        dsimp [δ]
        nlinarith [hADgap]
      have hcloseBase :=
        pointFirstRandomFn_distToLowDegree_lowerTail_le_of_exceptionalIncidenceMass
          (R := R) ρ hn hdF w hIncidence
      have htailCompare :
          (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
              Real.exp (-((1 / 10 : ℝ) * ((2 / 3 : ℝ) *
                ((1 - (d : ℝ) / Fintype.card F) * D - ρ)) *
                (Fintype.card (Fin m → F) : ℝ))) ≤
            (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
              Real.exp (-((1 / 15 : ℝ) * γ *
                (Fintype.card F : ℝ) ^ m)) := by
        have hcardFn : (Fintype.card (Fin m → F) : ℝ) =
            (Fintype.card F : ℝ) ^ m := by
          simp
        rw [hcardFn]
        have hqpowNonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by positivity
        have hscaled : γ * (Fintype.card F : ℝ) ^ m ≤
            ((1 - (d : ℝ) / Fintype.card F) * D - ρ) *
              (Fintype.card F : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hgapOne hqpowNonneg
        have hexp :
            Real.exp (-((1 / 10 : ℝ) * ((2 / 3 : ℝ) *
                ((1 - (d : ℝ) / Fintype.card F) * D - ρ)) *
                (Fintype.card (Fin m → F) : ℝ))) ≤
              Real.exp (-((1 / 15 : ℝ) * γ *
                (Fintype.card F : ℝ) ^ m)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hscaled]
        simpa [hcardFn] using mul_le_mul_of_nonneg_left hexp (by positivity)
      have hclose :
          Probability.eventProb (fun σ : CoveredPointChoice R =>
            distToLowDegree F m d (pointFirstRandomFn R w σ) < δ) ≤ 1 / 2 := by
        have hclose' := hcloseBase.trans (htailCompare.trans hfirst)
        simpa [D, δ] using hclose'
      have hsampleDelta : ∀ f : (Fin m → F) → F,
          δ ≤ distToLowDegree F m d f →
            (1 / 32 : ℝ) * δ ≤
              Probability.avg (fun i : Fin n => lineDisagree d f (R i)) := by
        intro f hf
        have hfgamma : γ ≤ distToLowDegree F m d f := hδfloor.trans hf
        have hnot : ¬(∑ i : Fin n, lineDisagree d f (R i) <
            (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)) := by
          intro hsum
          apply hsampleGood
          exact ⟨f, hfgamma, hsum⟩
        have hsumge :
            (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ) ≤
              ∑ i : Fin n, lineDisagree d f (R i) := le_of_not_gt hnot
        have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
        have havg :
            (1 / 32 : ℝ) * distToLowDegree F m d f ≤
              Probability.avg (fun i : Fin n => lineDisagree d f (R i)) := by
          rw [Probability.avg_fin_eq_sum_div]
          exact (le_div_iff₀ hnreal).2 hsumge
        nlinarith
      have hdet := paperRegularizedTruncTester_rejProb_lower_bound_of_twoStage
        (R := R) ρ (1 / 2 : ℝ) δ hn w hδ hIncidence hclose hsampleDelta
      have htarget :
          (1 / 4096 : ℝ) * D - γ ≤
            (1 / 96 : ℝ) * δ * (1 - (1 / 2 : ℝ)) - (1 / 3 : ℝ) * ρ := by
        dsimp [ρ]
        nlinarith [hδD, hγ]
      exact htarget.trans hdet
  apply (Probability.eventProb_mono ?_).trans hbadProb
  intro R hbad
  rcases hbad with hreject | hincidence
  · by_contra hgood
    exact hreject (hgoodReject R hgood)
  · exact Or.inl (by simpa [incidenceBad, ρ] using hincidence)

/-- For degree `d = m^m` and the field-size hypotheses, there is a line count `n` within `1` of
GS's `truncLength (320/γ) |F| m` and a family of `n` lines for which `paperRegularizedTruncTester`
satisfies `RejectsFar` with constants `1/4096` and `γ`, and the mass over irregular points is at
most `(γ/10) n/|F|^m`. -/
theorem paperScale_good_paperRegularizedTruncTester_of_card_bounds
    (γ : ℝ) (hγ : 0 < γ) (hγ34 : γ < 3 / 4) (m : ℕ)
    (hqLarge : (135 / γ ^ 2 : ℝ) ≤ Fintype.card F)
    (hqExp : Real.exp (γ / 320) ≤ Fintype.card F)
    (hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card F)
    (hfirst :
      (Fintype.card F : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧
      truncLength (320 / γ) (Fintype.card F) m ≤ (n : ℝ) ∧
      (n : ℝ) ≤ truncLength (320 / γ) (Fintype.card F) m + 1 ∧
      ∃ R : Fin n → Line F m,
        (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
            (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∧
          Probability.avg (fun r : Fin m → F =>
            let z := ((markedAt R r).card : ℝ) / Fintype.card F
            if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
              then z else 0) ≤
            (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
  let q : ℕ := Fintype.card F
  have hqTwo : (2 : ℝ) ≤ (q : ℝ) := by
    have htwo : (2 : ℝ) ≤ 135 / γ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
      have hγsq : γ ^ 2 ≤ γ := by nlinarith [hγ, hγ34]
      nlinarith [hγsq]
    exact htwo.trans (by simpa [q] using hqLarge)
  have hlogq : γ / 320 ≤ Real.log (q : ℝ) := by
    have hmono := Real.log_le_log (Real.exp_pos (γ / 320))
      (by simpa [q] using hqExp)
    simpa using hmono
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCten : (1 : ℝ) ≤ C / 10 := by
    dsimp [C]
    have h : (1 : ℝ) ≤ 32 / γ := by
      apply (le_div_iff₀ hγ).mpr
      nlinarith [hγ34]
    calc
      (1 : ℝ) ≤ 32 / γ := h
      _ = (320 / γ) / 10 := by ring
  have hCLog : (1 : ℝ) ≤ C * Real.log (q : ℝ) := by
    calc
      (1 : ℝ) = C * (γ / 320) := by
        dsimp [C]
        field_simp
      _ ≤ C * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq hC.le
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hqTwo
  have hqMpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let n : ℕ := ⌈truncLength C q m⌉₊
  have htruncPos : 0 < truncLength C q m := by
    unfold truncLength
    exact mul_pos (mul_pos hC hqMpos) (by linarith [hlogq])
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.ceil_pos.mpr htruncPos
  have hnLower : truncLength C q m ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ truncLength C q m + 1 := by
    dsimp [n]
    exact (Nat.ceil_lt_add_one htruncPos.le).le
  let x : ℝ := (n : ℝ) / (q : ℝ) ^ m
  have hxLower : C * Real.log (q : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hqMpos).mpr
    calc
      C * Real.log (q : ℝ) * (q : ℝ) ^ m = truncLength C q m := by
        unfold truncLength
        ring
      _ ≤ (n : ℝ) := hnLower
  have hxOne : (1 : ℝ) ≤ x := hCLog.trans hxLower
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxOne
  have hscaled : Real.log (q : ℝ) ≤ x / 10 := by
    have hCLogTen : Real.log (q : ℝ) ≤ (C / 10) * Real.log (q : ℝ) :=
      by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hCten (le_of_lt (by linarith [hlogq])))
    have hxscaled : (C / 10) * Real.log (q : ℝ) ≤ x / 10 := by
      nlinarith [hxLower]
    exact hCLogTen.trans hxscaled
  have hexpNeg : Real.exp (-x / 10) ≤ (q : ℝ)⁻¹ := by
    have harg : -x / 10 ≤ -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-x / 10) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr harg
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
  have hinvQ : (q : ℝ)⁻¹ ≤ γ ^ 2 / 135 := by
    calc
      (q : ℝ)⁻¹ = 1 / (q : ℝ) := by simp [one_div]
      _ ≤ 1 / (135 / γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 135 / γ ^ 2)
          (by simpa [q] using hqLarge)
      _ = γ ^ 2 / 135 := by field_simp
  have hincidence :
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
          ((γ / 10) * x) ≤ γ / 3 := by
    have hratio : (2 * x + 5 / 2) / x ≤ (9 / 2 : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      nlinarith [hxOne]
    have hrewrite :
        ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := by
      field_simp [hγ.ne', hxpos.ne']
    calc
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := hrewrite
      _ ≤ (10 / γ) * (9 / 2) * Real.exp (-x / 10) := by gcongr
      _ = (45 / γ) * Real.exp (-x / 10) := by ring
      _ ≤ (45 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (45 / γ) * (q : ℝ)⁻¹ ≤ (45 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ = γ / 3 := by field_simp; ring
  have hsampled :
      (q : ℝ) ^ (q ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤
        γ / 3 := by
    have hqpowExp : (q : ℝ) ^ (q ^ m) =
        Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
      congr 1
      ring
    have hnSample : (q ^ m : ℕ) * Real.log (q : ℝ) ≤
        (1 / 160 : ℝ) * γ * (n : ℝ) - Real.log (q : ℝ) := by
      have hqmOne : (1 : ℝ) ≤ (q : ℝ) ^ m := by
        have hqOne : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
        exact (one_le_pow₀ hqOne : (1 : ℝ) ≤ (q : ℝ) ^ m)
      have hqmlog : Real.log (q : ℝ) ≤ (q ^ m : ℕ) * Real.log (q : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := by
          linarith [hlogq, hγ]
        have hqlog := mul_le_mul_of_nonneg_right hqmOne hlogqNonneg
        simpa only [one_mul, hcast] using hqlog
      have hnC : C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤ (n : ℝ) := by
        simpa [truncLength] using hnLower
      have hgammaC : (2 : ℝ) = (1 / 160 : ℝ) * γ * C := by
        dsimp [C]
        field_simp
        norm_num
      have hmain : (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        calc
          (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) =
              (1 / 160 : ℝ) * γ *
                (C * (q : ℝ) ^ m * Real.log (q : ℝ)) := by
            rw [hgammaC]
            ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
      have hmain' : (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        calc
          (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) =
              (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) := by
            rw [hcast]
            ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) := hmain
      have hsum : (q ^ m : ℕ) * Real.log (q : ℝ) + Real.log (q : ℝ) ≤
          2 * ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
        nlinarith [hqmlog]
      have hsum' := hsum.trans hmain'
      linarith
    rw [hqpowExp, ← Real.exp_add]
    have hwhole :
        (q ^ m : ℕ) * Real.log (q : ℝ) -
            (1 / 160 : ℝ) * γ * (n : ℝ) ≤ -Real.log (q : ℝ) := by
      linarith
    calc
      Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ) -
          (1 / 160 : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr hwhole
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
      _ ≤ γ ^ 2 / 135 := hinvQ
      _ ≤ γ / 3 := by nlinarith [hγ]
  have hbad := paperRegularized_lemma3_1_of_tail_budget
    (F := F) (m := m) (d := m ^ m) (n := n)
    γ hγ hnpos hfield hfirst
      (by simpa [q, x] using hincidence)
      (by simpa [q] using hsampled)
  have hgood : ∃ R : Fin n → Line F m,
      (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∧
        Probability.avg (fun r : Fin m → F =>
          let z := ((markedAt R r).card : ℝ) / Fintype.card F
          if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
            then z else 0) ≤
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
    by_contra hnone
    have hnone' : ∀ R : Fin n → Line F m,
        ¬(paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
            (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0) := by
      intro R
      by_cases hreject : (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ
      · right
        by_contra hlt
        apply hnone
        exact ⟨R, hreject, le_of_not_ge hlt⟩
      · exact Or.inl hreject
    have hbadOne : Probability.eventProb (fun R : Fin n → Line F m =>
        ¬(paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
            (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0)) = 1 := by
      calc
        _ = Probability.eventProb (fun _R : Fin n → Line F m => True) := by
          apply congrArg Probability.eventProb
          funext R
          exact propext ⟨fun _ => True.intro, fun _ => hnone' R⟩
        _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
    rw [hbadOne] at hbad
    nlinarith [hγ34]
  refine ⟨n, hnpos, ?_, ?_, hgood⟩
  · simpa [C, q] using hnLower
  · simpa [C, q] using hnUpper

end

end
end PCP.GoldreichSudan
