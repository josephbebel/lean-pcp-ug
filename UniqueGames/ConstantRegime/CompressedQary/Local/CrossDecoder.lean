import UniqueGames.ConstantRegime.CompressedQary.Local.DecoderInterfaces
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging
import UniqueGames.LongCodeMOO.Zeta.Truncation
import Mathlib.Basic.Complex.BigOperators

/-!
# UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

Cross-edge local quotient-table acceptance for the compressed verifier route.

The star/cloud local quotient value contains endpoint self-tests, so it is not the right local
surface for a small simultaneous compatible-pair decoder.  This file isolates the transported
two-query cross value and proves the generic decoder bridge from the Fourier-overlap theorem
for cross acceptance.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Transport a quotient-table by the quotient-label coordinate permutation. -/
def localQuotientTransportTable
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t : LongCodeFunc q R) : LongCodeFunc q R :=
  fun x => t (longCodePermutePoint (q := q) (R := R) (localQuotientTransportFin ιA θ) x)

@[simp]
theorem localQuotientTransportTable_dictator_compatible
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A) (a : A) :
    localQuotientTransportTable (q := q) ιA θ
        (localQuotientDictator (q := q) ιA (θ a))
      =
    localQuotientDictator (q := q) ιA a := by
  ext x
  simpa [localQuotientTransportTable, localQuotientDictator, localQuotientTransportFin_apply]
    using longCodeDictator_covariant
      (q := q) (R := R) (localQuotientTransportFin ιA θ) (ιA a) x

@[simp]
theorem localQuotientTransportTable_symm_transport
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t : LongCodeFunc q R) :
    localQuotientTransportTable (q := q) ιA θ
        (localQuotientTransportTable (q := q) ιA θ.symm t)
      =
    t := by
  ext x
  have hpoint :
      longCodePermutePoint (q := q) (R := R) (localQuotientTransportFin ιA θ.symm)
          (longCodePermutePoint (q := q) (R := R) (localQuotientTransportFin ιA θ) x)
        =
      x := by
    funext j
    simp [longCodePermutePoint, localQuotientTransportFin]
  simp [localQuotientTransportTable, hpoint]

/-- Transporting a folded quotient table preserves foldedness. -/
theorem localQuotientTransportTable_folded
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t : LongCodeFunc q R)
    (ht : LongCodeFolded t) :
    LongCodeFolded (q := q) (R := R) (localQuotientTransportTable (q := q) ιA θ t) := by
  intro x c
  unfold localQuotientTransportTable
  have hpoint :
      longCodePermutePoint (q := q) (R := R) (localQuotientTransportFin ιA θ)
          (x + longCodeConstPoint (q := q) (R := R) c)
        =
      longCodePermutePoint (q := q) (R := R) (localQuotientTransportFin ιA θ) x +
        longCodeConstPoint (q := q) (R := R) c := by
    funext j
    simp [longCodePermutePoint, longCodeConstPoint]
  rw [hpoint, ht]

@[simp]
theorem longCodeFiber_localQuotientTransportTable
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t : LongCodeFunc q R) (b : LongCodeValue q) :
    longCodeFiber (localQuotientTransportTable (q := q) ιA θ t) b
      =
    longCodePermuteRealFunc (q := q) (R := R) (localQuotientTransportFin ιA θ)
      (longCodeFiber t b) := by
  ext x
  rfl

/-- Low-degree fiber influences transform covariantly under quotient-table transport. -/
theorem longCodeLowDegreeInfluence_localQuotientTransportTable
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (L : ℕ) (t : LongCodeFunc q R) (b : LongCodeValue q) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t) b) i
      =
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeFiber t b) (localQuotientTransportFin ιA θ i) := by
  rw [longCodeFiber_localQuotientTransportTable]
  exact longCodeLowDegreeInfluence_permute
    (q := q) (R := R) (localQuotientTransportFin ιA θ) L (longCodeFiber t b) i

/-- Cross-edge quotient-table acceptance: compare the left table with the transported right table. -/
def localQuotientCrossAcceptance
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeInner (q := q) (R := R)
      (longCodeFiber t0 a)
      (longCodeNoise (q := q) (R := R) ρ
        (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a))

/-- Low-degree decoding score at one coordinate. -/
def localQuotientDecodeScore
    {q R : ℕ} [NeZero q]
    (L : ℕ) (t : LongCodeFunc q R) (i : Fin R) : ℝ :=
  Real.sqrt
    (∑ a : LongCodeValue q,
      longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i)

/-- Transported overlap of low-degree decoding scores. -/
def localQuotientOverlapScore
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (L : ℕ) (t0 t1 : LongCodeFunc q R) : ℝ :=
  ∑ a : A,
    localQuotientDecodeScore (q := q) L t0 (ιA a) *
      localQuotientDecodeScore (q := q) L t1 (ιA (θ a))

/-- Threshold decoder induced by low-degree quotient-coordinate scores. -/
def localQuotientScoreDecode
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (L : ℕ) (κ : ℝ)
    (t : LongCodeFunc q R) : Finset A :=
  (Finset.univ : Finset A).filter
    fun a : A => κ ≤ localQuotientDecodeScore (q := q) L t (ιA a)

/-- The cross acceptance is exactly the standard long-code acceptance when both endpoint tables agree. -/
theorem localQuotientCrossAcceptance_self_eq_longCodeAcceptance
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t : LongCodeFunc q R) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ t
        (localQuotientTransportTable (q := q) ιA θ.symm t)
      =
    longCodeAcceptance (q := q) (R := R) ρ t := by
  classical
  unfold localQuotientCrossAcceptance
  rw [localQuotientTransportTable_symm_transport]
  rw [← longCodeAcceptance_eq_sum_inner_fiber_noise]

/-- Cross acceptance is nonnegative for noise parameters in `[0, 1]`. -/
theorem localQuotientCrossAcceptance_nonneg
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 := by
  unfold localQuotientCrossAcceptance longCodeInner longCodeNoise
  apply Finset.sum_nonneg
  intro a _ha
  refine Probability.avg_nonneg ?_
  intro x
  apply mul_nonneg
  · unfold longCodeFiber
    split_ifs <;> positivity
  · apply Finset.sum_nonneg
    intro y _hy
    exact mul_nonneg
      (longCodeKernel_nonneg_of_unitInterval hρ x y)
      (by
        unfold longCodeFiber
        split_ifs <;> positivity)

/-- Cross-fiber overlap is an equality indicator, hence bounded by one. -/
theorem sum_longCodeFiber_cross_mul_le_one
    {q R : ℕ} [NeZero q] (F G : LongCodeFunc q R)
    (x y : LongCodePoint q R) :
    ∑ a : LongCodeValue q, longCodeFiber F a x * longCodeFiber G a y ≤ 1 := by
  rw [← longCodeEqIndicator_eq_sum_crossFibers (q := q) (R := R) F G x y]
  split_ifs <;> norm_num

/-- Cross acceptance is at most one for noise parameters in `[0, 1]`. -/
theorem localQuotientCrossAcceptance_le_one
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 ≤ 1 := by
  unfold localQuotientCrossAcceptance longCodeInner longCodeNoise
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun x : LongCodePoint q R =>
          longCodeFiber t0 a x *
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y *
          ∑ a : LongCodeValue q,
            longCodeFiber t0 a x *
              longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
        rw [sum_avg_eq_avg_sum]
        apply avg_congr
        intro x
        calc
          ∑ a : LongCodeValue q,
              longCodeFiber t0 a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y
            =
          ∑ a : LongCodeValue q,
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                (longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
              apply Finset.sum_congr rfl
              intro a _ha
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _hy
              ring
          _ =
          ∑ y : LongCodePoint q R,
            ∑ a : LongCodeValue q,
              longCodeKernel (q := q) (R := R) ρ x y *
                (longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y) := by
              rw [Finset.sum_comm]
          _ =
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              ∑ a : LongCodeValue q,
                longCodeFiber t0 a x *
                  longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y := by
              apply Finset.sum_congr rfl
              intro y _hy
              rw [Finset.mul_sum]
    _ ≤ Probability.avg (fun _x : LongCodePoint q R => (1 : ℝ)) := by
        refine Probability.avg_le_avg ?_
        intro x
        calc
          ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                ∑ a : LongCodeValue q,
                  longCodeFiber t0 a x *
                    longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) a y
            ≤
          ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y * 1 := by
              apply Finset.sum_le_sum
              intro y _hy
              exact mul_le_mul_of_nonneg_left
                (sum_longCodeFiber_cross_mul_le_one
                  (q := q) (R := R) t0
                  (localQuotientTransportTable (q := q) ιA θ t1) x y)
                (longCodeKernel_nonneg_of_unitInterval hρ x y)
          _ = 1 := by
              simp [sum_longCodeKernel_eq_one (q := q) (R := R) ρ x]
    _ = 1 := by
        exact avg_const (α := LongCodePoint q R) (c := (1 : ℝ))

/-- Compatible honest dictators have exactly the standard dictator cross-acceptance. -/
theorem localQuotientCrossAcceptance_honest_dictators_eq
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (a : A) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ
      (localQuotientDictator (q := q) ιA a)
      (localQuotientDictator (q := q) ιA (θ a))
      =
    (1 / q : ℝ) + ρ * (1 - 1 / q) := by
  rw [localQuotientCrossAcceptance, localQuotientTransportTable_dictator_compatible]
  rw [← longCodeAcceptance_eq_sum_inner_fiber_noise]
  change
    longCodeAcceptance (q := q) (R := R) ρ
        (longCodeDictator (q := q) (R := R) (ιA a))
      =
    (1 / q : ℝ) + ρ * (1 - 1 / q)
  rw [longCodeAcceptance_dictator_eq]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp [hq]
  ring

/-- The standard nonconstant mass factor for a `q`-ary partition is nonnegative. -/
theorem one_sub_inv_natCast_nonneg_of_neZero (q : ℕ) [NeZero q] :
    0 ≤ (1 : ℝ) - 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ge_one : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_neZero q)
  have hinv_le_one : (1 : ℝ) / q ≤ 1 := by
    rw [div_le_iff₀ hq_pos]
    nlinarith
  linarith

/-- Low-degree influences are finite sums of squared Fourier masses. -/
theorem longCodeLowDegreeInfluence_nonneg_crossDecoder
    {q R : ℕ} [NeZero q] (L : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) L h i := by
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _

/-- Folded fiber partitions have exact total nonconstant Fourier/variance mass `1 - 1/q`. -/
theorem sum_longCodeVariance_fibers_eq_one_sub_inv
    {q R : ℕ} [NeZero q] (t : LongCodeFunc q R) (ht : LongCodeFolded t) :
    ∑ b : LongCodeValue q, longCodeVariance (longCodeFiber t b)
      =
    1 - 1 / (q : ℝ) := by
  classical
  have hmean :
      ∀ b : LongCodeValue q, longCodeMean (longCodeFiber t b) = 1 / (q : ℝ) := by
    intro b
    exact avg_longCodeFiber_eq_inv (q := q) (R := R) ht b
  have hvar :
      ∀ b : LongCodeValue q,
        longCodeVariance (longCodeFiber t b) =
          (1 / (q : ℝ)) - (1 / (q : ℝ)) ^ 2 := by
    intro b
    unfold longCodeVariance
    have hsquare :
        Probability.avg (fun x : LongCodePoint q R => (longCodeFiber t b x) ^ 2)
          =
        longCodeMean (longCodeFiber t b) := by
      unfold longCodeMean
      refine avg_congr ?_
      intro x
      unfold longCodeFiber
      split_ifs <;> norm_num
    rw [hsquare, hmean b]
  calc
    ∑ b : LongCodeValue q, longCodeVariance (longCodeFiber t b)
      =
    ∑ _b : LongCodeValue q, ((1 / (q : ℝ)) - (1 / (q : ℝ)) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        exact hvar b
    _ = 1 - 1 / (q : ℝ) := by
        have hq_pos : (0 : ℝ) < q := by
          exact_mod_cast Nat.pos_of_neZero q
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hq_ne]

/-- The fiber indicators of a dictator have total nonconstant mass `1 - 1/q`. -/
theorem sum_longCodeVariance_dictator_fibers_eq
    {q R : ℕ} [NeZero q] (i : Fin R) :
    ∑ b : LongCodeValue q,
        longCodeVariance (longCodeFiber (longCodeDictator (q := q) (R := R) i) b)
      =
    1 - 1 / (q : ℝ) := by
  classical
  have hmean :
      ∀ b : LongCodeValue q,
        longCodeMean (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) =
          1 / (q : ℝ) := by
    intro b
    exact avg_longCodeFiber_eq_inv
      (q := q) (R := R) (longCodeDictator_folded (q := q) (R := R) i) b
  have hvar :
      ∀ b : LongCodeValue q,
        longCodeVariance (longCodeFiber (longCodeDictator (q := q) (R := R) i) b)
          =
        (1 / (q : ℝ)) - (1 / (q : ℝ)) ^ 2 := by
    intro b
    unfold longCodeVariance
    have hsquare :
        Probability.avg (fun x : LongCodePoint q R =>
            (longCodeFiber (longCodeDictator (q := q) (R := R) i) b x) ^ 2)
          =
        longCodeMean (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) := by
      unfold longCodeMean
      refine avg_congr ?_
      intro x
      unfold longCodeFiber
      split_ifs <;> norm_num
    rw [hsquare, hmean b]
  calc
    ∑ b : LongCodeValue q,
        longCodeVariance (longCodeFiber (longCodeDictator (q := q) (R := R) i) b)
      =
    ∑ _b : LongCodeValue q, ((1 / (q : ℝ)) - (1 / (q : ℝ)) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        exact hvar b
    _ = 1 - 1 / (q : ℝ) := by
        have hq_pos : (0 : ℝ) < q := by
          exact_mod_cast Nat.pos_of_neZero q
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hq_ne]

/--
Fourier cancellation from coordinate-fiber invariance.

If `h` is unchanged by resampling coordinate `j`, then characters using `j` are orthogonal to it.
-/
theorem longCodeFourierCoeffReal_eq_zero_of_update_invariant
    {q R : ℕ} [NeZero q] (j : Fin R)
    (h : LongCodeRealFunc q R) (α : LongCodePoint q R)
    (hαj : α j ≠ 0)
    (hinv : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      h (Function.update x j a) = h x) :
    longCodeFourierCoeffReal (q := q) (R := R) h α = 0 := by
  classical
  unfold longCodeFourierCoeffReal longCodeFourierCoeff longCodeComplexify
  let S : ℂ :=
    ∑ x : LongCodePoint q R, (h x : ℂ) * conj (longCodeChar (q := q) α x)
  have hchar_sum_zero :
      ∀ x : LongCodePoint q R,
        ∑ a : LongCodeValue q, conj (longCodeChar (q := q) α (Function.update x j a)) = 0 := by
    intro x
    have havg :=
      avg_longCodeChar_update_eq_zero_of_coord_ne_zero
        (q := q) (R := R) j (x := x) hαj
    have hcard_ne : ((Fintype.card (LongCodeValue q) : ℂ)) ≠ 0 := by
      have hcard_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
        simpa [LongCodeValue] using (NeZero.ne q)
      exact_mod_cast hcard_nat
    have hsum :
        ∑ a : LongCodeValue q, longCodeChar (q := q) α (Function.update x j a) = 0 := by
      have hmul :
          ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
              ∑ a : LongCodeValue q, longCodeChar (q := q) α (Function.update x j a) = 0 :=
        havg
      have hinvcard : ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) ≠ 0 := inv_ne_zero hcard_ne
      rcases mul_eq_zero.mp hmul with hzero | hzero
      · exact False.elim (hinvcard hzero)
      · exact hzero
    simpa [map_sum] using congrArg conj hsum
  have hpair_zero :
      ∑ p : LongCodePoint q R × LongCodeValue q,
        (h (Function.update p.1 j p.2) : ℂ) *
          conj (longCodeChar (q := q) α (Function.update p.1 j p.2)) = 0 := by
    calc
      ∑ p : LongCodePoint q R × LongCodeValue q,
          (h (Function.update p.1 j p.2) : ℂ) *
            conj (longCodeChar (q := q) α (Function.update p.1 j p.2))
        =
      ∑ x : LongCodePoint q R,
        ∑ a : LongCodeValue q,
          (h (Function.update x j a) : ℂ) *
            conj (longCodeChar (q := q) α (Function.update x j a)) := by
          rw [Fintype.sum_prod_type]
      _ =
      ∑ x : LongCodePoint q R,
        ∑ a : LongCodeValue q,
          (h x : ℂ) * conj (longCodeChar (q := q) α (Function.update x j a)) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [hinv x a]
      _ =
      ∑ x : LongCodePoint q R,
        (h x : ℂ) *
          ∑ a : LongCodeValue q, conj (longCodeChar (q := q) α (Function.update x j a)) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.mul_sum]
      _ = 0 := by
          simp [hchar_sum_zero]
  have hpair_equiv :
      ∑ p : LongCodePoint q R × LongCodeValue q,
        (h (Function.update p.1 j p.2) : ℂ) *
          conj (longCodeChar (q := q) α (Function.update p.1 j p.2))
        =
      ∑ p : LongCodePoint q R × LongCodeValue q,
        (h p.1 : ℂ) * conj (longCodeChar (q := q) α p.1) := by
    exact Fintype.sum_equiv
      (longCodeCoordUpdateEquiv (q := q) (R := R) j)
      (fun p : LongCodePoint q R × LongCodeValue q =>
        (h (Function.update p.1 j p.2) : ℂ) *
          conj (longCodeChar (q := q) α (Function.update p.1 j p.2)))
      (fun p : LongCodePoint q R × LongCodeValue q =>
        (h p.1 : ℂ) * conj (longCodeChar (q := q) α p.1))
      (by
        intro p
        simp [longCodeCoordUpdateEquiv])
  have hpair_card :
      ∑ p : LongCodePoint q R × LongCodeValue q,
        (h p.1 : ℂ) * conj (longCodeChar (q := q) α p.1)
        =
      (Fintype.card (LongCodeValue q) : ℂ) * S := by
    rw [Fintype.sum_prod_type]
    simp [S, LongCodeValue, ZMod.card, Finset.mul_sum, mul_left_comm]
  have hcard_ne : ((Fintype.card (LongCodeValue q) : ℂ)) ≠ 0 := by
    have hcard_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
      simpa [LongCodeValue] using (NeZero.ne q)
    exact_mod_cast hcard_nat
  have hS : S = 0 := by
    have hmul : (Fintype.card (LongCodeValue q) : ℂ) * S = 0 := by
      rw [← hpair_card, ← hpair_equiv]
      exact hpair_zero
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · exact False.elim (hcard_ne hzero)
    · exact hzero
  simp [S, hS]

/-- A frequency whose support is contained in one coordinate has degree at most one. -/
theorem longCodeDegree_le_one_of_zero_off_coord
    {q R : ℕ} [NeZero q] (i : Fin R) (α : LongCodePoint q R)
    (hzero : ∀ j : Fin R, j ≠ i → α j = 0) :
    longCodeDegree (q := q) α ≤ 1 := by
  unfold longCodeDegree longCodeSupport
  rw [Finset.card_le_one]
  intro j hj k hk
  have hjnz : α j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hknz : α k ≠ 0 := (Finset.mem_filter.mp hk).2
  by_cases hji : j = i
  ·
    by_cases hki : k = i
    · exact hji.trans hki.symm
    · exact False.elim (hknz (hzero k hki))
  · exact False.elim (hjnz (hzero j hji))

/-- If a frequency has degree above one and uses `i`, then it also uses another coordinate. -/
theorem exists_ne_coord_nonzero_of_one_lt_longCodeDegree
    {q R : ℕ} [NeZero q] (i : Fin R) {α : LongCodePoint q R}
    (hdeg : 1 < longCodeDegree (q := q) α) :
    ∃ j : Fin R, j ≠ i ∧ α j ≠ 0 := by
  by_contra hnone
  have hzero : ∀ j : Fin R, j ≠ i → α j = 0 := by
    intro j hji
    by_contra hαj
    exact hnone ⟨j, hji, hαj⟩
  have hle := longCodeDegree_le_one_of_zero_off_coord (q := q) (R := R) i α hzero
  omega

/-- A dictator fiber has zero Fourier coefficient on every off-dictator coordinate. -/
theorem longCodeFourierCoeffReal_dictator_fiber_eq_zero_of_ne_coord
    {q R : ℕ} [NeZero q] {i j : Fin R}
    (hji : j ≠ i) (b : LongCodeValue q) {α : LongCodePoint q R}
    (hαj : α j ≠ 0) :
    longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) α = 0 := by
  refine longCodeFourierCoeffReal_eq_zero_of_update_invariant
    (q := q) (R := R) j
    (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) α hαj ?_
  intro x a
  have hij : i ≠ j := hji.symm
  unfold longCodeFiber longCodeDictator
  simp [Function.update, hij]

/-- For a dictator fiber, all nonconstant Fourier mass is degree-one mass at the dictator coordinate. -/
theorem longCodeLowDegreeInfluence_dictator_fiber_eq_variance
    {q R : ℕ} [NeZero q] (L : ℕ) (hL : 1 ≤ L)
    (i : Fin R) (b : LongCodeValue q) :
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) i
      =
    longCodeVariance (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  let T : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0
  let w : LongCodePoint q R → ℝ := fun α =>
    Complex.normSq
      (longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) α)
  have hsub : S ⊆ T := by
    intro α hα
    have hαi : α i ≠ 0 := (Finset.mem_filter.mp hα).2.1
    simp [T]
    intro hzero
    exact hαi (by simp [hzero])
  have hsum : Finset.sum S w = Finset.sum T w := by
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro α hα
      have hαT : α ∈ T := (Finset.mem_sdiff.mp hα).1
      have hαS : α ∉ S := (Finset.mem_sdiff.mp hα).2
      have hαne : α ≠ 0 := (Finset.mem_filter.mp hαT).2
      have hnotS : ¬ (α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L) := by
        intro hmem
        exact hαS (by simp [S, hmem])
      have hcoeff :
          longCodeFourierCoeffReal (q := q) (R := R)
              (longCodeFiber (longCodeDictator (q := q) (R := R) i) b) α = 0 := by
        by_cases hαi : α i = 0
        · have hoff : ∃ j : Fin R, j ≠ i ∧ α j ≠ 0 := by
            by_contra hnone
            have hallzero : α = 0 := by
              funext j
              by_cases hji : j = i
              · subst hji
                exact hαi
              · by_contra hαj
                exact hnone ⟨j, hji, hαj⟩
            exact hαne hallzero
          rcases hoff with ⟨j, hji, hαj⟩
          exact longCodeFourierCoeffReal_dictator_fiber_eq_zero_of_ne_coord
            (q := q) (R := R) hji b hαj
        · have hαi_ne : α i ≠ 0 := hαi
          have hdeg_not : ¬ longCodeDegree (q := q) α ≤ L := by
            intro hdeg
            exact hnotS ⟨hαi_ne, hdeg⟩
          have hdeg_gt : L < longCodeDegree (q := q) α := Nat.lt_of_not_ge hdeg_not
          have hdeg_one : 1 < longCodeDegree (q := q) α := lt_of_le_of_lt hL hdeg_gt
          rcases exists_ne_coord_nonzero_of_one_lt_longCodeDegree
              (q := q) (R := R) i hdeg_one with ⟨j, hji, hαj⟩
          exact longCodeFourierCoeffReal_dictator_fiber_eq_zero_of_ne_coord
            (q := q) (R := R) hji b hαj
      simp [hcoeff]
    · intro α _hα
      rfl
  unfold longCodeLowDegreeInfluence
  rw [longCodeVariance_eq_sum_nonzero_fourierMass
    (q := q) (R := R) (longCodeFiber (longCodeDictator (q := q) (R := R) i) b)]
  exact hsum

/--
Cross version of the Fourier diagonalization formula for the long-code noise operator.

The existing truncation file has the diagonal/self form; the transported cross theorem needs this
two-function form.
-/
theorem longCodeInner_eq_fourierCrossWeightedSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (f g : LongCodeRealFunc q R) :
    ((longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ))
      =
    ∑ α : LongCodePoint q R,
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α) := by
  have hnoiseC :
      longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) =
        longCodeComplexify (longCodeNoise (q := q) (R := R) ρ g) :=
    longCodeNoiseC_complexify_eq (q := q) (R := R) ρ g
  have hparseval :=
    longCodeParseval (q := q) (R := R) (longCodeComplexify f)
      (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g))
  have hleft :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeComplexify f x *
            conj (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) x)
        =
      (longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ) := by
    rw [hnoiseC]
    unfold longCodeInner Probability.avg longCodeComplexify
    simp [div_eq_mul_inv, mul_comm]
  calc
    (longCodeInner (q := q) (R := R) f (longCodeNoise (q := q) (R := R) ρ g) : ℂ)
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R,
        longCodeComplexify f x *
          conj (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g) x) := by
        rw [hleft]
    _ =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify g)) α) := hparseval
    _ =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) α *
        conj (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify g) α) := by
        refine Finset.sum_congr rfl ?_
        intro α _hα
        rw [longCodeNoiseC_fourierCoeff_eq]
    _ =
    ∑ α : LongCodePoint q R,
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) g α) := by
        refine Finset.sum_congr rfl ?_
        intro α _hα
        unfold longCodeFourierCoeffReal
        rw [map_mul]
        simp
        ring

/-- Exact Fourier expansion of transported cross acceptance. -/
theorem localQuotientCrossAcceptance_eq_fourierCrossSum
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) :
    ((localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 : ℂ))
      =
    ∑ b : LongCodeValue q,
      ∑ α : LongCodePoint q R,
        ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
            conj
              (longCodeFourierCoeffReal (q := q) (R := R)
                (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α) := by
  unfold localQuotientCrossAcceptance
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  exact longCodeInner_eq_fourierCrossWeightedSum
    (q := q) (R := R) ρ (longCodeFiber t0 b)
    (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b)

/-- Real-part form of the transported cross Fourier expansion. -/
theorem localQuotientCrossAcceptance_eq_realFourierCrossSum
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
      =
    ∑ b : LongCodeValue q,
      ∑ α : LongCodePoint q R,
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R)
                  (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α)) := by
  have h :=
    congrArg Complex.re
      (localQuotientCrossAcceptance_eq_fourierCrossSum
        (q := q) (R := R) ιA θ ρ t0 t1)
  simpa using h

/-- Nonzero long-code frequencies use at least one coordinate. -/
theorem exists_coord_nonzero_of_longCodePoint_ne_zero
    {q R : ℕ} [NeZero q] {α : LongCodePoint q R} (hα : α ≠ 0) :
    ∃ i : Fin R, α i ≠ 0 := by
  by_contra hnone
  apply hα
  funext i
  by_contra hi
  exact hnone ⟨i, hi⟩

/-- A nonzero long-code frequency has positive degree. -/
theorem longCodeDegree_pos_of_ne_zero_crossDecoder
    {q R : ℕ} [NeZero q] {α : LongCodePoint q R} (hα : α ≠ 0) :
    0 < longCodeDegree (q := q) α := by
  rcases exists_coord_nonzero_of_longCodePoint_ne_zero (q := q) (R := R) hα with ⟨i, hi⟩
  unfold longCodeDegree longCodeSupport
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- Zero is the only frequency of degree zero. -/
theorem longCodeDegree_eq_zero_iff
    {q R : ℕ} [NeZero q] {α : LongCodePoint q R} :
    longCodeDegree (q := q) α = 0 ↔ α = 0 := by
  constructor
  · intro hdeg
    by_contra hα
    exact Nat.ne_of_gt (longCodeDegree_pos_of_ne_zero_crossDecoder (q := q) (R := R) hα) hdeg
  · intro hα
    simp [hα, longCodeDegree, longCodeSupport]

/-- Finite Cauchy-Schwarz for complex coefficient norms. -/
theorem sum_norm_mul_norm_le_sqrt_sum_normSq_mul_sqrt_sum_normSq
    {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    (∑ x ∈ s, ‖f x‖ * ‖g x‖)
      ≤
    Real.sqrt (∑ x ∈ s, Complex.normSq (f x)) *
      Real.sqrt (∑ x ∈ s, Complex.normSq (g x)) := by
  classical
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun x => ‖f x‖) (fun x => ‖g x‖)
  simpa [Complex.normSq_eq_norm_sq] using hcs

/-- A cross Fourier term is bounded by the product of coefficient norms. -/
theorem real_fourier_cross_term_le_norm_mul
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : LongCodeRealFunc q R) (α : LongCodePoint q R) :
    Complex.re
        (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeffReal (q := q) (R := R) f α *
            conj (longCodeFourierCoeffReal (q := q) (R := R) g α))
      ≤
    ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
      ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖ := by
  let cf := longCodeFourierCoeffReal (q := q) (R := R) f α
  let cg := longCodeFourierCoeffReal (q := q) (R := R) g α
  let d := longCodeDegree (q := q) α
  have hpow_le : ρ ^ d ≤ 1 := (pow_le_one₀ hρ0 hρ1 : ρ ^ d ≤ 1)
  have hpow_nonneg : 0 ≤ ρ ^ d := pow_nonneg hρ0 d
  have hnormpow : ‖((ρ : ℂ) ^ d)‖ = ρ ^ d := by
    simp [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
  calc
    Complex.re (((ρ : ℂ) ^ d) * cf * conj cg)
      ≤ ‖(((ρ : ℂ) ^ d) * cf * conj cg)‖ := Complex.re_le_norm _
    _ = ‖((ρ : ℂ) ^ d)‖ * ‖cf‖ * ‖cg‖ := by
        simp
    _ = ρ ^ d * ‖cf‖ * ‖cg‖ := by
        rw [hnormpow]
    _ ≤ 1 * ‖cf‖ * ‖cg‖ := by
        gcongr
    _ = ‖cf‖ * ‖cg‖ := by ring

/-- A high-degree cross Fourier term gains the high-degree noise factor. -/
theorem real_fourier_cross_term_le_tail_norm_mul
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (f g : LongCodeRealFunc q R) (α : LongCodePoint q R)
    (hdeg : L < longCodeDegree (q := q) α) :
    Complex.re
        (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeffReal (q := q) (R := R) f α *
            conj (longCodeFourierCoeffReal (q := q) (R := R) g α))
      ≤
    ρ ^ (L + 1) *
      (‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
        ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖) := by
  let cf := longCodeFourierCoeffReal (q := q) (R := R) f α
  let cg := longCodeFourierCoeffReal (q := q) (R := R) g α
  let d := longCodeDegree (q := q) α
  have hpow_le : ρ ^ d ≤ ρ ^ (L + 1) :=
    pow_le_pow_of_le_one hρ0 hρ1 (Nat.succ_le_of_lt hdeg)
  have hpow_nonneg : 0 ≤ ρ ^ d := pow_nonneg hρ0 d
  have hnormpow : ‖((ρ : ℂ) ^ d)‖ = ρ ^ d := by
    simp [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ0]
  calc
    Complex.re (((ρ : ℂ) ^ d) * cf * conj cg)
      ≤ ‖(((ρ : ℂ) ^ d) * cf * conj cg)‖ := Complex.re_le_norm _
    _ = ‖((ρ : ℂ) ^ d)‖ * ‖cf‖ * ‖cg‖ := by
        simp
    _ = ρ ^ d * ‖cf‖ * ‖cg‖ := by
        rw [hnormpow]
    _ ≤ ρ ^ (L + 1) * ‖cf‖ * ‖cg‖ := by
        gcongr
    _ = ρ ^ (L + 1) * (‖cf‖ * ‖cg‖) := by ring

/-- The zero Fourier frequency contributes exactly the folded baseline `1/q`. -/
theorem localQuotientCrossFourierConstant_eq_inv
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0) (ht1 : LongCodeFolded t1) :
    (∑ b : LongCodeValue q,
      Complex.re
        (((ρ : ℂ) ^ longCodeDegree (q := q) (0 : LongCodePoint q R)) *
          longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) 0 *
            conj
              (longCodeFourierCoeffReal (q := q) (R := R)
                (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) 0)))
      =
    1 / (q : ℝ) := by
  classical
  have ht1T :
      LongCodeFolded (q := q) (R := R)
        (localQuotientTransportTable (q := q) ιA θ t1) :=
    localQuotientTransportTable_folded (q := q) (R := R) ιA θ t1 ht1
  have hcoeff0 :
      ∀ b : LongCodeValue q,
        longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) 0 =
          (1 / (q : ℝ) : ℂ) := by
    intro b
    rw [longCodeFourierCoeffReal_zero_eq_mean]
    exact_mod_cast avg_longCodeFiber_eq_inv (q := q) (R := R) ht0 b
  have hcoeff1 :
      ∀ b : LongCodeValue q,
        longCodeFourierCoeffReal (q := q) (R := R)
            (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) 0 =
          (1 / (q : ℝ) : ℂ) := by
    intro b
    rw [longCodeFourierCoeffReal_zero_eq_mean]
    exact_mod_cast avg_longCodeFiber_eq_inv (q := q) (R := R) ht1T b
  calc
    (∑ b : LongCodeValue q,
      Complex.re
        (((ρ : ℂ) ^ longCodeDegree (q := q) (0 : LongCodePoint q R)) *
          longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) 0 *
            conj
              (longCodeFourierCoeffReal (q := q) (R := R)
                (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) 0)))
      =
    ∑ _b : LongCodeValue q, (1 / (q : ℝ)) * (1 / (q : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [hcoeff0 b, hcoeff1 b]
        simp [longCodeDegree, longCodeSupport]
    _ = 1 / (q : ℝ) := by
        have hq_pos : (0 : ℝ) < q := by
          exact_mod_cast Nat.pos_of_neZero q
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hq_ne]

/-- The high-degree part of the transported cross Fourier sum is controlled by the folded tail. -/
theorem localQuotientCrossFourierHighDegree_le_tail
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0) (ht1 : LongCodeFolded t1) :
    (∑ b : LongCodeValue q,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          L < longCodeDegree (q := q) α),
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R)
                  (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α)))
      ≤
    ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) := by
  classical
  let T : LongCodeFunc q R := localQuotientTransportTable (q := q) ιA θ t1
  let high : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => L < longCodeDegree (q := q) α
  let pairSet : Finset (LongCodeValue q × LongCodePoint q R) :=
    (Finset.univ : Finset (LongCodeValue q)).product high
  let cf : LongCodeValue q × LongCodePoint q R → ℂ := fun p =>
    longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 p.1) p.2
  let cg : LongCodeValue q × LongCodePoint q R → ℂ := fun p =>
    longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T p.1) p.2
  have hterm_le :
      (∑ b : LongCodeValue q,
        ∑ α ∈ high,
          Complex.re
            (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
                conj
                  (longCodeFourierCoeffReal (q := q) (R := R)
                    (longCodeFiber T b) α)))
        ≤
      ∑ b : LongCodeValue q,
        ∑ α ∈ high,
          ρ ^ (L + 1) *
            (‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
              ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖) := by
    refine Finset.sum_le_sum ?_
    intro b _hb
    refine Finset.sum_le_sum ?_
    intro α hα
    have hdeg : L < longCodeDegree (q := q) α := by
      simpa [high] using hα
    exact real_fourier_cross_term_le_tail_norm_mul
      (q := q) (R := R) hρ0 hρ1 L
      (longCodeFiber t0 b) (longCodeFiber T b) α hdeg
  have htail_nonneg : 0 ≤ ρ ^ (L + 1) := pow_nonneg hρ0 _
  have hnorm_sum :
      (∑ b : LongCodeValue q,
        ∑ α ∈ high,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
        =
      ∑ p ∈ pairSet, ‖cf p‖ * ‖cg p‖ := by
    have hprod :=
      Finset.sum_product'
        (s := (Finset.univ : Finset (LongCodeValue q))) (t := high)
        (f := fun b α =>
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
    simpa [pairSet, cf, cg] using hprod.symm
  have hmass0 :
      (∑ p ∈ pairSet, Complex.normSq (cf p))
        =
      ∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b) := by
    have hprod :=
      Finset.sum_product'
        (s := (Finset.univ : Finset (LongCodeValue q))) (t := high)
        (f := fun b α =>
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α))
    simpa [pairSet, high, cf, longCodeHighDegreeFourierMass] using hprod
  have hmass1 :
      (∑ p ∈ pairSet, Complex.normSq (cg p))
        =
      ∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b) := by
    have hprod :=
      Finset.sum_product'
        (s := (Finset.univ : Finset (LongCodeValue q))) (t := high)
        (f := fun b α =>
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α))
    simpa [pairSet, high, cg, longCodeHighDegreeFourierMass] using hprod
  have hcs :
      (∑ b : LongCodeValue q,
        ∑ α ∈ high,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
        ≤
      Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b)) *
        Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b)) := by
    have h :=
      sum_norm_mul_norm_le_sqrt_sum_normSq_mul_sqrt_sum_normSq
        pairSet cf cg
    rw [hnorm_sum, ← hmass0, ← hmass1]
    exact h
  have hhigh0 :
      (∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b))
        ≤
      1 - 1 / (q : ℝ) := by
    calc
      (∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b))
        ≤
      ∑ b : LongCodeValue q, longCodeVariance (longCodeFiber t0 b) := by
          refine Finset.sum_le_sum ?_
          intro b _hb
          exact longCodeHighDegreeFourierMass_le_variance
            (q := q) (R := R) L (longCodeFiber t0 b)
      _ = 1 - 1 / (q : ℝ) := by
          exact sum_longCodeVariance_fibers_eq_one_sub_inv
            (q := q) (R := R) t0 ht0
  have ht1T : LongCodeFolded (q := q) (R := R) T := by
    exact localQuotientTransportTable_folded (q := q) (R := R) ιA θ t1 ht1
  have hhigh1 :
      (∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b))
        ≤
      1 - 1 / (q : ℝ) := by
    calc
      (∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b))
        ≤
      ∑ b : LongCodeValue q, longCodeVariance (longCodeFiber T b) := by
          refine Finset.sum_le_sum ?_
          intro b _hb
          exact longCodeHighDegreeFourierMass_le_variance
            (q := q) (R := R) L (longCodeFiber T b)
      _ = 1 - 1 / (q : ℝ) := by
          exact sum_longCodeVariance_fibers_eq_one_sub_inv
            (q := q) (R := R) T ht1T
  have hhigh0_nonneg :
      0 ≤
      ∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b) := by
    refine Finset.sum_nonneg ?_
    intro b _hb
    unfold longCodeHighDegreeFourierMass
    exact Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _
  have hhigh1_nonneg :
      0 ≤
      ∑ b : LongCodeValue q,
        longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b) := by
    refine Finset.sum_nonneg ?_
    intro b _hb
    unfold longCodeHighDegreeFourierMass
    exact Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _
  have hv_nonneg : 0 ≤ (1 : ℝ) - 1 / (q : ℝ) :=
    one_sub_inv_natCast_nonneg_of_neZero q
  have hsqrt_le :
      Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b)) *
        Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b))
        ≤
      1 - 1 / (q : ℝ) := by
    have h0 := Real.sqrt_le_sqrt hhigh0
    have h1 := Real.sqrt_le_sqrt hhigh1
    calc
      Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b)) *
        Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b))
        ≤
      Real.sqrt (1 - 1 / (q : ℝ)) * Real.sqrt (1 - 1 / (q : ℝ)) := by
          exact mul_le_mul h0 h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 - 1 / (q : ℝ) := by
          rw [← sq, Real.sq_sqrt hv_nonneg]
  calc
    (∑ b : LongCodeValue q,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          L < longCodeDegree (q := q) α),
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R)
                  (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α)))
      =
    (∑ b : LongCodeValue q,
      ∑ α ∈ high,
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α))) := by
        rfl
    _ ≤
    ∑ b : LongCodeValue q,
      ∑ α ∈ high,
        ρ ^ (L + 1) *
          (‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖) := hterm_le
    _ =
    ρ ^ (L + 1) *
      (∑ b : LongCodeValue q,
        ∑ α ∈ high,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.mul_sum]
    _ ≤
    ρ ^ (L + 1) *
      (Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber t0 b)) *
        Real.sqrt
          (∑ b : LongCodeValue q,
            longCodeHighDegreeFourierMass (q := q) (R := R) L (longCodeFiber T b))) := by
        exact mul_le_mul_of_nonneg_left hcs htail_nonneg
    _ ≤ ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsqrt_le htail_nonneg

/-- Overlap score written in transported-coordinate form. -/
theorem localQuotientOverlapScore_eq_transport_sum
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (L : ℕ) (t0 t1 : LongCodeFunc q R) :
    localQuotientOverlapScore (q := q) ιA θ L t0 t1
      =
    ∑ i : Fin R,
      localQuotientDecodeScore (q := q) L t0 i *
        localQuotientDecodeScore (q := q) L
          (localQuotientTransportTable (q := q) ιA θ t1) i := by
  classical
  unfold localQuotientOverlapScore
  rw [← Equiv.sum_comp ιA
    (fun i : Fin R =>
      localQuotientDecodeScore (q := q) L t0 i *
        localQuotientDecodeScore (q := q) L
          (localQuotientTransportTable (q := q) ιA θ t1) i)]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  apply congrArg (fun x : ℝ => localQuotientDecodeScore L t0 (ιA a) * x)
  unfold localQuotientDecodeScore
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl ?_
  intro b _hb
  rw [longCodeLowDegreeInfluence_localQuotientTransportTable]
  simp only [localQuotientTransportFin_apply]

/-- Low nonzero frequencies are overcounted by summing over all active coordinates. -/
theorem longCodeLowDegreeCrossNormSum_le_sum_coordInfluenceCrossNorm
    {q R : ℕ} [NeZero q] (L : ℕ) (f g : LongCodeRealFunc q R) :
    (∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
        α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
      ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
        ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖)
      ≤
    ∑ i : Fin R,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
        ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
          ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖ := by
  classical
  let low : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  let coord : Fin R → Finset (LongCodePoint q R) := fun i =>
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  let w : LongCodePoint q R → ℝ := fun α =>
    ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
      ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖
  have hw_nonneg : ∀ α, 0 ≤ w α := by
    intro α
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpoint :
      ∀ α ∈ low, w α ≤ ∑ i : Fin R, if α i ≠ 0 then w α else 0 := by
    intro α hα
    have hαne : α ≠ 0 := (Finset.mem_filter.mp hα).2.1
    rcases exists_coord_nonzero_of_longCodePoint_ne_zero
        (q := q) (R := R) hαne with ⟨i, hi⟩
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin R)),
        0 ≤ if α j ≠ 0 then w α else 0 := by
      intro j _hj
      by_cases hαj : α j ≠ 0
      · simp [hαj, hw_nonneg α]
      · simp [hαj]
    have hsingle :
        (if α i ≠ 0 then w α else 0)
          ≤ ∑ j : Fin R, if α j ≠ 0 then w α else 0 :=
      Finset.single_le_sum hall (by simp)
    simpa [hi] using hsingle
  have hlow_to_coord :
      (∑ α ∈ low, ∑ i : Fin R, if α i ≠ 0 then w α else 0)
        ≤
      ∑ i : Fin R, ∑ α ∈ coord i, w α := by
    calc
      (∑ α ∈ low, ∑ i : Fin R, if α i ≠ 0 then w α else 0)
        =
      ∑ i : Fin R, ∑ α ∈ low, if α i ≠ 0 then w α else 0 := by
          rw [Finset.sum_comm]
      _ ≤ ∑ i : Fin R, ∑ α ∈ coord i, w α := by
          refine Finset.sum_le_sum ?_
          intro i _hi
          have hfilter :
              (∑ α ∈ low, if α i ≠ 0 then w α else 0)
                =
              ∑ α ∈ low.filter (fun α => α i ≠ 0), w α := by
            simp [low, Finset.sum_filter]
          rw [hfilter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro α hα
            have hαlow : α ∈ low := (Finset.mem_filter.mp hα).1
            have hαi : α i ≠ 0 := (Finset.mem_filter.mp hα).2
            have hdeg : longCodeDegree (q := q) α ≤ L :=
              (Finset.mem_filter.mp hαlow).2.2
            simp [coord, hαi, hdeg]
          · intro α _hα _hnot
            exact hw_nonneg α
  calc
    (∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
        α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
      ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
        ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖)
      =
    ∑ α ∈ low, w α := by rfl
    _ ≤ ∑ α ∈ low, ∑ i : Fin R, if α i ≠ 0 then w α else 0 := by
        exact Finset.sum_le_sum fun α hα => hpoint α hα
    _ ≤ ∑ i : Fin R, ∑ α ∈ coord i, w α := hlow_to_coord
    _ =
    ∑ i : Fin R,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
        ‖longCodeFourierCoeffReal (q := q) (R := R) f α‖ *
          ‖longCodeFourierCoeffReal (q := q) (R := R) g α‖ := by rfl

/-- The low-degree transported cross Fourier sum is bounded by the transported overlap score. -/
theorem localQuotientCrossFourierLowDegree_le_overlap
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (t0 t1 : LongCodeFunc q R) :
    (∑ b : LongCodeValue q,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R)
                  (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α)))
      ≤
    localQuotientOverlapScore (q := q) ιA θ L t0 t1 := by
  classical
  let T : LongCodeFunc q R := localQuotientTransportTable (q := q) ιA θ t1
  let low : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  let coord : Fin R → Finset (LongCodePoint q R) := fun i =>
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  have hterm_le :
      (∑ b : LongCodeValue q,
        ∑ α ∈ low,
          Complex.re
            (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
                conj
                  (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α)))
        ≤
      ∑ b : LongCodeValue q,
        ∑ α ∈ low,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖ := by
    refine Finset.sum_le_sum ?_
    intro b _hb
    refine Finset.sum_le_sum ?_
    intro α _hα
    exact real_fourier_cross_term_le_norm_mul
      (q := q) (R := R) hρ0 hρ1
      (longCodeFiber t0 b) (longCodeFiber T b) α
  have hcoord_overcount :
      (∑ b : LongCodeValue q,
        ∑ α ∈ low,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
        ≤
      ∑ b : LongCodeValue q,
        ∑ i : Fin R,
          ∑ α ∈ coord i,
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
              ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖ := by
    refine Finset.sum_le_sum ?_
    intro b _hb
    simpa [low, coord] using
      longCodeLowDegreeCrossNormSum_le_sum_coordInfluenceCrossNorm
        (q := q) (R := R) L (longCodeFiber t0 b) (longCodeFiber T b)
  have hcoord_cauchy :
      ∀ i : Fin R,
        (∑ b : LongCodeValue q,
          ∑ α ∈ coord i,
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
              ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
          ≤
        localQuotientDecodeScore (q := q) L t0 i *
          localQuotientDecodeScore (q := q) L T i := by
    intro i
    let pairSet : Finset (LongCodeValue q × LongCodePoint q R) :=
      (Finset.univ : Finset (LongCodeValue q)).product (coord i)
    let cf : LongCodeValue q × LongCodePoint q R → ℂ := fun p =>
      longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 p.1) p.2
    let cg : LongCodeValue q × LongCodePoint q R → ℂ := fun p =>
      longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T p.1) p.2
    have hnorm_sum :
        (∑ b : LongCodeValue q,
          ∑ α ∈ coord i,
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
              ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
          =
        ∑ p ∈ pairSet, ‖cf p‖ * ‖cg p‖ := by
      have hprod :=
        Finset.sum_product'
          (s := (Finset.univ : Finset (LongCodeValue q))) (t := coord i)
          (f := fun b α =>
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
              ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖)
      simpa [pairSet, cf, cg] using hprod.symm
    have hmass0 :
        (∑ p ∈ pairSet, Complex.normSq (cf p))
          =
        ∑ b : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t0 b) i := by
      have hprod :=
        Finset.sum_product'
          (s := (Finset.univ : Finset (LongCodeValue q))) (t := coord i)
          (f := fun b α =>
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α))
      simpa [pairSet, coord, cf, longCodeLowDegreeInfluence] using hprod
    have hmass1 :
        (∑ p ∈ pairSet, Complex.normSq (cg p))
          =
        ∑ b : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber T b) i := by
      have hprod :=
        Finset.sum_product'
          (s := (Finset.univ : Finset (LongCodeValue q))) (t := coord i)
          (f := fun b α =>
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α))
      simpa [pairSet, coord, cg, longCodeLowDegreeInfluence] using hprod
    have hcs :=
      sum_norm_mul_norm_le_sqrt_sum_normSq_mul_sqrt_sum_normSq
        pairSet cf cg
    unfold localQuotientDecodeScore
    rw [hnorm_sum, ← hmass0, ← hmass1]
    exact hcs
  calc
    (∑ b : LongCodeValue q,
      ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R =>
          α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L),
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R)
                  (longCodeFiber (localQuotientTransportTable (q := q) ιA θ t1) b) α)))
      =
    ∑ b : LongCodeValue q,
      ∑ α ∈ low,
        Complex.re
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
              conj
                (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α)) := by
        rfl
    _ ≤
    ∑ b : LongCodeValue q,
      ∑ α ∈ low,
        ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖ := hterm_le
    _ ≤
    ∑ b : LongCodeValue q,
      ∑ i : Fin R,
        ∑ α ∈ coord i,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖ := hcoord_overcount
    _ =
    ∑ i : Fin R,
      ∑ b : LongCodeValue q,
        ∑ α ∈ coord i,
          ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α‖ *
            ‖longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α‖ := by
        rw [Finset.sum_comm]
    _ ≤
    ∑ i : Fin R,
      localQuotientDecodeScore (q := q) L t0 i *
        localQuotientDecodeScore (q := q) L T i := by
        exact Finset.sum_le_sum fun i _hi => hcoord_cauchy i
    _ = localQuotientOverlapScore (q := q) ιA θ L t0 t1 := by
        rw [localQuotientOverlapScore_eq_transport_sum]

/--
The transported cross-acceptance Fourier-overlap theorem.

Constant folded mass contributes `1/q`, the high-degree tail
contributes `ρ^(L+1) * (1 - 1/q)`, and the low-degree cross terms are controlled by the transported
decode-score overlap.
-/
theorem localQuotientCrossAcceptance_le_baseline_add_tail_add_overlap
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ)
    (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0)
    (ht1 : LongCodeFolded t1) :
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
      ≤
    (1 / (q : ℝ))
      + ρ ^ (L + 1) * (1 - 1 / (q : ℝ))
      + localQuotientOverlapScore (q := q) ιA θ L t0 t1 := by
  classical
  let T : LongCodeFunc q R := localQuotientTransportTable (q := q) ιA θ t1
  let low : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α ≠ 0 ∧ longCodeDegree (q := q) α ≤ L
  let high : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      L < longCodeDegree (q := q) α
  let term : LongCodeValue q → LongCodePoint q R → ℝ := fun b α =>
    Complex.re
      (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber t0 b) α *
          conj
            (longCodeFourierCoeffReal (q := q) (R := R) (longCodeFiber T b) α))
  have hhigh_filter :
      ((Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0).filter
          fun α => ¬ longCodeDegree (q := q) α ≤ L)
        =
      high := by
    ext α
    constructor
    · intro hα
      have hnot : ¬ longCodeDegree (q := q) α ≤ L := (Finset.mem_filter.mp hα).2
      simp [high, Nat.lt_of_not_ge hnot]
    · intro hα
      have hdeg : L < longCodeDegree (q := q) α := by
        simpa [high] using hα
      have hαne : α ≠ 0 := by
        intro hzero
        have hdeg0 : longCodeDegree (q := q) α = 0 := by
          simp [hzero, longCodeDegree, longCodeSupport]
        omega
      simp [hαne, hdeg]
  have hlow_filter :
      ((Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0).filter
          fun α => longCodeDegree (q := q) α ≤ L)
        =
      low := by
    ext α
    simp [low]
  have hsplit_b :
      ∀ b : LongCodeValue q,
        (∑ α : LongCodePoint q R, term b α)
          =
        term b 0 + (∑ α ∈ low, term b α) + (∑ α ∈ high, term b α) := by
    intro b
    have hzero_split :
        (∑ α : LongCodePoint q R, term b α)
          =
        term b 0 +
          ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0), term b α := by
      have hzero_eq :
          (∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => α = 0), term b α)
            =
          term b 0 := by
        refine Finset.sum_eq_single (0 : LongCodePoint q R) ?_ ?_
        · intro α hα hαne
          have hα0 : α = 0 := by
            simpa using (Finset.mem_filter.mp hα).2
          exact False.elim (hαne hα0)
        · intro hnot
          exact False.elim (hnot (by simp))
      have hsplit :=
        (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (LongCodePoint q R)))
          (p := fun α : LongCodePoint q R => α = 0)
          (f := term b)).symm
      calc
        (∑ α : LongCodePoint q R, term b α)
          =
        (∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => α = 0), term b α) +
          ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => ¬ α = 0), term b α := hsplit
        _ =
        term b 0 +
          ∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0), term b α := by
          rw [hzero_eq]
    have hnonzero_split :
        (∑ α ∈ (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0), term b α)
          =
        (∑ α ∈ low, term b α) + ∑ α ∈ high, term b α := by
      have hsplit :=
        (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0))
          (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ L)
          (f := term b)).symm
      rw [hsplit, hlow_filter, hhigh_filter]
    rw [hzero_split, hnonzero_split]
    ring
  have hsplit_all :
      (∑ b : LongCodeValue q, ∑ α : LongCodePoint q R, term b α)
        =
      (∑ b : LongCodeValue q, term b 0) +
        (∑ b : LongCodeValue q, ∑ α ∈ low, term b α) +
          ∑ b : LongCodeValue q, ∑ α ∈ high, term b α := by
    calc
      (∑ b : LongCodeValue q, ∑ α : LongCodePoint q R, term b α)
        =
      ∑ b : LongCodeValue q,
        (term b 0 + (∑ α ∈ low, term b α) + (∑ α ∈ high, term b α)) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          rw [hsplit_b b]
      _ =
      (∑ b : LongCodeValue q, term b 0) +
        (∑ b : LongCodeValue q, ∑ α ∈ low, term b α) +
          ∑ b : LongCodeValue q, ∑ α ∈ high, term b α := by
          simp [Finset.sum_add_distrib, add_assoc]
  have hconst :
      (∑ b : LongCodeValue q, term b 0) = 1 / (q : ℝ) := by
    simpa [term, T] using
      localQuotientCrossFourierConstant_eq_inv
        (q := q) (R := R) ιA θ ρ t0 t1 ht0 ht1
  have hlow :
      (∑ b : LongCodeValue q, ∑ α ∈ low, term b α)
        ≤
      localQuotientOverlapScore (q := q) ιA θ L t0 t1 := by
    simpa [term, low, T] using
      localQuotientCrossFourierLowDegree_le_overlap
        (q := q) (R := R) ιA θ hρ0 hρ1 L t0 t1
  have hhigh :
      (∑ b : LongCodeValue q, ∑ α ∈ high, term b α)
        ≤
      ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) := by
    simpa [term, high, T] using
      localQuotientCrossFourierHighDegree_le_tail
        (q := q) (R := R) ιA θ hρ0 hρ1 L t0 t1 ht0 ht1
  calc
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
      =
    ∑ b : LongCodeValue q, ∑ α : LongCodePoint q R, term b α := by
        simpa [term, T] using
          localQuotientCrossAcceptance_eq_realFourierCrossSum
            (q := q) (R := R) ιA θ ρ t0 t1
    _ =
    (∑ b : LongCodeValue q, term b 0) +
      (∑ b : LongCodeValue q, ∑ α ∈ low, term b α) +
        ∑ b : LongCodeValue q, ∑ α ∈ high, term b α := hsplit_all
    _ ≤
    (1 / (q : ℝ)) +
      localQuotientOverlapScore (q := q) ιA θ L t0 t1 +
        ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) := by
        nlinarith
    _ =
    (1 / (q : ℝ))
      + ρ ^ (L + 1) * (1 - 1 / (q : ℝ))
      + localQuotientOverlapScore (q := q) ιA θ L t0 t1 := by
        ring

/--
The Fourier-overlap local theorem needed for the useful cross decoder.

This is intentionally a `Prop` interface: it is the real analytic target for the cross decoder,
while the finite decoder consequences below are proved from the corresponding global version
when instantiating the existing all-table decoder interface.
-/
def LocalQuotientCrossFourierOverlapBoundFolded
    (q R : ℕ) [NeZero q] : Prop :=
  ∀ {A : Type*} [Fintype A] [DecidableEq A],
    ∀ (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
      {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
      ∀ L : ℕ, ∀ t0 t1 : LongCodeFunc q R,
        LongCodeFolded t0 →
        LongCodeFolded t1 →
        localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
          ≤
        (1 / q : ℝ) + ρ ^ (L + 1) +
          localQuotientOverlapScore (q := q) ιA θ L t0 t1

/-- Global form of the Fourier-overlap theorem, suitable for `SmallLocalPairListDecoder`. -/
def LocalQuotientCrossFourierOverlapBound
    (q R : ℕ) [NeZero q] : Prop :=
  ∀ {A : Type*} [Fintype A] [DecidableEq A],
    ∀ (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
      {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
      ∀ L : ℕ, ∀ t0 t1 : LongCodeFunc q R,
        localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
          ≤
        (1 / q : ℝ) + ρ ^ (L + 1) +
          localQuotientOverlapScore (q := q) ιA θ L t0 t1

/-- Folded-table mass bound interface for the low-degree quotient decode scores. -/
def LocalQuotientDecodeScoreMassBoundFolded
    (q R : ℕ) [NeZero q] : Prop :=
  ∀ L : ℕ, ∀ t : LongCodeFunc q R,
    LongCodeFolded t →
      (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
        ≤
      Real.sqrt ((R : ℝ) * L * (1 - 1 / q))

/-- Global mass bound interface for the low-degree quotient decode scores. -/
def LocalQuotientDecodeScoreMassBound
    (q R : ℕ) [NeZero q] : Prop :=
  ∀ L : ℕ, ∀ t : LongCodeFunc q R,
      (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
        ≤
      Real.sqrt ((R : ℝ) * L * (1 - 1 / q))

/-- The strong folded Fourier-overlap theorem implies the older weak folded interface. -/
theorem localQuotientCrossFourierOverlapBoundFolded_of_strong
    {q R : ℕ} [NeZero q] :
    LocalQuotientCrossFourierOverlapBoundFolded q R := by
  intro A _instFintype _instDecidableEq ιA θ ρ hρ0 hρ1 L t0 t1 ht0 ht1
  have hstrong :=
    localQuotientCrossAcceptance_le_baseline_add_tail_add_overlap
      (q := q) (R := R) ιA θ hρ0 hρ1 L t0 t1 ht0 ht1
  have htail_nonneg : 0 ≤ ρ ^ (L + 1) := pow_nonneg hρ0 _
  have hone_le : (1 : ℝ) - 1 / (q : ℝ) ≤ 1 := by
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
    linarith
  have htail :
      ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) ≤ ρ ^ (L + 1) :=
    mul_le_of_le_one_right htail_nonneg hone_le
  nlinarith

/-- Score nonnegativity for quotient decode scores. -/
theorem localQuotientDecodeScore_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ) (t : LongCodeFunc q R) (i : Fin R) :
    0 ≤ localQuotientDecodeScore (q := q) L t i := by
  unfold localQuotientDecodeScore
  exact Real.sqrt_nonneg _

/-- Sum of squared decode-score radicands is controlled by total folded fiber variance. -/
theorem localQuotientDecodeScore_radicand_sum_le
    {q R : ℕ} [NeZero q]
    (L : ℕ) (t : LongCodeFunc q R)
    (ht : LongCodeFolded t) :
    (∑ i : Fin R,
      ∑ a : LongCodeValue q,
        longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i)
      ≤
    (L : ℝ) * (1 - 1 / (q : ℝ)) := by
  classical
  have hvar :
      (∑ a : LongCodeValue q, longCodeVariance (longCodeFiber t a))
        ≤
      1 - 1 / (q : ℝ) := by
    exact
      sum_longCodeVariance_le_one_sub_inv
        (q := q) (R := R)
        (h := fun a : LongCodeValue q => longCodeFiber t a)
        (by
          intro a x
          change 0 ≤ (if t x = a then (1 : ℝ) else 0)
          split_ifs <;> norm_num)
        (by
          intro x
          exact sum_longCodeFiber_eq_one (q := q) (R := R) t x)
        (by
          intro a
          exact avg_longCodeFiber_eq_inv (q := q) (R := R) ht a)
  calc
    (∑ i : Fin R,
        ∑ a : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i)
      =
    ∑ a : LongCodeValue q,
      ∑ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i := by
        rw [Finset.sum_comm]
    _ ≤
    ∑ a : LongCodeValue q, (L : ℝ) * longCodeVariance (longCodeFiber t a) := by
        refine Finset.sum_le_sum ?_
        intro a _ha
        exact sum_longCodeLowDegreeInfluence_le (q := q) (R := R) L (longCodeFiber t a)
    _ =
    (L : ℝ) * ∑ a : LongCodeValue q, longCodeVariance (longCodeFiber t a) := by
        rw [Finset.mul_sum]
    _ ≤
    (L : ℝ) * (1 - 1 / (q : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg L)

/-- Folded quotient-table decode scores have total mass at most `sqrt (R L (1 - 1/q))`. -/
theorem localQuotientDecodeScore_sum_le
    {q R : ℕ} [NeZero q]
    (L : ℕ) (t : LongCodeFunc q R)
    (ht : LongCodeFolded t) :
    (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
      ≤
    Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) := by
  classical
  let S : Fin R → ℝ := fun i =>
    ∑ a : LongCodeValue q,
      longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i
  have hS_nonneg : ∀ i : Fin R, 0 ≤ S i := by
    intro i
    exact Finset.sum_nonneg fun a _ha =>
      longCodeLowDegreeInfluence_nonneg_crossDecoder (q := q) (R := R) L (longCodeFiber t a) i
  have hsumS_nonneg : 0 ≤ ∑ i : Fin R, S i :=
    Finset.sum_nonneg fun i _hi => hS_nonneg i
  have hcs :
      (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
        ≤
      Real.sqrt ((R : ℝ) * (∑ i : Fin R, S i)) := by
    have h :=
      Real.sum_sqrt_mul_sqrt_le
        (s := (Finset.univ : Finset (Fin R)))
        (f := fun _ : Fin R => (1 : ℝ))
        (g := S)
        (by intro i; norm_num)
        hS_nonneg
    have hleft :
        (∑ i : Fin R, Real.sqrt (1 : ℝ) * Real.sqrt (S i))
          =
        ∑ i : Fin R, localQuotientDecodeScore (q := q) L t i := by
      simp [localQuotientDecodeScore, S]
    have hright :
        Real.sqrt (∑ i : Fin R, (1 : ℝ)) * Real.sqrt (∑ i : Fin R, S i)
          =
        Real.sqrt ((R : ℝ) * (∑ i : Fin R, S i)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      simp
    calc
      (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
        =
      ∑ i : Fin R, Real.sqrt (1 : ℝ) * Real.sqrt (S i) := hleft.symm
      _ ≤
      Real.sqrt (∑ i : Fin R, (1 : ℝ)) * Real.sqrt (∑ i : Fin R, S i) := by
        simpa using h
      _ =
      Real.sqrt ((R : ℝ) * (∑ i : Fin R, S i)) := hright
  have hsumS_le :
      (∑ i : Fin R, S i) ≤ (L : ℝ) * (1 - 1 / (q : ℝ)) := by
    simpa [S] using localQuotientDecodeScore_radicand_sum_le (q := q) (R := R) L t ht
  have hprod_le :
      (R : ℝ) * (∑ i : Fin R, S i)
        ≤
      (R : ℝ) * ((L : ℝ) * (1 - 1 / (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hsumS_le (Nat.cast_nonneg R)
  calc
    (∑ i : Fin R, localQuotientDecodeScore (q := q) L t i)
      ≤
    Real.sqrt ((R : ℝ) * (∑ i : Fin R, S i)) := hcs
    _ ≤
    Real.sqrt ((R : ℝ) * ((L : ℝ) * (1 - 1 / (q : ℝ)))) :=
      Real.sqrt_le_sqrt hprod_le
    _ =
    Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) := by
      congr 1
      ring

/-- Folded quotient-table score lists have size bounded by total score mass divided by threshold. -/
theorem localQuotientScoreDecode_card_le
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (t : LongCodeFunc q R) (ht : LongCodeFolded t) :
    ((localQuotientScoreDecode (q := q) ιA L κ t).card : ℝ)
      ≤
    Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) / κ := by
  classical
  let D : Finset A := localQuotientScoreDecode (q := q) ιA L κ t
  have hdecode_lower :
      (D.card : ℝ) * κ
        ≤
      ∑ a ∈ D, localQuotientDecodeScore (q := q) L t (ιA a) := by
    calc
      (D.card : ℝ) * κ = ∑ a ∈ D, κ := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ D, localQuotientDecodeScore (q := q) L t (ιA a) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        have hmem :
            a ∈
              ((Finset.univ : Finset A).filter
                fun a : A => κ ≤ localQuotientDecodeScore (q := q) L t (ιA a)) := by
          simpa [D, localQuotientScoreDecode] using ha
        exact (Finset.mem_filter.mp hmem).2
  have hdecode_le_all :
      (∑ a ∈ D, localQuotientDecodeScore (q := q) L t (ιA a))
        ≤
      ∑ a : A, localQuotientDecodeScore (q := q) L t (ιA a) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro a _ha; exact Finset.mem_univ a)
      (by
        intro a _ha_univ _ha_not
        exact localQuotientDecodeScore_nonneg (q := q) L t (ιA a))
  have hperm :
      (∑ a : A, localQuotientDecodeScore (q := q) L t (ιA a))
        =
      ∑ i : Fin R, localQuotientDecodeScore (q := q) L t i := by
    simpa using
      (Equiv.sum_comp ιA (fun i : Fin R => localQuotientDecodeScore (q := q) L t i))
  have hmass :
      (∑ a : A, localQuotientDecodeScore (q := q) L t (ιA a))
        ≤
      Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) := by
    rw [hperm]
    exact localQuotientDecodeScore_sum_le (q := q) (R := R) L t ht
  rw [le_div_iff₀ hκ]
  nlinarith [hdecode_lower, hdecode_le_all, hmass]

/-- Natural-number ceiling form of the folded score-list cardinality bound. -/
theorem localQuotientScoreDecode_card_le_ceil
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (t : LongCodeFunc q R) (ht : LongCodeFolded t) :
    (localQuotientScoreDecode (q := q) ιA L κ t).card
      ≤
    Nat.ceil (Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) / κ) := by
  have hreal := localQuotientScoreDecode_card_le (q := q) (R := R) ιA L hκ t ht
  exact_mod_cast le_trans hreal (Nat.le_ceil _)

/-- If no threshold-compatible transported pair exists, the transported score overlap is small. -/
theorem localQuotientOverlapScore_le_two_mul_scoreMass_mul_kappa_of_no_compatible
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0)
    (ht1 : LongCodeFolded t1)
    (hno :
      ¬ ∃ a : A,
          a ∈ localQuotientScoreDecode (q := q) ιA L κ t0 ∧
          θ a ∈ localQuotientScoreDecode (q := q) ιA L κ t1) :
    localQuotientOverlapScore (q := q) ιA θ L t0 t1
      ≤
    2 * Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) * κ := by
  classical
  let score0 : A → ℝ := fun a => localQuotientDecodeScore (q := q) L t0 (ιA a)
  let score1 : A → ℝ := fun a => localQuotientDecodeScore (q := q) L t1 (ιA a)
  have hpoint : ∀ a : A,
      score0 a * score1 (θ a) ≤ κ * score1 (θ a) + κ * score0 a := by
    intro a
    have hs0 : 0 ≤ score0 a := localQuotientDecodeScore_nonneg (q := q) L t0 (ιA a)
    have hs1 : 0 ≤ score1 (θ a) := localQuotientDecodeScore_nonneg (q := q) L t1 (ιA (θ a))
    by_cases h0 : κ ≤ score0 a
    · have h1not : ¬ κ ≤ score1 (θ a) := by
        intro h1
        apply hno
        refine ⟨a, ?_, ?_⟩
        · simp [localQuotientScoreDecode, score0, h0]
        · simp [localQuotientScoreDecode, score1, h1]
      have hs1le : score1 (θ a) ≤ κ := le_of_not_ge h1not
      have hprod_le : score0 a * score1 (θ a) ≤ score0 a * κ :=
        mul_le_mul_of_nonneg_left hs1le hs0
      have hextra : 0 ≤ κ * score1 (θ a) := mul_nonneg (le_of_lt hκ) hs1
      nlinarith
    · have hs0le : score0 a ≤ κ := le_of_not_ge h0
      have hprod_le : score0 a * score1 (θ a) ≤ κ * score1 (θ a) :=
        mul_le_mul_of_nonneg_right hs0le hs1
      have hextra : 0 ≤ κ * score0 a := mul_nonneg (le_of_lt hκ) hs0
      nlinarith
  have hsum_point :
      (∑ a : A, score0 a * score1 (θ a))
        ≤
      ∑ a : A, (κ * score1 (θ a) + κ * score0 a) := by
    exact Finset.sum_le_sum fun a _ha => hpoint a
  have hsum_rewrite :
      (∑ a : A, (κ * score1 (θ a) + κ * score0 a))
        =
      κ * (∑ a : A, score1 (θ a)) + κ * (∑ a : A, score0 a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpermθ :
      (∑ a : A, score1 (θ a)) = ∑ a : A, score1 a := by
    simpa using (Equiv.sum_comp θ (fun a : A => score1 a))
  have hperm0 :
      (∑ a : A, score0 a)
        =
      ∑ i : Fin R, localQuotientDecodeScore (q := q) L t0 i := by
    simpa [score0] using
      (Equiv.sum_comp ιA (fun i : Fin R => localQuotientDecodeScore (q := q) L t0 i))
  have hperm1 :
      (∑ a : A, score1 a)
        =
      ∑ i : Fin R, localQuotientDecodeScore (q := q) L t1 i := by
    simpa [score1] using
      (Equiv.sum_comp ιA (fun i : Fin R => localQuotientDecodeScore (q := q) L t1 i))
  have hmass0 :
      (∑ a : A, score0 a)
        ≤
      Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) := by
    rw [hperm0]
    exact localQuotientDecodeScore_sum_le (q := q) (R := R) L t0 ht0
  have hmass1 :
      (∑ a : A, score1 a)
        ≤
      Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) := by
    rw [hperm1]
    exact localQuotientDecodeScore_sum_le (q := q) (R := R) L t1 ht1
  unfold localQuotientOverlapScore
  change (∑ a : A, score0 a * score1 (θ a)) ≤
    2 * Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) * κ
  calc
    (∑ a : A, score0 a * score1 (θ a))
      ≤
    ∑ a : A, (κ * score1 (θ a) + κ * score0 a) := hsum_point
    _ =
    κ * (∑ a : A, score1 (θ a)) + κ * (∑ a : A, score0 a) := hsum_rewrite
    _ =
    κ * (∑ a : A, score1 a) + κ * (∑ a : A, score0 a) := by
      rw [hpermθ]
    _ ≤
    2 * Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ))) * κ := by
      nlinarith [hmass0, hmass1, le_of_lt hκ]

/--
Concrete folded cross pair-list soundness theorem obtained by thresholding decode scores.
-/
theorem localQuotientCrossAcceptance_pairListDecoder
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0)
    (ht1 : LongCodeFolded t1) :
    let C := Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ)))
    let τ :=
      (1 / (q : ℝ))
        + ρ ^ (L + 1) * (1 - 1 / (q : ℝ))
        + 2 * C * κ
    localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
      ≤
    τ + (1 - τ) *
      (if ∃ a : A,
          a ∈ localQuotientScoreDecode (q := q) ιA L κ t0 ∧
          θ a ∈ localQuotientScoreDecode (q := q) ιA L κ t1
       then 1 else 0) := by
  classical
  dsimp
  by_cases hcompat :
      ∃ a : A,
        a ∈ localQuotientScoreDecode (q := q) ιA L κ t0 ∧
        θ a ∈ localQuotientScoreDecode (q := q) ιA L κ t1
  · rw [ite_eq_left hcompat]
    have hle_one :=
      localQuotientCrossAcceptance_le_one (q := q) ιA θ ρ t0 t1 ⟨hρ0, hρ1⟩
    nlinarith
  · rw [ite_eq_right hcompat]
    have hoverlap :=
      localQuotientOverlapScore_le_two_mul_scoreMass_mul_kappa_of_no_compatible
        (q := q) (R := R) ιA θ L hκ t0 t1 ht0 ht1 hcompat
    have hfourier :=
      localQuotientCrossAcceptance_le_baseline_add_tail_add_overlap
        (q := q) (R := R) ιA θ hρ0 hρ1 L t0 t1 ht0 ht1
    nlinarith

/-- Concrete folded-table score-mass interface. -/
theorem localQuotientDecodeScoreMassBoundFolded_concrete
    {q R : ℕ} [NeZero q] :
    LocalQuotientDecodeScoreMassBoundFolded q R := by
  intro L t ht
  exact localQuotientDecodeScore_sum_le (q := q) (R := R) L t ht

/-- Honest dictator labels are selected by the score decoder when the threshold is below dictator mass. -/
theorem localQuotientScoreDecode_contains_dictator_label
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    (L : ℕ) (hL : 1 ≤ L)
    {κ : ℝ}
    (hκ : κ ≤ Real.sqrt (1 - 1 / (q : ℝ)))
    (a : A) :
    a ∈ localQuotientScoreDecode (q := q) ιA L κ
          (localQuotientDictator (q := q) ιA a) := by
  classical
  have hsum :
      ∑ b : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeFiber (localQuotientDictator (q := q) ιA a) b) (ιA a)
        =
      1 - 1 / (q : ℝ) := by
    change
      ∑ b : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeFiber (longCodeDictator (q := q) (R := R) (ιA a)) b) (ιA a)
        =
      1 - 1 / (q : ℝ)
    calc
      ∑ b : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeFiber (longCodeDictator (q := q) (R := R) (ιA a)) b) (ιA a)
        =
      ∑ b : LongCodeValue q,
          longCodeVariance
            (longCodeFiber (longCodeDictator (q := q) (R := R) (ιA a)) b) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          exact longCodeLowDegreeInfluence_dictator_fiber_eq_variance
            (q := q) (R := R) L hL (ιA a) b
      _ = 1 - 1 / (q : ℝ) := by
          exact sum_longCodeVariance_dictator_fibers_eq (q := q) (R := R) (ιA a)
  unfold localQuotientScoreDecode localQuotientDecodeScore
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsum]
  exact hκ

/-- Honest compatible dictator endpoints have a decoded compatible pair. -/
theorem localQuotientScoreDecode_honest_compatible_pair
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (L : ℕ) (hL : 1 ≤ L)
    {κ : ℝ}
    (hκ : κ ≤ Real.sqrt (1 - 1 / (q : ℝ)))
    (a : A) :
    ∃ b : A,
      b ∈ localQuotientScoreDecode (q := q) ιA L κ
            (localQuotientDictator (q := q) ιA a) ∧
      θ b ∈ localQuotientScoreDecode (q := q) ιA L κ
            (localQuotientDictator (q := q) ιA (θ a)) := by
  refine ⟨a, ?_, ?_⟩
  · exact localQuotientScoreDecode_contains_dictator_label
      (q := q) (R := R) ιA L hL hκ a
  · exact localQuotientScoreDecode_contains_dictator_label
      (q := q) (R := R) ιA L hL hκ (θ a)

/--
The cross Fourier-overlap theorem plus score-mass bound gives a concrete pair-list decoder.
-/
def localQuotientCrossAcceptancePairListDecoderOfOverlap
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hfourier : LocalQuotientCrossFourierOverlapBound q R)
    (hmass : LocalQuotientDecodeScoreMassBound q R)
    (hτ_nonneg :
      0 ≤
        (1 / q : ℝ) + ρ ^ (L + 1) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ)
    (hτ_lt_one :
      (1 / q : ℝ) + ρ ^ (L + 1) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ < 1) :
    SmallLocalPairListDecoder A (LongCodeFunc q R) (Equiv.Perm A) :=
  SmallLocalPairListDecoder.ofOverlapBound
    (A := A) (Table := LongCodeFunc q R) (Edge := Equiv.Perm A)
    (theta := fun θ => θ)
    (localValue := fun θ t0 t1 =>
      localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1)
    (score := fun t a => localQuotientDecodeScore (q := q) L t (ιA a))
    (C := Real.sqrt ((R : ℝ) * L * (1 - 1 / q)))
    (τ0 := (1 / q : ℝ) + ρ ^ (L + 1))
    (Λ := 1)
    (κ := κ)
    (hscore_nonneg := by
      intro t a
      exact localQuotientDecodeScore_nonneg (q := q) L t (ιA a))
    (hmass := by
      intro t
      have hsum := hmass L t
      have hperm :
          (∑ a : A, localQuotientDecodeScore (q := q) L t (ιA a))
            =
          ∑ i : Fin R, localQuotientDecodeScore (q := q) L t i := by
        simpa using (Equiv.sum_comp ιA (fun i => localQuotientDecodeScore (q := q) L t i))
      simpa [hperm] using hsum)
    (hlocal_nonneg := by
      intro θ t0 t1
      exact localQuotientCrossAcceptance_nonneg (q := q) ιA θ ρ t0 t1 ⟨hρ0, hρ1⟩)
    (hlocal_le_one := by
      intro θ t0 t1
      exact localQuotientCrossAcceptance_le_one (q := q) ιA θ ρ t0 t1 ⟨hρ0, hρ1⟩)
    (hoverlap := by
      intro θ t0 t1
      simpa [localQuotientOverlapScore, add_assoc] using
        hfourier ιA θ hρ0 hρ1 L t0 t1)
    (by simpa [one_mul, add_assoc, mul_assoc] using hτ_nonneg)
    (by simpa [one_mul, add_assoc, mul_assoc] using hτ_lt_one)
    hκ
    (by norm_num)

/-- Useful cross-pair decoder package from the note. -/
structure UsefulLocalCrossPairDecoder
    (q R : ℕ) [NeZero q]
    (A : Type*) [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (ρ : ℝ) where
  L : ℕ
  L_pos : 1 ≤ L
  κ : ℝ
  κ_pos : 0 < κ
  τ : ℝ
  τ_def :
    τ =
      (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
        2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ
  τ_nonneg : 0 ≤ τ
  τ_lt_one : τ < 1
  decode : LongCodeFunc q R → Finset A
  decode_def :
    decode = localQuotientScoreDecode (q := q) ιA L κ
  decode_card :
    ∀ t, LongCodeFolded t →
      ((decode t).card : ℝ) ≤
        Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) / κ
  sound :
    ∀ θ t0 t1,
      0 ≤ ρ →
      ρ ≤ 1 →
      LongCodeFolded t0 →
      LongCodeFolded t1 →
      localQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
        ≤
      τ + (1 - τ) *
        (if ∃ a : A, a ∈ decode t0 ∧ θ a ∈ decode t1 then 1 else 0)
  honest :
    ∀ θ a,
      0 ≤ ρ →
      ρ ≤ 1 →
      localQuotientCrossAcceptance (q := q) ιA θ ρ
        (localQuotientDictator (q := q) ιA a)
        (localQuotientDictator (q := q) ιA (θ a))
        =
      (1 / q : ℝ) + ρ * (1 - 1 / q)

/-- Package concrete parameters satisfying the threshold inequalities into a useful cross decoder. -/
def usefulLocalCrossPairDecoderOfParameters
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (ρ : ℝ)
    (L : ℕ) (hL : 1 ≤ L)
    {κ : ℝ} (hκ : 0 < κ)
    (hτ_nonneg :
      0 ≤
        (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ)
    (hτ_lt_one :
      (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ < 1) :
    UsefulLocalCrossPairDecoder q R A ιA ρ where
  L := L
  L_pos := hL
  κ := κ
  κ_pos := hκ
  τ :=
    (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
      2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ
  τ_def := rfl
  τ_nonneg := hτ_nonneg
  τ_lt_one := hτ_lt_one
  decode := localQuotientScoreDecode (q := q) ιA L κ
  decode_def := rfl
  decode_card := by
    intro t ht
    exact localQuotientScoreDecode_card_le (q := q) (R := R) ιA L hκ t ht
  sound := by
    intro θ t0 t1 hρ0 hρ1 ht0 ht1
    simpa using
      localQuotientCrossAcceptance_pairListDecoder
        (q := q) (R := R) ιA θ hρ0 hρ1 L hκ t0 t1 ht0 ht1
  honest := by
    intro θ a _hρ0 _hρ1
    exact localQuotientCrossAcceptance_honest_dictators_eq
      (q := q) (R := R) ιA θ ρ a

/-- Existence of a useful cross decoder with threshold at most any positive `η`, for every
correlation in `[0,1]`. -/
def UsefulLocalQuotientCrossPairDecoderExists
    (q R : ℕ) [NeZero q] : Prop :=
  ∀ {A : Type*} [Fintype A] [DecidableEq A],
    ∀ (ιA : A ≃ Fin R) {ρ η : ℝ},
      0 ≤ ρ → ρ ≤ 1 → 0 < η →
        ∃ D : UsefulLocalCrossPairDecoder q R A ιA ρ, D.τ ≤ η

/--
Parameter selection for the useful local cross decoder.

Assuming `0 < εloc < 1`, `1/q ≤ εloc/3`, and `0 < ρ < 1`, choose `L` to bound the geometric tail and a positive
threshold `κ` to bound the overlap term, obtaining a decoder with `τ ≤ εloc`.
-/
theorem exists_usefulLocalCrossPairDecoder
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    {ρ εloc : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < εloc)
    (hε_small : εloc < 1)
    (hqlarge : 1 / (q : ℝ) ≤ εloc / 3) :
    ∃ D : UsefulLocalCrossPairDecoder q R A ιA ρ, D.τ ≤ εloc := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ρ ^ n < εloc / 3 :=
    exists_pow_lt_of_lt_one (by positivity : 0 < εloc / 3) hρ1
  let L : ℕ := n + 1
  let C : ℝ := Real.sqrt ((R : ℝ) * (L : ℝ) * (1 - 1 / (q : ℝ)))
  let κ : ℝ := εloc / (6 * (C + 1))
  have hL : 1 ≤ L := by
    simp [L]
  have hfactor_nonneg : 0 ≤ (1 : ℝ) - 1 / (q : ℝ) :=
    one_sub_inv_natCast_nonneg_of_neZero q
  have hfactor_le_one : (1 : ℝ) - 1 / (q : ℝ) ≤ 1 := by
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
    linarith
  have htail_le_pow :
      ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) ≤ ρ ^ (L + 1) :=
    mul_le_of_le_one_right (pow_nonneg hρ0.le _) hfactor_le_one
  have hpow_mono : ρ ^ (L + 1) ≤ ρ ^ n := by
    have hnle : n ≤ L + 1 := by
      unfold L
      omega
    exact pow_le_pow_of_le_one hρ0.le hρ1.le hnle
  have htail_le :
      ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) ≤ εloc / 3 :=
    le_trans htail_le_pow (le_trans hpow_mono hn.le)
  have hC_nonneg : 0 ≤ C := by
    exact Real.sqrt_nonneg _
  have hCplus_pos : 0 < C + 1 := by
    nlinarith
  have hden_pos : 0 < 6 * (C + 1) := by
    positivity
  have hκ_pos : 0 < κ := by
    exact div_pos hε hden_pos
  have hC_div_le_one : C / (C + 1) ≤ 1 := by
    rw [div_le_iff₀ hCplus_pos]
    ring_nf
    nlinarith
  have hoverlap_le :
      2 * C * κ ≤ εloc / 3 := by
    calc
      2 * C * κ = (εloc / 3) * (C / (C + 1)) := by
        change 2 * C * (εloc / (6 * (C + 1))) =
          (εloc / 3) * (C / (C + 1))
        field_simp [hCplus_pos.ne']
        ring
      _ ≤ (εloc / 3) * 1 := by
        exact mul_le_mul_of_nonneg_left hC_div_le_one (by positivity)
      _ = εloc / 3 := by ring
  have htail_nonneg :
      0 ≤ ρ ^ (L + 1) * (1 - 1 / (q : ℝ)) :=
    mul_nonneg (pow_nonneg hρ0.le _) hfactor_nonneg
  have hoverlap_nonneg : 0 ≤ 2 * C * κ := by
    nlinarith [hC_nonneg, hκ_pos]
  have hτ_nonneg :
      0 ≤
        (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ := by
    have hC_eq :
        Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) = C := by
      simp [C]
    rw [hC_eq]
    have hbase_nonneg : 0 ≤ (1 / q : ℝ) := by positivity
    nlinarith
  have hτ_le :
      (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ
        ≤ εloc := by
    have hC_eq :
        Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) = C := by
      simp [C]
    rw [hC_eq]
    nlinarith [hqlarge, htail_le, hoverlap_le]
  have hτ_lt_one :
      (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
          2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ < 1 :=
    lt_of_le_of_lt hτ_le hε_small
  refine
    ⟨usefulLocalCrossPairDecoderOfParameters
      (q := q) (R := R) ιA ρ L hL (κ := κ) hκ_pos hτ_nonneg hτ_lt_one, ?_⟩
  change
    (1 / q : ℝ) + ρ ^ (L + 1) * (1 - 1 / q) +
        2 * Real.sqrt ((R : ℝ) * L * (1 - 1 / q)) * κ
      ≤ εloc
  exact hτ_le

end

end UniqueGames.ConstantRegime
