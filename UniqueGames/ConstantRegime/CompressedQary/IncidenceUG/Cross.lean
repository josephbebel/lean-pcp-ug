import UniqueGames.ConstantRegime.CompressedQary.Incidence.LocalExpansion
import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeight
import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeightedUGSoundness

/-!
# Deterministic incidence cross Unique Games layer

This file supplies the concrete deterministic table constraint for the route-2 incidence cross
test.  The edge stores one additive noise vector `η`; the target table is the source table
translated by `η`.  Averaging these deterministic constraints with `incidenceNoiseWeight`
recovers the noisy local cross value.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Translate a long-code table by an additive noise point. -/
def longCodeTranslateTable
    (η : LongCodePoint q R) (F : LongCodeFunc q R) : LongCodeFunc q R :=
  fun y => F (y - η)

theorem longCodeTranslateTable_apply_add
    (η : LongCodePoint q R) (F : LongCodeFunc q R) (x : LongCodePoint q R) :
    longCodeTranslateTable η F (x + η) = F x := by
  unfold longCodeTranslateTable
  congr 1
  funext i
  simp

/-- Translating the domain preserves foldedness. -/
theorem longCodeTranslateTable_folded
    (η : LongCodePoint q R) (F : LongCodeFunc q R)
    (hF : LongCodeFolded (q := q) (R := R) F) :
    LongCodeFolded (q := q) (R := R) (longCodeTranslateTable η F) := by
  intro x c
  unfold longCodeTranslateTable
  have hpoint :
      x + longCodeConstPoint (q := q) (R := R) c - η =
        (x - η) + longCodeConstPoint (q := q) (R := R) c := by
    funext i
    simp [longCodeConstPoint]
    abel
  rw [hpoint]
  exact hF (x - η) c

/-- Transport small-query noise to a translated long-code point. -/
def longCodePointTranslateSmallQueryEquiv
    (ιA : SmallLabelSpace q r ≃ Fin R) (x : LongCodePoint q R) :
    SmallQuery q r ≃ LongCodePoint q R where
  toFun η := x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η
  invFun y := (smallQueryLongCodePointEquiv (q := q) (r := r) ιA).symm (y - x)
  left_inv η := by
    apply (smallQueryLongCodePointEquiv (q := q) (r := r) ιA).injective
    funext i
    simp
  right_inv y := by
    funext i
    simp

@[simp]
theorem longCodePointTranslateSmallQueryEquiv_apply
    (ιA : SmallLabelSpace q r ≃ Fin R) (x : LongCodePoint q R) (η : SmallQuery q r) :
    longCodePointTranslateSmallQueryEquiv (q := q) (r := r) ιA x η =
      x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η :=
  rfl

/-- Product noise is translation-invariant when the right point is written as `x + η`. -/
theorem longCodeKernel_add_right_eq_zero
    (ρ : ℝ) (x η : LongCodePoint q R) :
    longCodeKernel (q := q) (R := R) ρ x (x + η) =
      longCodeKernel (q := q) (R := R) ρ 0 η := by
  unfold longCodeKernel
  apply Finset.prod_congr rfl
  intro i _hi
  unfold longCodeCoordKernel
  by_cases h : η i = 0
  · simp [h]
  · have hx : x i + η i ≠ x i := by
      intro hx
      apply h
      exact add_left_cancel (a := x i) (by simpa [add_assoc, add_comm, add_left_comm] using hx)
    simp [h, hx]

/-- Pull scalar weights through a finite average and swap the finite sums. -/
theorem sum_mul_avg_eq_avg_sum_mul
    {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (f : α → β → ℝ) :
    (∑ a : α, w a * Probability.avg (f a)) =
      Probability.avg (fun b : β => ∑ a : α, w a * f a b) := by
  calc
    (∑ a : α, w a * Probability.avg (f a)) =
        ∑ a : α, Probability.avg (fun b : β => w a * f a b) := by
          apply Finset.sum_congr rfl
          intro a _ha
          unfold Probability.avg
          rw [← Finset.mul_sum]
          ring
    _ = Probability.avg (fun b : β => ∑ a : α, w a * f a b) := by
          exact sum_avg_eq_avg_sum (f := fun a b => w a * f a b)

/--
For identity quotient transport, local cross acceptance is the average over additive noise
vectors and a uniform left query.
-/
theorem localQuotientCrossAcceptance_refl_eq_sum_noise_shift
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) :
    localQuotientCrossAcceptance (q := q) ιA (Equiv.refl (SmallLabelSpace q r)) ρ t0 t1 =
      ∑ η : SmallQuery q r,
        SmallQuery.noiseKernel ιA ρ η *
          Probability.avg (fun x : LongCodePoint q R =>
            if t0 x = t1 (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
              then (1 : ℝ) else 0) := by
  rw [localQuotientCrossAcceptance_eq_avg_kernel_eqIndicator]
  rw [sum_mul_avg_eq_avg_sum_mul]
  apply avg_congr
  intro x
  have hsum_equiv :
      (∑ η : SmallQuery q r,
          SmallQuery.noiseKernel ιA ρ η *
            (if t0 x = t1 (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
              then (1 : ℝ) else 0)) =
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            (if t0 x = t1 y then (1 : ℝ) else 0) := by
    exact Fintype.sum_equiv
      (longCodePointTranslateSmallQueryEquiv (q := q) (r := r) ιA x)
      (fun η : SmallQuery q r =>
        SmallQuery.noiseKernel ιA ρ η *
          (if t0 x = t1 (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
            then (1 : ℝ) else 0))
      (fun y : LongCodePoint q R =>
        longCodeKernel (q := q) (R := R) ρ x y *
          (if t0 x = t1 y then (1 : ℝ) else 0))
      (by
        intro η
        change
          longCodeKernel (q := q) (R := R) ρ 0
              (smallQueryLongCodePointEquiv (q := q) (r := r) ιA η) *
            (if t0 x = t1 (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
              then (1 : ℝ) else 0) =
          longCodeKernel (q := q) (R := R) ρ x
              (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η) *
            (if t0 x = t1 (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
              then (1 : ℝ) else 0)
        rw [longCodeKernel_add_right_eq_zero])
  rw [hsum_equiv]
  apply Finset.sum_congr rfl
  intro y _hy
  congr 1
  have hperm :
      longCodePermutePoint (q := q) (R := R)
          (localQuotientTransportFin ιA (Equiv.refl (SmallLabelSpace q r))) y = y := by
    funext i
    simp [longCodePermutePoint, localQuotientTransportFin]
  simp [localQuotientTransportTable, hperm]

/-- Fixed-noise cross acceptance for native folded incidence table labels. -/
def incidenceRawFoldedFixedNoiseAcceptance
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (η : SmallQuery q r)
    (t0 t1 : FoldedIncidenceTableLabel (q := q) (r := r) ιA) : ℝ :=
  Probability.avg (fun x : LongCodePoint q R =>
    if (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t0.1) x =
        (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t1.1)
          (x + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
      then (1 : ℝ) else 0)

theorem incidenceRawFoldedFixedNoiseAcceptance_nonneg
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (η : SmallQuery q r)
    (t0 t1 : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    0 ≤ incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA η t0 t1 := by
  unfold incidenceRawFoldedFixedNoiseAcceptance
  exact Probability.avg_nonneg (fun x => by split_ifs <;> norm_num)

theorem incidenceRawFoldedCrossLocalValue_eq_sum_noise_fixed
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t0 t1 : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    (incidenceRawFoldedCrossPairListDecoder
        (G := G) (r := r) ιA hρ0 hρ1 Dcross).localValue e t0 t1 =
      ∑ η : SmallQuery q r,
        SmallQuery.noiseKernel ιA ρ η *
          incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA η t0 t1 := by
  change
    localQuotientCrossAcceptance (q := q) ιA
        (Equiv.refl (SmallLabelSpace q r)) ρ
        (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t0.1)
        (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t1.1)
      =
      ∑ η : SmallQuery q r,
        SmallQuery.noiseKernel ιA ρ η *
          incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA η t0 t1
  rw [localQuotientCrossAcceptance_refl_eq_sum_noise_shift]
  rfl

/-- Deterministic raw table map for one sampled additive-noise cross constraint. -/
def incidenceCrossTableMap
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t : AffineProjectionIncidenceTableLabel q r) :
    AffineProjectionIncidenceTableLabel q r :=
  (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA).symm
    (longCodeTranslateTable
      (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t))

@[simp]
theorem incidenceCrossTableMap_toLongCode
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t : AffineProjectionIncidenceTableLabel q r) :
    incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA
        (incidenceCrossTableMap (G := G) (r := r) ιA e t)
      =
    longCodeTranslateTable
      (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t) := by
  simp [incidenceCrossTableMap]

/-- Deterministic folded table map for one sampled additive-noise cross constraint. -/
def incidenceFoldedCrossTableMap
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    FoldedIncidenceTableLabel (q := q) (r := r) ιA :=
  ⟨incidenceCrossTableMap (G := G) (r := r) ιA e t.1, by
    rw [incidenceCrossTableMap_toLongCode]
    exact longCodeTranslateTable_folded
      (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t.1)
      t.2⟩

@[simp]
theorem incidenceFoldedCrossTableMap_coe_toLongCode
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (t : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA
        (incidenceFoldedCrossTableMap (G := G) (r := r) ιA e t).1
      =
    longCodeTranslateTable
      (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t.1) :=
  incidenceCrossTableMap_toLongCode (G := G) (r := r) ιA e t.1

theorem route2UGSatIndicator_le_fixedNoiseAcceptance_foldedCross
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA)
    (e : AffineProjectionIncidenceCompressedEdge G r) :
    route2UGSatIndicator
        (affineProjectionIncidenceFoldedCompressedUG
          (G := G) (r := r) ιA w
          (incidenceFoldedCrossTableMap (G := G) (r := r) ιA))
        ℓ e
      ≤
    incidenceRawFoldedFixedNoiseAcceptance
      (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)) := by
  classical
  let H :=
    affineProjectionIncidenceFoldedCompressedUG
      (G := G) (r := r) ιA w
      (incidenceFoldedCrossTableMap (G := G) (r := r) ιA)
  by_cases hsat : H.sat ℓ e
  · have htable :
        incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA (ℓ (rightVertex e)).1 =
          longCodeTranslateTable
            (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
            (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA (ℓ (leftVertex e)).1) := by
      have hraw :=
        congrArg
          (fun t : FoldedIncidenceTableLabel (q := q) (r := r) ιA =>
            incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t.1)
          hsat
      simpa [H, affineProjectionIncidenceFoldedCompressedUG] using hraw
    have hfixed :
        incidenceRawFoldedFixedNoiseAcceptance
          (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)) = 1 := by
      calc
        incidenceRawFoldedFixedNoiseAcceptance
            (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e))
            =
          Probability.avg (fun _x : LongCodePoint q R => (1 : ℝ)) := by
            unfold incidenceRawFoldedFixedNoiseAcceptance
            apply avg_congr
            intro x
            rw [htable]
            simp [longCodeTranslateTable_apply_add]
        _ = 1 := avg_const (α := LongCodePoint q R) (c := (1 : ℝ))
    simp [route2UGSatIndicator, H, hsat, hfixed]
  · have hnonneg :=
      incidenceRawFoldedFixedNoiseAcceptance_nonneg
        (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e))
    simp [route2UGSatIndicator, H, hsat, hnonneg]

/--
The kernel-weighted average of the deterministic fixed-noise cross predicates is exactly the
raw-folded local cross compressed value.
-/
theorem incidenceNoiseWeight_fixedNoiseAcceptance_eq_rawFoldedCompressedValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    (∑ e : AffineProjectionIncidenceCompressedEdge G r,
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ e : ℝ) *
          incidenceRawFoldedFixedNoiseAcceptance
            (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)))
      =
    (incidenceRawFoldedCrossPairListDecoder
        (G := G) (r := r) ιA hρ0 hρ1 Dcross).compressedValue
      (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      leftVertex
      rightVertex
      ℓ := by
  classical
  let B := (G.U × Fin D) × QuotientPatch q G.b r
  let K := SmallQuery q r
  let edgeOf : B × K → AffineProjectionIncidenceCompressedEdge G r :=
    fun p => (incidenceBaseNoiseEquiv (G := G) (r := r)).symm p
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  have hleft :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (w e : ℝ) *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)))
        =
      ∑ p : B × K,
          (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA p.2
              (ℓ (leftVertex (edgeOf p))) (ℓ (rightVertex (edgeOf p))) := by
    exact Fintype.sum_equiv
      (incidenceBaseNoiseEquiv (G := G) (r := r))
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        (w e : ℝ) *
          incidenceRawFoldedFixedNoiseAcceptance
            (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)))
      (fun p : B × K =>
        (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
          incidenceRawFoldedFixedNoiseAcceptance
            (q := q) (r := r) ιA p.2
            (ℓ (leftVertex (edgeOf p))) (ℓ (rightVertex (edgeOf p))))
      (by
        intro e
        rfl)
  have hright :
      Dloc.compressedValue w leftVertex rightVertex ℓ =
      ∑ p : B × K,
          (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
            Dloc.localValue (edgeOf p)
              (ℓ (leftVertex (edgeOf p))) (ℓ (rightVertex (edgeOf p))) := by
    unfold SmallLocalPairListDecoder.compressedValue CompatibleEdgeMass.weightedValue
    exact Fintype.sum_equiv
      (incidenceBaseNoiseEquiv (G := G) (r := r))
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        (w e : ℝ) * Dloc.localValue e (ℓ (leftVertex e)) (ℓ (rightVertex e)))
      (fun p : B × K =>
        (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
          Dloc.localValue (edgeOf p)
            (ℓ (leftVertex (edgeOf p))) (ℓ (rightVertex (edgeOf p))))
      (by
        intro e
        rfl)
  rw [hleft, hright]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _hb
  let e0 : AffineProjectionIncidenceCompressedEdge G r := edgeOf (b, (default : K))
  have hleftVertex :
      ∀ η : K, leftVertex (edgeOf (b, η)) = leftVertex e0 := by
    intro η
    rcases b with ⟨⟨u, k⟩, patch⟩
    rfl
  have hrightVertex :
      ∀ η : K, rightVertex (edgeOf (b, η)) = rightVertex e0 := by
    intro η
    rcases b with ⟨⟨u, k⟩, patch⟩
    rfl
  have hlocal :
      Dloc.localValue e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) =
        ∑ η : K,
          SmallQuery.noiseKernel ιA ρ η *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA η (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) := by
    exact incidenceRawFoldedCrossLocalValue_eq_sum_noise_fixed
      (G := G) (r := r) ιA hρ0 hρ1 Dcross e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0))
  calc
    ∑ η : K,
        (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ η) *
          incidenceRawFoldedFixedNoiseAcceptance
            (q := q) (r := r) ιA η
            (ℓ (leftVertex (edgeOf (b, η)))) (ℓ (rightVertex (edgeOf (b, η))))
      =
        (Fintype.card B : ℝ)⁻¹ *
          ∑ η : K,
            SmallQuery.noiseKernel ιA ρ η *
              incidenceRawFoldedFixedNoiseAcceptance
                (q := q) (r := r) ιA η (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η _hη
          rw [hleftVertex η, hrightVertex η]
          ring
    _ =
        (Fintype.card B : ℝ)⁻¹ *
          Dloc.localValue e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) := by
          rw [← hlocal]
    _ =
        (Fintype.card B : ℝ)⁻¹ *
          (∑ η : K,
            SmallQuery.noiseKernel ιA ρ η *
              Dloc.localValue e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0))) := by
          have hsumNoise :
              ∑ η : K, SmallQuery.noiseKernel ιA ρ η = 1 :=
            SmallQuery.sum_noiseKernel_eq_one (q := q) (r := r) (R := R) ιA ρ
          rw [← Finset.sum_mul, hsumNoise]
          ring
    _ =
      ∑ η : K,
        (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ η) *
          Dloc.localValue (edgeOf (b, η))
            (ℓ (leftVertex (edgeOf (b, η)))) (ℓ (rightVertex (edgeOf (b, η)))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η _hη
          rw [hleftVertex η, hrightVertex η]
          change
            (Fintype.card B : ℝ)⁻¹ *
                (SmallQuery.noiseKernel ιA ρ η *
                Dloc.localValue e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0))) =
              ((Fintype.card B : ℝ)⁻¹ * SmallQuery.noiseKernel ιA ρ η) *
                Dloc.localValue (edgeOf (b, η)) (ℓ (leftVertex e0)) (ℓ (rightVertex e0))
          rw [show
              Dloc.localValue (edgeOf (b, η)) (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) =
                Dloc.localValue e0 (ℓ (leftVertex e0)) (ℓ (rightVertex e0)) by rfl]
          ring

/--
The concrete deterministic folded cross UG is bounded by the noise-weighted raw-folded local
cross compressed value.  This is the aggregate replacement for the too-strong per-edge `hpoint`
hypothesis against the fully noise-averaged local value.
-/
theorem affineProjectionIncidenceFoldedCrossUG_value_le_rawFoldedCompressedValue_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    (affineProjectionIncidenceFoldedCompressedUG
        (G := G) (r := r) ιA
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
        (incidenceFoldedCrossTableMap (G := G) (r := r) ιA)).val ℓ
      ≤
    (incidenceRawFoldedCrossPairListDecoder
        (G := G) (r := r) ιA hρ0 hρ1 Dcross).compressedValue
      (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      leftVertex
      rightVertex
      ℓ := by
  classical
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let H :=
    affineProjectionIncidenceFoldedCompressedUG
      (G := G) (r := r) ιA w
      (incidenceFoldedCrossTableMap (G := G) (r := r) ιA)
  have hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1 :=
    incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  have htot : (H.tot : ℝ) = 1 := by
    dsimp [H, affineProjectionIncidenceFoldedCompressedUG, Games.Unique.UG.tot]
    rw [NNReal.coe_sum]
    exact hsum
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hsat_le_fixed :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e)
        ≤
      ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (w e : ℝ) *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)) := by
    refine Finset.sum_le_sum ?_
    intro e _he
    exact mul_le_mul_of_nonneg_left
      (route2UGSatIndicator_le_fixedNoiseAcceptance_foldedCross
        (G := G) (r := r) ιA w ℓ e)
      (NNReal.coe_nonneg (H.w e))
  calc
    (affineProjectionIncidenceFoldedCompressedUG
        (G := G) (r := r) ιA w
        (incidenceFoldedCrossTableMap (G := G) (r := r) ιA)).val ℓ
        =
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) / (H.tot : ℝ) := by
        rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos]
        rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator]
    _ ≤
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (w e : ℝ) *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e))) /
        (H.tot : ℝ) := by
        exact div_le_div_of_nonneg_right hsat_le_fixed (le_of_lt hpos)
    _ =
      ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (w e : ℝ) *
            incidenceRawFoldedFixedNoiseAcceptance
              (q := q) (r := r) ιA e.noise (ℓ (leftVertex e)) (ℓ (rightVertex e)) := by
        rw [htot, div_one]
    _ =
      (incidenceRawFoldedCrossPairListDecoder
          (G := G) (r := r) ιA hρ0 hρ1 Dcross).compressedValue
        w leftVertex rightVertex ℓ := by
        exact incidenceNoiseWeight_fixedNoiseAcceptance_eq_rawFoldedCompressedValue
          (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ

/--
Concrete noise-weighted folded incidence cross UG soundness in the route-2 half-baseline regime.
-/
theorem affineProjectionIncidenceFoldedCrossUG_value_le_eleven_sixteen_noiseWeighted
    (ιA : SmallLabelSpace q r ≃ Fin R)
    {ρ η s γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (hη0 : 0 < η)
    (hγ : γ ≤ 1 / 16)
    (hτ : Dcross.τ ≤ 1 / 2 + γ)
    (hη : η ≤ γ)
    (hs0 : 0 ≤ s)
    (houterContribution :
      ((Nat.ceil (1 / (incidenceExplainerDensity q r G * η)) + 1 : ℕ) : ℝ)^2 * s ≤ γ)
    (houterSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∀ ℓ :
      AffineProjectionIncidenceVertex G r →
        FoldedIncidenceTableLabel (q := q) (r := r) ιA,
      (affineProjectionIncidenceFoldedCompressedUG
          (G := G) (r := r) ιA
          (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
          (incidenceFoldedCrossTableMap (G := G) (r := r) ιA)).val ℓ
        ≤ 11 / 16 := by
  intro ℓ
  let w := incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩
  let Dloc :=
    incidenceRawFoldedCrossPairListDecoder
      (G := G) (r := r) ιA hρ0 hρ1 Dcross
  exact le_trans
    (affineProjectionIncidenceFoldedCrossUG_value_le_rawFoldedCompressedValue_noiseWeighted
      (G := G) (r := r) ιA hρ0 hρ1 Dcross ℓ)
    (incidencePairDecoder_value_le_eleven_sixteen_twoSided_weighted_of_half_baseline_budget
      (G := G) (r := r) Dloc w leftVertex rightVertex ℓ hη0
      (incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      (incidenceNoiseWeight_incidenceMarginalDominated (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
      hγ hτ hη hs0 houterContribution houterSound)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
