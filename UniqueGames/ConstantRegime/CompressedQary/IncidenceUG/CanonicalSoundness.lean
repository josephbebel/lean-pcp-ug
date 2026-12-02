import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.Canonical
import UniqueGames.ConstantRegime.CompressedQary.Incidence.NoiseWeight

/-!
# Canonical incidence UG soundness bridge

This file defines the shifted fixed-noise cross value controlled by a canonical deterministic
edge.  It proves the exact finite bridge from canonical edge satisfaction to shifted fixed-noise
acceptance, and then averages that bridge over the weighted incidence sampler.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
For a fixed sampled noise vector, compare two canonical tables up to one global output shift.
The shift is chosen after the sampled noise, matching the canonical edge relation.
-/
def canonicalFixedNoiseShiftedAcceptance
    (η : LongCodePoint q R)
    (T U : CanonicalFoldedLongCodeTable q R) : ℝ :=
  (Finset.univ : Finset (LongCodeValue q)).sup' Finset.univ_nonempty
    (fun c : LongCodeValue q =>
      Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
          then (1 : ℝ) else 0))

theorem canonicalFixedNoiseShiftedAcceptance_nonneg
    (η : LongCodePoint q R)
    (T U : CanonicalFoldedLongCodeTable q R) :
    0 ≤ canonicalFixedNoiseShiftedAcceptance (q := q) η T U := by
  classical
  have hcandidate :
      0 ≤ Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) (0 : LongCodeValue q) T.1 x =
            U.1 (x + η)
          then (1 : ℝ) else 0) :=
    Probability.avg_nonneg (fun x => by split_ifs <;> norm_num)
  exact le_trans hcandidate
    (Finset.le_sup' (s := (Finset.univ : Finset (LongCodeValue q)))
      (f := fun c : LongCodeValue q =>
        Probability.avg (fun x : LongCodePoint q R =>
          if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
            then (1 : ℝ) else 0))
      (Finset.mem_univ (0 : LongCodeValue q)))

theorem canonicalFixedNoiseShiftedAcceptance_le_one
    (η : LongCodePoint q R)
    (T U : CanonicalFoldedLongCodeTable q R) :
    canonicalFixedNoiseShiftedAcceptance (q := q) η T U ≤ 1 := by
  classical
  unfold canonicalFixedNoiseShiftedAcceptance
  refine (Finset.sup'_le_iff
    (s := (Finset.univ : Finset (LongCodeValue q))) (H := Finset.univ_nonempty)
    (f := fun c : LongCodeValue q =>
      Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
          then (1 : ℝ) else 0))
    (a := (1 : ℝ))).2 ?_
  intro c _hc
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
          then (1 : ℝ) else 0)
        ≤ Probability.avg (fun _x : LongCodePoint q R => (1 : ℝ)) := by
          refine Probability.avg_le_avg (α := LongCodePoint q R) ?_
          intro x
          split_ifs <;> norm_num
    _ = 1 := avg_const (α := LongCodePoint q R) (c := (1 : ℝ))

/-- Canonical edge equality gives shifted fixed-noise acceptance equal to one. -/
theorem canonicalFixedNoiseShiftedAcceptance_eq_one_of_transport_eq
    (η : LongCodePoint q R)
    (T U : CanonicalFoldedLongCodeTable q R)
    (htransport :
      U = canonicalLongCodeTransport (q := q) η T) :
    canonicalFixedNoiseShiftedAcceptance (q := q) η T U = 1 := by
  classical
  rcases
      (canonicalLongCodeTransport_eq_iff_exists_outputShift
        (q := q) (R := R) η T U).mp htransport with
    ⟨c, hc⟩
  have hcandidate :
      Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
          then (1 : ℝ) else 0) = 1 := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
            then (1 : ℝ) else 0)
          =
        Probability.avg (fun _x : LongCodePoint q R => (1 : ℝ)) := by
          apply avg_congr
          intro x
          rw [hc]
          simp [longCodeOutputShift, canonicalRawTableTransport]
      _ = 1 := avg_const (α := LongCodePoint q R) (c := (1 : ℝ))
  have hle :
      Probability.avg (fun x : LongCodePoint q R =>
        if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
          then (1 : ℝ) else 0)
        ≤ canonicalFixedNoiseShiftedAcceptance (q := q) η T U := by
    exact Finset.le_sup' (s := (Finset.univ : Finset (LongCodeValue q)))
      (f := fun c : LongCodeValue q =>
        Probability.avg (fun x : LongCodePoint q R =>
          if longCodeOutputShift (q := q) (R := R) c T.1 x = U.1 (x + η)
            then (1 : ℝ) else 0))
      (Finset.mem_univ c)
  exact le_antisymm
    (canonicalFixedNoiseShiftedAcceptance_le_one (q := q) η T U)
    (by
      rw [← hcandidate]
      exact hle)

/-- Edge satisfaction in the canonical incidence UG gives shifted fixed-noise acceptance `1`. -/
theorem incidenceCanonicalEdgeSat_shiftedAcceptance_eq_one
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R)
    (e : AffineProjectionIncidenceCompressedEdge G r)
    (hsat : (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).sat ℓ e) :
    canonicalFixedNoiseShiftedAcceptance (q := q)
        (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
        (ℓ (leftVertex e)) (ℓ (rightVertex e))
      =
    1 := by
  exact canonicalFixedNoiseShiftedAcceptance_eq_one_of_transport_eq
    (q := q) (R := R)
    (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
    (ℓ (leftVertex e)) (ℓ (rightVertex e)) hsat

/-- Weighted shifted fixed-noise value for canonical incidence labelings. -/
def incidenceCanonicalShiftedFixedNoiseValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R) : ℝ :=
  ∑ e : AffineProjectionIncidenceCompressedEdge G r,
    (w e : ℝ) *
      canonicalFixedNoiseShiftedAcceptance (q := q)
        (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
        (ℓ (leftVertex e)) (ℓ (rightVertex e))

/--
The canonical deterministic UG value is bounded by the shifted fixed-noise cross value.  This is
the exact soundness bridge needed before the shifted cross decoder theorem.
-/
theorem affineProjectionIncidenceCanonicalUG_value_le_shiftedFixedNoiseValue
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (ℓ :
      AffineProjectionIncidenceVertex G r →
        CanonicalFoldedLongCodeTable q R) :
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).val ℓ ≤
      incidenceCanonicalShiftedFixedNoiseValue (G := G) (r := r) ιA w ℓ := by
  classical
  let H := affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w
  have htot : (H.tot : ℝ) = 1 := by
    dsimp [H, affineProjectionIncidenceCanonicalUG, Games.Unique.UG.tot]
    rw [NNReal.coe_sum]
    exact hsum
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hsat_le :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e)
        ≤
      incidenceCanonicalShiftedFixedNoiseValue (G := G) (r := r) ιA w ℓ := by
    unfold incidenceCanonicalShiftedFixedNoiseValue
    refine Finset.sum_le_sum ?_
    intro e _he
    by_cases hsat : H.sat ℓ e
    · have hshift :
          canonicalFixedNoiseShiftedAcceptance (q := q)
              (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
              (ℓ (leftVertex e)) (ℓ (rightVertex e)) = 1 :=
        incidenceCanonicalEdgeSat_shiftedAcceptance_eq_one
          (G := G) (r := r) ιA w ℓ e hsat
      change (H.w e : ℝ) * route2UGSatIndicator H ℓ e ≤
        (w e : ℝ) *
          canonicalFixedNoiseShiftedAcceptance (q := q)
            (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
            (ℓ (leftVertex e)) (ℓ (rightVertex e))
      have hroute : route2UGSatIndicator H ℓ e = 1 := by
        simp [route2UGSatIndicator, hsat]
      rw [hroute, hshift]
      simp [H, affineProjectionIncidenceCanonicalUG]
    · have hnonneg :
          0 ≤ canonicalFixedNoiseShiftedAcceptance (q := q)
              (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
              (ℓ (leftVertex e)) (ℓ (rightVertex e)) :=
        canonicalFixedNoiseShiftedAcceptance_nonneg
          (q := q) (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
          (ℓ (leftVertex e)) (ℓ (rightVertex e))
      change (H.w e : ℝ) * route2UGSatIndicator H ℓ e ≤
        (w e : ℝ) *
          canonicalFixedNoiseShiftedAcceptance (q := q)
            (smallQueryLongCodePointEquiv (q := q) (r := r) ιA e.noise)
            (ℓ (leftVertex e)) (ℓ (rightVertex e))
      have hroute : route2UGSatIndicator H ℓ e = 0 := by
        simp [route2UGSatIndicator, hsat]
      rw [hroute, mul_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) hnonneg
  calc
    (affineProjectionIncidenceCanonicalUG (G := G) (r := r) ιA w).val ℓ
        =
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) / (H.tot : ℝ) := by
        rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos]
        rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator]
    _ ≤
      incidenceCanonicalShiftedFixedNoiseValue (G := G) (r := r) ιA w ℓ / (H.tot : ℝ) := by
        exact div_le_div_of_nonneg_right hsat_le (le_of_lt hpos)
    _ =
      incidenceCanonicalShiftedFixedNoiseValue (G := G) (r := r) ιA w ℓ := by
        rw [htot, div_one]

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
