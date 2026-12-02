import UniqueGames.ConstantRegime.CompressedQary.Canonical.Query
import UniqueGames.ConstantRegime.CompressedQary.IncidenceUG.Cross

/-!
# Canonical-query sampled cross Unique Game

This file implements the sampled-equality deterministic surface for the canonical-query route.
Vertices are incidence patches paired with canonical local queries, labels are `ZMod q`, and
each edge samples a raw source query together with the existing kernel-weighted
incidence/noise edge.

The raw source query is decomposed into its canonical representative and output shift at the
endpoints, so the deterministic equality edge is a genuine unique constraint on `ZMod q`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Vertices for the sampled-cross UG: an incidence patch and a canonical local query. -/
abbrev SampledCrossVertex (G : AffineProjectionOuter q D) (r : ℕ) :=
  AffineProjectionIncidenceVertex G r × SmallQuery.CanonQuery q r

/--
Sampled equality edges.  The `baseEdge` already contains the outer incidence, quotient patch, and
local noise vector; `srcRaw` is the uniformly sampled raw source query.
-/
structure SampledCrossEdge (G : AffineProjectionOuter q D) (r : ℕ) where
  baseEdge : AffineProjectionIncidenceCompressedEdge G r
  srcRaw : SmallQuery q r

namespace SampledCrossEdge

def equivProd :
    SampledCrossEdge G r ≃
      AffineProjectionIncidenceCompressedEdge G r × SmallQuery q r where
  toFun e := (e.baseEdge, e.srcRaw)
  invFun p := ⟨p.1, p.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    cases p
    rfl

instance instFintype : Fintype (SampledCrossEdge G r) :=
  Fintype.ofEquiv _ (equivProd (G := G) (r := r)).symm

/-- Source canonical query of a sampled edge. -/
def srcQuery (e : SampledCrossEdge G r) : SmallQuery.CanonQuery q r :=
  SmallQuery.canonQuery e.srcRaw

/-- Target raw query after applying the sampled local-noise vector. -/
def tgtRaw (e : SampledCrossEdge G r) : SmallQuery q r :=
  e.srcRaw + e.baseEdge.noise

/-- Target canonical query. -/
def tgtQuery (e : SampledCrossEdge G r) : SmallQuery.CanonQuery q r :=
  SmallQuery.canonQuery e.tgtRaw

/-- The output shift needed to express sampled equality on canonical-query labels. -/
def outputShift (e : SampledCrossEdge G r) : LongCodeValue q :=
  SmallQuery.queryShift e.srcRaw - SmallQuery.queryShift e.tgtRaw

/-- Additive permutation of the `ZMod q` label alphabet. -/
def addValueEquiv (c : LongCodeValue q) : Equiv.Perm (LongCodeValue q) where
  toFun z := z + c
  invFun z := z - c
  left_inv z := by
    simp [sub_eq_add_neg, add_assoc, add_comm]
  right_inv z := by
    simp [sub_eq_add_neg, add_comm]

@[simp]
theorem addValueEquiv_apply (c z : LongCodeValue q) :
    addValueEquiv (q := q) c z = z + c :=
  rfl

/-- Sampled-cross unique constraint on `ZMod q` labels. -/
def sampledCrossPerm (e : SampledCrossEdge G r) : Equiv.Perm (LongCodeValue q) :=
  addValueEquiv (q := q) e.outputShift

/-- Product weight: kernel-weighted incidence/noise edge and uniform raw source query. -/
def sampledCrossWeight
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : SampledCrossEdge G r) : NNReal :=
  ⟨(incidenceNoiseWeight (G := G) (r := r) ιA hρ e.baseEdge : ℝ) *
      (Fintype.card (SmallQuery q r) : ℝ)⁻¹,
    by
      exact mul_nonneg (NNReal.coe_nonneg _)
        (inv_nonneg.mpr (by positivity))⟩

@[simp]
theorem sampledCrossWeight_coe
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : SampledCrossEdge G r) :
    (sampledCrossWeight (G := G) (r := r) ιA hρ e : ℝ) =
      (incidenceNoiseWeight (G := G) (r := r) ιA hρ e.baseEdge : ℝ) *
        (Fintype.card (SmallQuery q r) : ℝ)⁻¹ :=
  rfl

theorem sampledCrossWeight_sum_eq_one
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ e : SampledCrossEdge G r,
      (sampledCrossWeight (G := G) (r := r) ιA hρ e : ℝ)) = 1 := by
  classical
  have hcard : (Fintype.card (SmallQuery q r) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (SmallQuery q r) ≠ 0)
  have hsum_equiv :
      (∑ e : SampledCrossEdge G r,
          (sampledCrossWeight (G := G) (r := r) ιA hρ e : ℝ)) =
      ∑ p : AffineProjectionIncidenceCompressedEdge G r × SmallQuery q r,
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ p.1 : ℝ) *
          (Fintype.card (SmallQuery q r) : ℝ)⁻¹ := by
    exact Fintype.sum_equiv
      (equivProd (G := G) (r := r))
      (fun e : SampledCrossEdge G r =>
        (sampledCrossWeight (G := G) (r := r) ιA hρ e : ℝ))
      (fun p : AffineProjectionIncidenceCompressedEdge G r × SmallQuery q r =>
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ p.1 : ℝ) *
          (Fintype.card (SmallQuery q r) : ℝ)⁻¹)
      (by intro e; rfl)
  rw [hsum_equiv, Fintype.sum_prod_type]
  calc
    ∑ e : AffineProjectionIncidenceCompressedEdge G r,
        ∑ _x : SmallQuery q r,
          (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
            (Fintype.card (SmallQuery q r) : ℝ)⁻¹
      =
    ∑ e : AffineProjectionIncidenceCompressedEdge G r,
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e _he
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.card_univ]
        field_simp [hcard]
    _ = 1 :=
        incidenceNoiseWeight_sum_eq_one (G := G) (r := r) ιA hρ

end SampledCrossEdge

/-- The sampled-equality canonical-query Unique Game. -/
def affineProjectionIncidenceSampledCrossUG
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (SampledCrossVertex G r)
      (LongCodeValue q)
      (SampledCrossEdge G r) where
  src e := (leftVertex e.baseEdge, e.srcQuery)
  tgt e := (rightVertex e.baseEdge, e.tgtQuery)
  π e := e.sampledCrossPerm
  w e := e.sampledCrossWeight (G := G) (r := r) ιA hρ

theorem affineProjectionIncidenceSampledCrossUG_tot_eq_one
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ).tot : ℝ) = 1 := by
  dsimp [affineProjectionIncidenceSampledCrossUG, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  exact SampledCrossEdge.sampledCrossWeight_sum_eq_one
    (G := G) (r := r) ιA hρ

/-- Folded raw table induced by a sampled-cross UG labeling at one incidence patch. -/
def sampledCrossFoldedRawTable
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q)
    (v : AffineProjectionIncidenceVertex G r) :
    AffineProjectionIncidenceTableLabel q r :=
  fun x => SmallQuery.foldExtend (fun ξ => ℓ (v, ξ)) x

/-- The induced raw table is folded after transport to long-code coordinates. -/
theorem sampledCrossFoldedRawTable_folded
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q)
    (v : AffineProjectionIncidenceVertex G r) :
    LongCodeFolded
      (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA
        (sampledCrossFoldedRawTable (G := G) (r := r) ℓ v)) := by
  exact SmallQuery.foldExtend_toLongCode_folded (q := q) (r := r) (R := R) ιA
    (fun ξ => ℓ (v, ξ))

/-- Folded raw table-label subtype induced by a sampled-cross UG labeling. -/
def sampledCrossFoldedRawLabel
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q)
    (v : AffineProjectionIncidenceVertex G r) :
    FoldedIncidenceTableLabel (q := q) (r := r) ιA :=
  ⟨sampledCrossFoldedRawTable (G := G) (r := r) ℓ v,
    sampledCrossFoldedRawTable_folded (G := G) (r := r) ιA ℓ v⟩

theorem sampledCrossEdge_accept_iff_foldedCross_eq
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q)
    (e : SampledCrossEdge G r) :
    (affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ).sat ℓ e ↔
      sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e.baseEdge) e.srcRaw =
        sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e.baseEdge) e.tgtRaw := by
  constructor
  · intro h
    dsimp [Games.Unique.UG.sat, affineProjectionIncidenceSampledCrossUG,
      sampledCrossFoldedRawTable, SampledCrossEdge.sampledCrossPerm,
      SampledCrossEdge.addValueEquiv, SampledCrossEdge.outputShift,
      SampledCrossEdge.srcQuery, SampledCrossEdge.tgtQuery, SmallQuery.foldExtend] at h ⊢
    rw [h]
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  · intro h
    dsimp [Games.Unique.UG.sat, affineProjectionIncidenceSampledCrossUG,
      sampledCrossFoldedRawTable, SampledCrossEdge.sampledCrossPerm,
      SampledCrossEdge.addValueEquiv, SampledCrossEdge.outputShift,
      SampledCrossEdge.srcQuery, SampledCrossEdge.tgtQuery, SmallQuery.foldExtend] at h ⊢
    have := congrArg (fun z => z - SmallQuery.queryShift e.tgtRaw) h
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm

theorem sampledCrossSatIndicator_eq_eqIndicator
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q)
    (e : SampledCrossEdge G r) :
    route2UGSatIndicator
        (affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ)
        ℓ e
      =
    if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e.baseEdge) e.srcRaw =
        sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e.baseEdge) e.tgtRaw
      then (1 : ℝ) else 0 := by
  classical
  by_cases hsat :
      (affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ).sat ℓ e
  · have heq :=
      (sampledCrossEdge_accept_iff_foldedCross_eq
        (G := G) (r := r) ιA hρ ℓ e).mp hsat
    simp [route2UGSatIndicator, hsat, heq]
  · have hne :
      sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e.baseEdge) e.srcRaw ≠
        sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e.baseEdge) e.tgtRaw := by
      intro heq
      exact hsat
        ((sampledCrossEdge_accept_iff_foldedCross_eq
          (G := G) (r := r) ιA hρ ℓ e).mpr heq)
    simp [route2UGSatIndicator, hsat, hne]

/-- Fixed-noise raw folded acceptance, rewritten as an average over native small queries. -/
theorem incidenceRawFoldedFixedNoiseAcceptance_eq_avg_smallQuery
    (ιA : SmallLabelSpace q r ≃ Fin R)
    (η : SmallQuery q r)
    (t0 t1 : FoldedIncidenceTableLabel (q := q) (r := r) ιA) :
    incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA η t0 t1 =
      Probability.avg (fun x : SmallQuery q r =>
        if t0.1 x = t1.1 (x + η) then (1 : ℝ) else 0) := by
  classical
  unfold incidenceRawFoldedFixedNoiseAcceptance
  symm
  refine avg_equiv
    (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
      (q := q) (r := r) ιA)
    (fun x : SmallQuery q r =>
      if t0.1 x = t1.1 (x + η) then (1 : ℝ) else 0)
    (fun y : LongCodePoint q R =>
      if (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t0.1) y =
          (incidenceTableLabelLongCodeFuncEquiv (q := q) (r := r) ιA t1.1)
            (y + smallQueryLongCodePointEquiv (q := q) (r := r) ιA η)
        then (1 : ℝ) else 0) ?_
  intro x
  have hsum :
      (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
          (q := q) (r := r) ιA).symm
        ((AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
            (q := q) (r := r) ιA) x +
          AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
            (q := q) (r := r) ιA η)
        = x + η := by
    apply (AffineProjectionIncidenceCompressedEdge.smallQueryLongCodePointEquiv
      (q := q) (r := r) ιA).injective
    simp [SmallQuery.smallQueryLongCodePointEquiv_add]
  simp [hsum]

/--
The sampled-cross UG value is the kernel-weighted average of the fixed-noise raw folded equality
tests induced by the labeling.
-/
theorem sampledCrossUG_value_eq_fixedNoiseAverage
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q) :
    (affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ).val ℓ =
      ∑ e : AffineProjectionIncidenceCompressedEdge G r,
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
          incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA e.noise
            (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ (leftVertex e))
            (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ (rightVertex e)) := by
  classical
  let H := affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA hρ
  have htot : (H.tot : ℝ) = 1 :=
    affineProjectionIncidenceSampledCrossUG_tot_eq_one (G := G) (r := r) ιA hρ
  have hpos : 0 < (H.tot : ℝ) := by
    rw [htot]
    norm_num
  have hcard : (Fintype.card (SmallQuery q r) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (SmallQuery q r) ≠ 0)
  calc
    H.val ℓ =
        (∑ e : SampledCrossEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e) / (H.tot : ℝ) := by
        rw [Games.Unique.UG.val_eq_div_of_tot_pos (G := H) (ℓ := ℓ) hpos]
        rw [route2UGSatWeight_coe_eq_sum_weight_mul_satIndicator]
    _ =
        ∑ e : SampledCrossEdge G r,
          (H.w e : ℝ) * route2UGSatIndicator H ℓ e := by
        rw [htot, div_one]
    _ =
        ∑ p : AffineProjectionIncidenceCompressedEdge G r × SmallQuery q r,
          ((incidenceNoiseWeight (G := G) (r := r) ιA hρ p.1 : ℝ) *
              (Fintype.card (SmallQuery q r) : ℝ)⁻¹) *
            (if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex p.1) p.2 =
                sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex p.1) (p.2 + p.1.noise)
              then (1 : ℝ) else 0) := by
        exact Fintype.sum_equiv
          (SampledCrossEdge.equivProd (G := G) (r := r))
          (fun e : SampledCrossEdge G r =>
            (H.w e : ℝ) * route2UGSatIndicator H ℓ e)
          (fun p : AffineProjectionIncidenceCompressedEdge G r × SmallQuery q r =>
            ((incidenceNoiseWeight (G := G) (r := r) ιA hρ p.1 : ℝ) *
                (Fintype.card (SmallQuery q r) : ℝ)⁻¹) *
              (if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex p.1) p.2 =
                  sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex p.1)
                    (p.2 + p.1.noise)
                then (1 : ℝ) else 0))
          (by
            intro e
            dsimp [H]
            rw [sampledCrossSatIndicator_eq_eqIndicator
              (G := G) (r := r) ιA hρ ℓ e]
            rfl)
    _ =
        ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
            Probability.avg (fun x : SmallQuery q r =>
              if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e) x =
                  sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e)
                    (x + e.noise)
                then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro e _he
        change
          (∑ y : SmallQuery q r,
              (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
                (Fintype.card (SmallQuery q r) : ℝ)⁻¹ *
                  (if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e) y =
                      sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e)
                        (y + e.noise)
                    then (1 : ℝ) else 0))
            =
          (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
            Probability.avg (fun x : SmallQuery q r =>
              if sampledCrossFoldedRawTable (G := G) (r := r) ℓ (leftVertex e) x =
                  sampledCrossFoldedRawTable (G := G) (r := r) ℓ (rightVertex e)
                    (x + e.noise)
                then (1 : ℝ) else 0)
        unfold Probability.avg
        rw [div_eq_mul_inv, ← Finset.mul_sum]
        ring
    _ =
        ∑ e : AffineProjectionIncidenceCompressedEdge G r,
          (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
            incidenceRawFoldedFixedNoiseAcceptance (q := q) (r := r) ιA e.noise
              (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ (leftVertex e))
              (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ (rightVertex e)) := by
        apply Finset.sum_congr rfl
        intro e _he
        rw [incidenceRawFoldedFixedNoiseAcceptance_eq_avg_smallQuery]
        rfl

/-- Sampled-cross UG value equals the existing kernel-weighted raw-folded cross compressed value. -/
theorem sampledCrossUG_value_eq_rawFoldedCompressedValue
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (Dcross :
      UsefulLocalCrossPairDecoder q R (SmallLabelSpace q r) ιA ρ)
    (ℓ :
      SampledCrossVertex G r →
        LongCodeValue q) :
    (affineProjectionIncidenceSampledCrossUG (G := G) (r := r) ιA ⟨hρ0, hρ1⟩).val ℓ =
      (incidenceRawFoldedCrossPairListDecoder
          (G := G) (r := r) ιA hρ0 hρ1 Dcross).compressedValue
        (incidenceNoiseWeight (G := G) (r := r) ιA ⟨hρ0, hρ1⟩)
        leftVertex
        rightVertex
        (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ) := by
  rw [sampledCrossUG_value_eq_fixedNoiseAverage
    (G := G) (r := r) ιA ⟨hρ0, hρ1⟩ ℓ]
  exact incidenceNoiseWeight_fixedNoiseAcceptance_eq_rawFoldedCompressedValue
    (G := G) (r := r) ιA hρ0 hρ1 Dcross
    (sampledCrossFoldedRawLabel (G := G) (r := r) ιA ℓ)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
