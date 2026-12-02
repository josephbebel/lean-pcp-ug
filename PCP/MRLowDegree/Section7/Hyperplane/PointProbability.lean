import PCP.LDT.IncidenceSampler
import PCP.MRLowDegree.Section7.Hyperplane.DirectionProbability
import Probability.Events.ProductConditioning

/-!
# Point probabilities for represented hyperplanes

This file proves the point-incidence counts for the represented hyperplanes of §7–8 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.

For a fixed ordered represented direction frame, the bases whose affine hyperplane
contains a fixed ambient point form a translate of the frame's direction carrier, hence
there are `|F|^k` of them (`card_basesThroughPoint`). With the frame/base decomposition of
represented hyperplane indices this gives the number of indices through a fixed point
(`card_plowDimRepresentedHyperplaneIndex_carrier_contains_point`), and a uniformly random
represented hyperplane contains a fixed point with probability `1 / |F|`.

The second half of the file defines the hyperplane/point incidence sampler
(`PlowDimRepresentedHyperplanePointIncidence`, `relation`), computes its fiber sizes
(`viewFiber_card`, `pointFiber_card`), and shows that both its point and its hyperplane
marginals are uniform.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k : ℕ}

namespace PlowDimRepresentedHyperplaneFrame

omit [Fintype K] [Fintype F] in
/-- The based flat attached to a frame has carrier exactly its direction carrier. -/
theorem toSubfieldAffineFlat_carrier_eq_directionCarrier
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    (frame.toSubfieldAffineFlat (K := K) (F := F)).carrier =
      frame.directionCarrier (K := K) (F := F) := by
  ext x
  simp [toSubfieldAffineFlat, SubfieldAffineFlat.carrier, SubfieldAffineFlat.point,
    SubfieldAffineFlat.directionVector, directionCarrier]

instance instFintypeDirectionCarrier
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Fintype {x : ManifoldAmbient F (k + 1) //
      x ∈ frame.directionCarrier (K := K) (F := F)} := by
  classical
  infer_instance

omit [Fintype K] in
/-- The direction carrier of an ordered represented hyperplane frame has `|F|^k` points. -/
theorem card_directionCarrier
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Fintype.card {x : ManifoldAmbient F (k + 1) //
      x ∈ frame.directionCarrier (K := K) (F := F)} =
        Fintype.card F ^ k := by
  classical
  let s := frame.toSubfieldAffineFlat (K := K) (F := F)
  let e :
      {x : ManifoldAmbient F (k + 1) //
        x ∈ frame.directionCarrier (K := K) (F := F)} ≃
        {x : ManifoldAmbient F (k + 1) // x ∈ s.carrier} := {
    toFun x :=
      ⟨x.1, by
        change x.1 ∈ (frame.toSubfieldAffineFlat (K := K) (F := F)).carrier
        rw [frame.toSubfieldAffineFlat_carrier_eq_directionCarrier (K := K) (F := F)]
        exact x.2⟩
    invFun x :=
      ⟨x.1, by
        rw [← frame.toSubfieldAffineFlat_carrier_eq_directionCarrier (K := K) (F := F)]
        exact x.2⟩
    left_inv x := by
      rfl
    right_inv x := by
      rfl
  }
  calc
    Fintype.card {x : ManifoldAmbient F (k + 1) //
      x ∈ frame.directionCarrier (K := K) (F := F)}
        =
          Fintype.card {x : ManifoldAmbient F (k + 1) // x ∈ s.carrier} :=
            Fintype.card_congr e
    _ = Fintype.card F ^ k := by
          exact s.card_carrier

omit [Fintype K] [Fintype F] in
/--
For a fixed frame and ambient point, bases whose translate contains the point
are in bijection with the frame direction carrier.
-/
def basesThroughPointEquivDirectionCarrier
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (x : ManifoldAmbient F (k + 1)) :
    {base : ManifoldAmbient F (k + 1) //
      x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier} ≃
      {v : ManifoldAmbient F (k + 1) //
        v ∈ frame.directionCarrier (K := K) (F := F)} where
  toFun base :=
    ⟨x - base.1, by
      have hmem :
          x - base.1 ∈
            (frame.toRepresentedHyperplane (K := K) (F := F) base.1).directionCarrier :=
        (SubfieldAffineFlat.mem_carrier_iff_sub_base_mem_directionCarrier
          (frame.toRepresentedHyperplane (K := K) (F := F) base.1) x).1 base.2
      simpa [directionCarrier_toRepresentedHyperplane] using hmem⟩
  invFun v :=
    ⟨x - v.1, by
      have hmem :
          x - (x - v.1) ∈
            (frame.toRepresentedHyperplane (K := K) (F := F) (x - v.1)).directionCarrier := by
        simp [directionCarrier_toRepresentedHyperplane, sub_eq_add_neg]
      exact
        (SubfieldAffineFlat.mem_carrier_iff_sub_base_mem_directionCarrier
          (frame.toRepresentedHyperplane (K := K) (F := F) (x - v.1)) x).2 hmem⟩
  left_inv base := by
    apply Subtype.ext
    ext q
    simp [sub_eq_add_neg, add_comm]
  right_inv v := by
    apply Subtype.ext
    ext q
    simp [sub_eq_add_neg, add_comm]

instance instFintypeBasesThroughPoint
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (x : ManifoldAmbient F (k + 1)) :
    Fintype {base : ManifoldAmbient F (k + 1) //
      x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier} := by
  classical
  infer_instance

omit [Fintype K] in
/-- Exact count of bases whose affine hyperplane with fixed frame contains a fixed point. -/
theorem card_basesThroughPoint
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (x : ManifoldAmbient F (k + 1)) :
    Fintype.card {base : ManifoldAmbient F (k + 1) //
      x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier} =
        Fintype.card F ^ k := by
  classical
  calc
    Fintype.card {base : ManifoldAmbient F (k + 1) //
      x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier}
        =
          Fintype.card {v : ManifoldAmbient F (k + 1) //
            v ∈ frame.directionCarrier (K := K) (F := F)} :=
            Fintype.card_congr
              (frame.basesThroughPointEquivDirectionCarrier (K := K) (F := F) x)
    _ = Fintype.card F ^ k :=
          frame.card_directionCarrier (K := K) (F := F)

end PlowDimRepresentedHyperplaneFrame

instance instFintypeRepresentedHyperplaneIndexCarrierContainsPoint
    (x : ManifoldAmbient F (k + 1)) :
    Fintype {h : PlowDimRepresentedHyperplaneIndex K F k //
      x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier} := by
  classical
  infer_instance

/-- Cardinality of represented hyperplane indices after decomposing into frame and base. -/
theorem card_plowDimRepresentedHyperplaneIndex_eq_frame_mul_base :
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) =
      Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) *
        Fintype.card F ^ (k + 1) := by
  classical
  calc
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F k)
        =
          Fintype.card
            (PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1)) :=
            Fintype.card_congr
              (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k))
    _ =
          Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) *
            Fintype.card F ^ (k + 1) := by
            simp [ManifoldAmbient, Fintype.card_prod, Fintype.card_fin]

namespace PlowDimRepresentedHyperplaneIndex

/--
There is at least one represented hyperplane index: a represented direction frame with
the zero base point.
-/
theorem nonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) := by
  classical
  rcases (inferInstance : Nonempty (PlowDimRepresentedHyperplaneFrame K F k)) with ⟨frame⟩
  exact
    ⟨(plowDimRepresentedHyperplaneIndexEquivFrameBase
      (K := K) (F := F) (k := k)).symm (frame, 0)⟩

end PlowDimRepresentedHyperplaneIndex

/--
For a fixed represented affine hyperplane of dimension `k` in `F^(k+1)`, a
uniform ambient point lies in its carrier with probability exactly `1 / |F|`.
-/
theorem eventProb_randomPoint_mem_plowDimRepresentedHyperplaneOfIndex_eq_inv_card
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    eventProb (fun x : ManifoldAmbient F (k + 1) =>
      x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier) =
        1 / (Fintype.card F : ℝ) := by
  classical
  let H := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h
  have hprob :
      eventProb (fun x : ManifoldAmbient F (k + 1) => x ∈ H.carrier) =
        (Fintype.card {x : ManifoldAmbient F (k + 1) // x ∈ H.carrier} : ℝ) /
          (Fintype.card (ManifoldAmbient F (k + 1)) : ℝ) := by
    simpa using
      (eventProb_eq_card_subtype_div
        (Ω := ManifoldAmbient F (k + 1))
        (E := fun x : ManifoldAmbient F (k + 1) => x ∈ H.carrier))
  have hambient :
      Fintype.card (ManifoldAmbient F (k + 1)) = Fintype.card F ^ (k + 1) := by
    simp [ManifoldAmbient, Fintype.card_fin]
  rw [show
      eventProb (fun x : ManifoldAmbient F (k + 1) =>
        x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier) =
        eventProb (fun x : ManifoldAmbient F (k + 1) => x ∈ H.carrier) by rfl]
  rw [hprob]
  rw [H.card_carrier, hambient]
  have hF_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos hF_pos k
  field_simp [hF_pos.ne', hpow_pos.ne']
  rw [Nat.cast_pow, Nat.cast_pow, pow_succ]

/--
Exact fixed-point incidence count for represented hyperplane indices: a fixed
ambient point is contained in `#frames * |F|^k` represented hyperplane indices.
-/
theorem card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
    (x : ManifoldAmbient F (k + 1)) :
    Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
      x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier} =
        Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k := by
  classical
  let e := plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k)
  let throughFrameBase :
      {h : PlowDimRepresentedHyperplaneIndex K F k //
        x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier} ≃
        {data : PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) //
          x ∈ (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).carrier} := {
    toFun h :=
      ⟨e h.1, by
        exact h.2⟩
    invFun data :=
      ⟨e.symm data.1, by
        simpa [e, plowDimRepresentedHyperplaneOfIndex_eq_toRepresentedHyperplane] using data.2⟩
    left_inv h := by
      apply Subtype.ext
      simp [e]
    right_inv data := by
      apply Subtype.ext
      simp [e]
  }
  let splitByFrame :
      {data : PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) //
        x ∈ (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).carrier} ≃
        Sigma (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          {base : ManifoldAmbient F (k + 1) //
            x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier}) := {
    toFun data := ⟨data.1.1, ⟨data.1.2, data.2⟩⟩
    invFun data := ⟨(data.1, data.2.1), data.2.2⟩
    left_inv data := by
      rfl
    right_inv data := by
      rfl
  }
  calc
    Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
      x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier}
        =
          Fintype.card
            {data : PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) //
              x ∈ (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).carrier} :=
            Fintype.card_congr throughFrameBase
    _ =
          Fintype.card
            (Sigma (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
              {base : ManifoldAmbient F (k + 1) //
                x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier})) :=
            Fintype.card_congr splitByFrame
    _ =
          ∑ frame : PlowDimRepresentedHyperplaneFrame K F k,
            Fintype.card {base : ManifoldAmbient F (k + 1) //
              x ∈ (frame.toRepresentedHyperplane (K := K) (F := F) base).carrier} := by
            rw [Fintype.card_sigma]
    _ =
          ∑ _frame : PlowDimRepresentedHyperplaneFrame K F k, Fintype.card F ^ k := by
            apply Finset.sum_congr rfl
            intro frame _hframe
            exact frame.card_basesThroughPoint (K := K) (F := F) x
    _ =
          Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k := by
            simp [Finset.sum_const, Nat.mul_comm]

/--
A uniformly sampled represented affine hyperplane of dimension `k` in `F^(k+1)` contains
a fixed ambient point with probability exactly `1 / |F|` (the probability form of
`card_plowDimRepresentedHyperplaneIndex_carrier_contains_point`).
-/
theorem eventProb_plowDimRepresentedHyperplaneIndex_carrier_contains_point_eq_inv_card
    (x : ManifoldAmbient F (k + 1)) :
    eventProb (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
      x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier) =
        1 / (Fintype.card F : ℝ) := by
  classical
  have hprob :
      eventProb (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
        x ∈ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).carrier) =
          (Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
            x ∈ (plowDimRepresentedHyperplaneOfIndex
              (K := K) (F := F) (k := k) h).carrier} : ℝ) /
            (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
    rw [eventProb_eq_card_subtype_div]
  rw [hprob]
  rw [card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
    (K := K) (F := F) (k := k) x]
  rw [card_plowDimRepresentedHyperplaneIndex_eq_frame_mul_base
    (K := K) (F := F) (k := k)]
  have hframe_pos :
      (0 : ℝ) < Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) := by
    exact_mod_cast
      (Fintype.card_pos :
        0 < Fintype.card (PlowDimRepresentedHyperplaneFrame K F k))
  have hF_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos hF_pos k
  field_simp [hframe_pos.ne', hF_pos.ne', hpow_pos.ne']
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [pow_succ]
  ring

/-- Incidence samples between represented hyperplanes and their carrier points. -/
abbrev PlowDimRepresentedHyperplanePointIncidence :=
  {sample : PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F (k + 1) //
    sample.2 ∈
      (plowDimRepresentedHyperplaneOfIndex
        (K := K) (F := F) (k := k) sample.1).carrier}

namespace PlowDimRepresentedHyperplanePointIncidence

/--
The incidence relation between represented hyperplanes and the points of their carriers,
as a `PCP.IncidenceSampler.Incidence`. Its fiber sizes are `viewFiber_card` and
`pointFiber_card`.
-/
def relation :
    PCP.IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k + 1)) where
  contains h x :=
    x ∈ (plowDimRepresentedHyperplaneOfIndex
      (K := K) (F := F) (k := k) h).carrier

/--
The view-first sample type of `relation` is equivalent to the subtype
`PlowDimRepresentedHyperplanePointIncidence` of incident pairs.
-/
def viewSampleEquiv :
    (relation (K := K) (F := F) (k := k)).ViewSample ≃
      PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) where
  toFun sample := ⟨(sample.1, sample.2.1), sample.2.2⟩
  invFun sample := ⟨sample.1.1, ⟨sample.1.2, sample.2⟩⟩
  left_inv sample := by
    cases sample with
    | mk h point =>
      cases point
      rfl
  right_inv sample := by
    cases sample with
    | mk pair hmem =>
      cases pair
      rfl

/--
Each represented hyperplane has exactly `|F|^k` incident points (the view-fiber size of
`relation`).
-/
theorem viewFiber_card
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    Fintype.card
      ((relation (K := K) (F := F) (k := k)).ViewFiber h) =
        Fintype.card F ^ k := by
  classical
  let flat := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h
  let e :
      ((relation (K := K) (F := F) (k := k)).ViewFiber h) ≃
        {x // x ∈ flat.carrier} := {
    toFun x := ⟨x.1, x.2⟩
    invFun x := ⟨x.1, x.2⟩
    left_inv x := rfl
    right_inv x := rfl }
  calc
    Fintype.card ((relation (K := K) (F := F) (k := k)).ViewFiber h) =
        Fintype.card {x // x ∈ flat.carrier} := Fintype.card_congr e
    _ = Fintype.card F ^ k := flat.card_carrier

/--
Every ambient point lies on exactly `#frames * |F|^k` represented hyperplanes (the
point-fiber size of `relation`).
-/
theorem pointFiber_card
    (x : ManifoldAmbient F (k + 1)) :
    Fintype.card
      ((relation (K := K) (F := F) (k := k)).PointFiber x) =
        Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k := by
  classical
  let e :
      ((relation (K := K) (F := F) (k := k)).PointFiber x) ≃
        {h : PlowDimRepresentedHyperplaneIndex K F k //
          x ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h).carrier} := {
    toFun h := ⟨h.1, h.2⟩
    invFun h := ⟨h.1, h.2⟩
    left_inv h := rfl
    right_inv h := rfl }
  calc
    Fintype.card ((relation (K := K) (F := F) (k := k)).PointFiber x) =
        Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
          x ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h).carrier} := Fintype.card_congr e
    _ = Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k :=
      card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
        (K := K) (F := F) (k := k) x

/-- View fibers of the represented-hyperplane incidence sampler are nonempty. -/
theorem viewFiber_nonempty
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    Nonempty ((relation (K := K) (F := F) (k := k)).ViewFiber h) := by
  classical
  apply Fintype.card_pos_iff.mp
  rw [viewFiber_card (K := K) (F := F) (k := k) h]
  exact pow_pos Fintype.card_pos k

/-- Point fibers of the represented-hyperplane incidence sampler are nonempty. -/
theorem pointFiber_nonempty
    (x : ManifoldAmbient F (k + 1)) :
    Nonempty ((relation (K := K) (F := F) (k := k)).PointFiber x) := by
  classical
  apply Fintype.card_pos_iff.mp
  rw [pointFiber_card (K := K) (F := F) (k := k) x]
  exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos k)

/--
The hyperplane component of the view-first sampler of `relation` is uniform, since every
view fiber has the same size (`viewFiber_card`).
-/
theorem viewSample_hyperplaneMarginal_eq
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) :
    eventProb (fun sample : (relation (K := K) (F := F) (k := k)).ViewSample =>
      E sample.1) =
        eventProb E := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    PlowDimRepresentedHyperplaneIndex.nonempty (K := K) (F := F) (k := k)
  exact
    PCP.IncidenceSampler.Incidence.viewSample_viewMarginalUniform
      (relation (K := K) (F := F) (k := k))
      (viewFiber_nonempty (K := K) (F := F) (k := k))
      (viewFiberCard := Fintype.card F ^ k)
      (viewFiber_card (K := K) (F := F) (k := k))
      E

/--
The point component of the view-first sampler of `relation` is uniform on the ambient
space; this follows from the fixed-point count `pointFiber_card`.
-/
theorem viewSample_pointMarginal_eq
    (E : ManifoldAmbient F (k + 1) → Prop) :
    eventProb (fun sample : (relation (K := K) (F := F) (k := k)).ViewSample =>
      E ((relation (K := K) (F := F) (k := k)).viewSamplePoint sample)) =
        eventProb E := by
  classical
  have : Nonempty (ManifoldAmbient F (k + 1)) := ⟨0⟩
  exact
    (relation (K := K) (F := F) (k := k)).viewSamplePoint_marginalUniform
      (pointFiber_nonempty (K := K) (F := F) (k := k))
      (pointFiberCard :=
        Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k)
      (pointFiber_card (K := K) (F := F) (k := k))
      E

/--
The point component of the generic point-first sampler is uniform on the
ambient space.
-/
theorem pointSample_pointMarginal_eq
    (E : ManifoldAmbient F (k + 1) → Prop) :
    eventProb (fun sample : (relation (K := K) (F := F) (k := k)).PointSample =>
      E sample.1) =
        eventProb E := by
  classical
  have : Nonempty (ManifoldAmbient F (k + 1)) := ⟨0⟩
  exact
    (relation (K := K) (F := F) (k := k)).pointSample_pointMarginalUniform
      (pointFiber_nonempty (K := K) (F := F) (k := k))
      (pointFiberCard :=
        Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k)
      (pointFiber_card (K := K) (F := F) (k := k))
      E

/--
The hyperplane component of the generic point-first sampler is uniform on
represented hyperplanes.
-/
theorem pointSample_hyperplaneMarginal_eq
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) :
    eventProb (fun sample : (relation (K := K) (F := F) (k := k)).PointSample =>
      E ((relation (K := K) (F := F) (k := k)).pointSampleView sample)) =
        eventProb E := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    PlowDimRepresentedHyperplaneIndex.nonempty (K := K) (F := F) (k := k)
  exact
    (relation (K := K) (F := F) (k := k)).pointSample_viewMarginalUniform
      (viewFiber_nonempty (K := K) (F := F) (k := k))
      (viewFiberCard := Fintype.card F ^ k)
      (viewFiber_card (K := K) (F := F) (k := k))
      E

/--
For any event `A` on view-first samples, the probability of `A` together with `E` at the
sample's point is at most the uniform probability of `E`.
-/
theorem viewSample_pointMarginalDomination
    (A : (relation (K := K) (F := F) (k := k)).ViewSample → Prop)
    (E : ManifoldAmbient F (k + 1) → Prop) :
    eventProb (fun sample : (relation (K := K) (F := F) (k := k)).ViewSample =>
      A sample ∧
        E ((relation (K := K) (F := F) (k := k)).viewSamplePoint sample)) ≤
        eventProb E := by
  classical
  have :
      ∀ x : ManifoldAmbient F (k + 1),
        Nonempty ((relation (K := K) (F := F) (k := k)).PointFiber x) :=
    pointFiber_nonempty (K := K) (F := F) (k := k)
  exact
    (relation (K := K) (F := F) (k := k)).viewSample_pointMarginalDomination
      (pointFiberCard :=
        Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k)
      (pointFiber_card (K := K) (F := F) (k := k))
      A E

end PlowDimRepresentedHyperplanePointIncidence

instance instFintypePlowDimRepresentedHyperplanePointIncidence :
    Fintype (PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k)) := by
  classical
  infer_instance

/-- The point component of a represented-hyperplane incidence sample. -/
def plowDimRepresentedHyperplanePointIncidencePoint
    (sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k)) :
    ManifoldAmbient F (k + 1) :=
  sample.1.2

/-- The represented-hyperplane component of an incidence sample. -/
def plowDimRepresentedHyperplanePointIncidenceHyperplane
    (sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k)) :
    PlowDimRepresentedHyperplaneIndex K F k :=
  sample.1.1

/--
Hyperplane-first decomposition of represented-hyperplane incidence samples.

For each represented hyperplane, the fiber is exactly its carrier.
-/
def plowDimRepresentedHyperplanePointIncidenceEquivSigmaHyperplane :
    PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) ≃
      Sigma (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
        {x : ManifoldAmbient F (k + 1) //
          x ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h).carrier}) where
  toFun sample := ⟨sample.1.1, ⟨sample.1.2, sample.2⟩⟩
  invFun hx := ⟨(hx.1, hx.2.1), hx.2.2⟩
  left_inv sample := by
    rfl
  right_inv hx := by
    rfl

/--
The incidence samples whose hyperplane satisfies `E` are equivalent to pairs of a
hyperplane satisfying `E` and a point of its carrier.
-/
def plowDimRepresentedHyperplanePointIncidenceEventEquivSigmaHyperplane
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) :
    {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
      E (plowDimRepresentedHyperplanePointIncidenceHyperplane
        (K := K) (F := F) (k := k) sample)} ≃
      Sigma (fun h : {h : PlowDimRepresentedHyperplaneIndex K F k // E h} =>
        {x : ManifoldAmbient F (k + 1) //
          x ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h.1).carrier}) where
  toFun sample := ⟨⟨sample.1.1.1, sample.2⟩, ⟨sample.1.1.2, sample.1.2⟩⟩
  invFun hx := ⟨⟨(hx.1.1, hx.2.1), hx.2.2⟩, hx.1.2⟩
  left_inv sample := by
    rfl
  right_inv hx := by
    rfl

/--
Point-first decomposition of represented-hyperplane incidence samples.

For each ambient point, the fiber is exactly the represented hyperplanes whose
carrier contains that point.
-/
def plowDimRepresentedHyperplanePointIncidenceEquivSigmaPoint :
    PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) ≃
      Sigma (fun x : ManifoldAmbient F (k + 1) =>
        {h : PlowDimRepresentedHyperplaneIndex K F k //
          x ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h).carrier}) where
  toFun sample := ⟨sample.1.2, ⟨sample.1.1, sample.2⟩⟩
  invFun xh := ⟨(xh.2.1, xh.1), xh.2.2⟩
  left_inv sample := by
    rfl
  right_inv xh := by
    rfl

/--
The incidence samples whose point satisfies `E` are equivalent to pairs of a point
satisfying `E` and a represented hyperplane through it. With the fixed-point count this
gives the uniformity of the point marginal.
-/
def plowDimRepresentedHyperplanePointIncidenceEventEquivSigmaPoint
    (E : ManifoldAmbient F (k + 1) → Prop) :
    {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
      E (plowDimRepresentedHyperplanePointIncidencePoint
        (K := K) (F := F) (k := k) sample)} ≃
      Sigma (fun x : {x : ManifoldAmbient F (k + 1) // E x} =>
        {h : PlowDimRepresentedHyperplaneIndex K F k //
          x.1 ∈ (plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) h).carrier}) where
  toFun sample := ⟨⟨sample.1.1.2, sample.2⟩, ⟨sample.1.1.1, sample.1.2⟩⟩
  invFun xh := ⟨⟨(xh.2.1, xh.1.1), xh.2.2⟩, xh.1.2⟩
  left_inv sample := by
    rfl
  right_inv xh := by
    rfl

/--
The number of incident (hyperplane, point) pairs is `|F|^(k+1) * (#frames * |F|^k)`,
since every ambient point has the same number of represented hyperplanes through it.
-/
theorem card_plowDimRepresentedHyperplanePointIncidence :
    Fintype.card (PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k)) =
      Fintype.card (ManifoldAmbient F (k + 1)) *
        (Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k) := by
  classical
  calc
    Fintype.card (PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k))
        =
          Fintype.card
            (Sigma (fun x : ManifoldAmbient F (k + 1) =>
              {h : PlowDimRepresentedHyperplaneIndex K F k //
                x ∈ (plowDimRepresentedHyperplaneOfIndex
                  (K := K) (F := F) (k := k) h).carrier})) :=
            Fintype.card_congr
              (plowDimRepresentedHyperplanePointIncidenceEquivSigmaPoint
                (K := K) (F := F) (k := k))
    _ =
          ∑ x : ManifoldAmbient F (k + 1),
            Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
              x ∈ (plowDimRepresentedHyperplaneOfIndex
                (K := K) (F := F) (k := k) h).carrier} := by
            rw [Fintype.card_sigma]
    _ =
          ∑ _x : ManifoldAmbient F (k + 1),
            Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k := by
            apply Finset.sum_congr rfl
            intro x _hx
            exact card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
              (K := K) (F := F) (k := k) x
    _ =
          Fintype.card (ManifoldAmbient F (k + 1)) *
            (Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k) := by
            simp [Finset.sum_const, Nat.mul_comm]

/--
The same incidence cardinality, decomposed hyperplane-first.
-/
theorem card_plowDimRepresentedHyperplanePointIncidence_eq_index_mul_carrier :
    Fintype.card (PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k)) =
      Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) * Fintype.card F ^ k := by
  classical
  calc
    Fintype.card (PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k))
        =
          Fintype.card
            (Sigma (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
              {x : ManifoldAmbient F (k + 1) //
                x ∈ (plowDimRepresentedHyperplaneOfIndex
                  (K := K) (F := F) (k := k) h).carrier})) :=
            Fintype.card_congr
              (plowDimRepresentedHyperplanePointIncidenceEquivSigmaHyperplane
                (K := K) (F := F) (k := k))
    _ =
          ∑ h : PlowDimRepresentedHyperplaneIndex K F k,
            Fintype.card {x : ManifoldAmbient F (k + 1) //
              x ∈ (plowDimRepresentedHyperplaneOfIndex
                (K := K) (F := F) (k := k) h).carrier} := by
            rw [Fintype.card_sigma]
    _ =
          ∑ _h : PlowDimRepresentedHyperplaneIndex K F k, Fintype.card F ^ k := by
            apply Finset.sum_congr rfl
            intro h _hh
            exact (plowDimRepresentedHyperplaneOfIndex
              (K := K) (F := F) (k := k) h).card_carrier
    _ =
          Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) * Fintype.card F ^ k := by
            simp [Finset.sum_const, Nat.mul_comm]

/--
The number of incident pairs whose hyperplane satisfies `E` is
`#{h | E h} * |F|^k`.
-/
theorem card_plowDimRepresentedHyperplanePointIncidence_hyperplaneEvent
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) [DecidablePred E] :
    Fintype.card
      {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
        E (plowDimRepresentedHyperplanePointIncidenceHyperplane
          (K := K) (F := F) (k := k) sample)} =
      Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k // E h} *
        Fintype.card F ^ k := by
  classical
  calc
    Fintype.card
      {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
        E (plowDimRepresentedHyperplanePointIncidenceHyperplane
          (K := K) (F := F) (k := k) sample)}
        =
          Fintype.card
            (Sigma (fun h : {h : PlowDimRepresentedHyperplaneIndex K F k // E h} =>
              {x : ManifoldAmbient F (k + 1) //
                x ∈ (plowDimRepresentedHyperplaneOfIndex
                  (K := K) (F := F) (k := k) h.1).carrier})) :=
            Fintype.card_congr
              (plowDimRepresentedHyperplanePointIncidenceEventEquivSigmaHyperplane
                (K := K) (F := F) (k := k) E)
    _ =
          ∑ h : {h : PlowDimRepresentedHyperplaneIndex K F k // E h},
            Fintype.card {x : ManifoldAmbient F (k + 1) //
              x ∈ (plowDimRepresentedHyperplaneOfIndex
                (K := K) (F := F) (k := k) h.1).carrier} := by
            rw [Fintype.card_sigma]
    _ =
          ∑ _h : {h : PlowDimRepresentedHyperplaneIndex K F k // E h},
            Fintype.card F ^ k := by
            apply Finset.sum_congr rfl
            intro h _hh
            exact (plowDimRepresentedHyperplaneOfIndex
              (K := K) (F := F) (k := k) h.1).card_carrier
    _ =
          Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k // E h} *
            Fintype.card F ^ k := by
            simp [Finset.sum_const, Nat.mul_comm]

/--
The number of incident pairs whose point satisfies `E` is
`#{x | E x} * (#frames * |F|^k)`.
-/
theorem card_plowDimRepresentedHyperplanePointIncidence_event
    (E : ManifoldAmbient F (k + 1) → Prop) [DecidablePred E] :
    Fintype.card
      {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
        E (plowDimRepresentedHyperplanePointIncidencePoint
          (K := K) (F := F) (k := k) sample)} =
      Fintype.card {x : ManifoldAmbient F (k + 1) // E x} *
        (Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k) := by
  classical
  calc
    Fintype.card
      {sample : PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) //
        E (plowDimRepresentedHyperplanePointIncidencePoint
          (K := K) (F := F) (k := k) sample)}
        =
          Fintype.card
            (Sigma (fun x : {x : ManifoldAmbient F (k + 1) // E x} =>
              {h : PlowDimRepresentedHyperplaneIndex K F k //
                x.1 ∈ (plowDimRepresentedHyperplaneOfIndex
                  (K := K) (F := F) (k := k) h).carrier})) :=
            Fintype.card_congr
              (plowDimRepresentedHyperplanePointIncidenceEventEquivSigmaPoint
                (K := K) (F := F) (k := k) E)
    _ =
          ∑ x : {x : ManifoldAmbient F (k + 1) // E x},
            Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k //
              x.1 ∈ (plowDimRepresentedHyperplaneOfIndex
                (K := K) (F := F) (k := k) h).carrier} := by
            rw [Fintype.card_sigma]
    _ =
          ∑ _x : {x : ManifoldAmbient F (k + 1) // E x},
            Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k := by
            apply Finset.sum_congr rfl
            intro x _hx
            exact card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
              (K := K) (F := F) (k := k) x.1
    _ =
          Fintype.card {x : ManifoldAmbient F (k + 1) // E x} *
            (Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k) := by
            simp [Finset.sum_const, Nat.mul_comm]

/--
The point marginal of a uniform incident (hyperplane, point) pair is uniform on the
ambient space: for every event `E`, its probability at the sample's point equals
`eventProb E`.
-/
theorem eventProb_plowDimRepresentedHyperplanePointIncidence_point_eq
    (E : ManifoldAmbient F (k + 1) → Prop) [DecidablePred E] :
    eventProb (fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      E (plowDimRepresentedHyperplanePointIncidencePoint
        (K := K) (F := F) (k := k) sample)) =
      eventProb E := by
  classical
  let M : ℕ :=
    Fintype.card (PlowDimRepresentedHyperplaneFrame K F k) * Fintype.card F ^ k
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos k)
  have hPoint_pos : 0 < Fintype.card (ManifoldAmbient F (k + 1)) := Fintype.card_pos
  have hM_real_pos : (0 : ℝ) < M := by
    exact_mod_cast hM_pos
  have hPoint_real_pos : (0 : ℝ) < Fintype.card (ManifoldAmbient F (k + 1)) := by
    exact_mod_cast hPoint_pos
  rw [eventProb_eq_card_subtype_div
    (E := fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      E (plowDimRepresentedHyperplanePointIncidencePoint
        (K := K) (F := F) (k := k) sample))]
  rw [eventProb_eq_card_subtype_div E]
  rw [card_plowDimRepresentedHyperplanePointIncidence_event
    (K := K) (F := F) (k := k) E]
  rw [card_plowDimRepresentedHyperplanePointIncidence
    (K := K) (F := F) (k := k)]
  change
      ((Fintype.card {x : ManifoldAmbient F (k + 1) // E x} * M : ℕ) : ℝ) /
          ((Fintype.card (ManifoldAmbient F (k + 1)) * M : ℕ) : ℝ) =
        (Fintype.card {x : ManifoldAmbient F (k + 1) // E x} : ℝ) /
          (Fintype.card (ManifoldAmbient F (k + 1)) : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp [hM_real_pos.ne', hPoint_real_pos.ne']
  dsimp [M]
  simp only [Nat.cast_mul, Nat.cast_pow]
  ring

/--
The point of a uniform incident pair equals a fixed `x` with probability `1 / |F^(k+1)|`.
-/
theorem eventProb_plowDimRepresentedHyperplanePointIncidence_point_eq_singleton
    (x : ManifoldAmbient F (k + 1)) :
    eventProb (fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      plowDimRepresentedHyperplanePointIncidencePoint
        (K := K) (F := F) (k := k) sample = x) =
      1 / (Fintype.card (ManifoldAmbient F (k + 1)) : ℝ) := by
  classical
  rw [eventProb_plowDimRepresentedHyperplanePointIncidence_point_eq
    (K := K) (F := F) (k := k) (E := fun y : ManifoldAmbient F (k + 1) => y = x)]
  exact Probability.eventProb_singleton_eq_inv_card x

/--
The hyperplane marginal of a uniform incident (hyperplane, point) pair is uniform on
represented hyperplanes, because every represented hyperplane has exactly `|F|^k` carrier
points (the hyperplane counterpart of
`eventProb_plowDimRepresentedHyperplanePointIncidence_point_eq`).
-/
theorem eventProb_plowDimRepresentedHyperplanePointIncidence_hyperplane_eq
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) [DecidablePred E] :
    eventProb (fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      E (plowDimRepresentedHyperplanePointIncidenceHyperplane
        (K := K) (F := F) (k := k) sample)) =
      eventProb E := by
  classical
  let C : ℕ := Fintype.card F ^ k
  have hC_pos : 0 < C := by
    dsimp [C]
    exact pow_pos Fintype.card_pos k
  have hIndex_pos : 0 < Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) := by
    rw [card_plowDimRepresentedHyperplaneIndex_eq_frame_mul_base
      (K := K) (F := F) (k := k)]
    exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos (k + 1))
  have hC_real_pos : (0 : ℝ) < C := by
    exact_mod_cast hC_pos
  have hIndex_real_pos :
      (0 : ℝ) < Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) := by
    exact_mod_cast hIndex_pos
  rw [eventProb_eq_card_subtype_div
    (E := fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      E (plowDimRepresentedHyperplanePointIncidenceHyperplane
        (K := K) (F := F) (k := k) sample))]
  rw [eventProb_eq_card_subtype_div E]
  rw [card_plowDimRepresentedHyperplanePointIncidence_hyperplaneEvent
    (K := K) (F := F) (k := k) E]
  rw [card_plowDimRepresentedHyperplanePointIncidence_eq_index_mul_carrier
    (K := K) (F := F) (k := k)]
  change
      ((Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k // E h} * C : ℕ) : ℝ) /
          ((Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) * C : ℕ) : ℝ) =
        (Fintype.card {h : PlowDimRepresentedHyperplaneIndex K F k // E h} : ℝ) /
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp [hC_real_pos.ne', hIndex_real_pos.ne']

/--
The hyperplane of a uniform incident pair equals a fixed index `h` with probability
`1 / #indices`.
-/
theorem eventProb_plowDimRepresentedHyperplanePointIncidence_hyperplane_eq_singleton
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    eventProb (fun sample :
        PlowDimRepresentedHyperplanePointIncidence (K := K) (F := F) (k := k) =>
      plowDimRepresentedHyperplanePointIncidenceHyperplane
        (K := K) (F := F) (k := k) sample = h) =
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
  classical
  rw [eventProb_plowDimRepresentedHyperplanePointIncidence_hyperplane_eq
    (K := K) (F := F) (k := k)
    (E := fun h' : PlowDimRepresentedHyperplaneIndex K F k => h' = h)]
  exact Probability.eventProb_singleton_eq_inv_card h

end

end
end PCP.MRLowDegree
