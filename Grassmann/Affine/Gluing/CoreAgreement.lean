import Grassmann.Affine.Plurality.AffineDecoder
import Grassmann.Affine.Sampler.CarrierCorePair

/-!
# Core agreement implies sampled point agreement

The core-pair sampler on affine flats (`CarrierAffFlat.corePairGeometry`) draws a `t`-flat
(the *core*), two `h`-flats containing it and a point of the core. Given an affine function on
each `h`-flat (a *local affine view*), if the two sampled views agree on the whole core then they
agree at the sampled point, so the point-disagreement probability is at most the
core-disagreement probability (`pairSample_pointDisagreement_le_coreDisagreement`).

The file also compares this sampler with the independent point-pair sampler (a point and two
`h`-flats through it, `PointFiberPairSample`), shows that restrictions of one ambient affine
function never disagree on a core, and combines these with the plurality-decoding bound of
`local_bad_eventProb_le_of_pair_disagreement_and_global_affine_error` in
`local_bad_eventProb_le_of_coreDisagreement_and_global_affine_error`.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {t h : ℕ}

namespace AffineFunctional

/-- The event that the two `h`-flats of a core-pair sample assign different values to the sampled
point. -/
def pairSamplePointDisagreement
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) : Prop :=
  (P R.left).evalAt R.point (R.left_mem R.point_mem) ≠
    (P R.right).evalAt R.point (R.right_mem R.point_mem)

/-- The event that the two `h`-flats of a core-pair sample agree at every point of the sampled
core. -/
def pairSampleCoreAgreement
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) : Prop :=
  ∀ x : V, ∀ hx : x ∈ R.core.carrier,
    (P R.left).evalAt x (R.left_mem hx) =
      (P R.right).evalAt x (R.right_mem hx)

/-- The probability that two independent uniform `h`-flats through a uniform point disagree at
that point: the average over `x` of the pair-disagreement probability in the fiber over `x`. -/
def pointFiberPairDisagreementAvg
    [Fintype V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) : ℝ :=
  Probability.avg
    (fun x : V =>
      Probability.eventProb
        (fun pair : Through (K := K) (V := V) x h × Through (K := K) (V := V) x h =>
          pointFiberValue P x pair.1 ≠ pointFiberValue P x pair.2))

/-- Samples of the independent point-pair sampler: a point together with two `h`-flats through
it. -/
def PointFiberPairSample (h : ℕ) : Type _ :=
  Σ x : V, Through (K := K) (V := V) x h × Through (K := K) (V := V) x h

instance instFintypePointFiberPairSample
    [Fintype V] [∀ x : V, Fintype (Through (K := K) (V := V) x h)] :
    Fintype (PointFiberPairSample (K := K) (V := V) h) := by
  classical
  unfold PointFiberPairSample
  infer_instance

/-- The event that the two `h`-flats of a point-pair sample disagree at the point. -/
def pointFiberPairSampleDisagreement
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (R : PointFiberPairSample (K := K) (V := V) h) : Prop :=
  pointFiberValue P R.1 R.2.1 ≠ pointFiberValue P R.1 R.2.2

/-- The map from core-pair samples to point-pair samples that forgets the core. -/
def pairSampleToPointFiberPair
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) :
    PointFiberPairSample (K := K) (V := V) h :=
  ⟨R.point,
    ⟨⟨R.left, R.left_mem R.point_mem⟩,
      ⟨R.right, R.right_mem R.point_mem⟩⟩⟩

/-- Point disagreement on a core-pair sample is point-pair disagreement of its image under
`pairSampleToPointFiberPair`. -/
theorem pairSamplePointDisagreement_iff_pointFiberPairSampleDisagreement
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) :
    pairSamplePointDisagreement P R ↔
      pointFiberPairSampleDisagreement P (pairSampleToPointFiberPair R) := by
  rfl

/--
`pointFiberPairDisagreementAvg` is the disagreement probability under the uniform distribution on
`PointFiberPairSample`.
-/
theorem pointFiberPairDisagreementAvg_eq_eventProb
    [Fintype V] [Nonempty V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) :
    pointFiberPairDisagreementAvg P =
      Probability.eventProb (pointFiberPairSampleDisagreement P) := by
  classical
  have : ∀ x : V, Nonempty
      (Through (K := K) (V := V) x h × Through (K := K) (V := V) x h) := by
    intro x
    exact inferInstance
  have hcard :
      ∀ x : V,
        Fintype.card
            (Through (K := K) (V := V) x h × Through (K := K) (V := V) x h) =
          LinFlat.gaussianBinom K V h * LinFlat.gaussianBinom K V h := by
    intro x
    have hxcard :
        Fintype.card (Through (K := K) (V := V) x h) =
          LinFlat.gaussianBinom K V h :=
      calc
        Fintype.card (Through (K := K) (V := V) x h) =
            Fintype.card (LinFlat K V h) :=
          Fintype.card_congr (throughEquivLinFlat (K := K) (V := V) (d := h) x)
        _ = LinFlat.gaussianBinom K V h := rfl
    rw [Fintype.card_prod, hxcard]
  have hsig :=
    PCP.IncidenceSampler.Incidence.eventProb_sigma_eq_avg_fiber_eventProb_of_fiber_card_const
      (α := V)
      (β := fun x : V =>
        Through (K := K) (V := V) x h × Through (K := K) (V := V) x h)
      (n := LinFlat.gaussianBinom K V h * LinFlat.gaussianBinom K V h)
      hcard
      (E := fun R : PointFiberPairSample (K := K) (V := V) h =>
        pointFiberPairSampleDisagreement P R)
  change
    Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun pair : Through (K := K) (V := V) x h ×
                Through (K := K) (V := V) x h =>
              pointFiberValue P x pair.1 ≠ pointFiberValue P x pair.2)) =
      Probability.eventProb (pointFiberPairSampleDisagreement P)
  exact hsig.symm

/-- The point-disagreement probability under the uniform core-pair sampler. -/
def pairSamplePointDisagreementProb
    [Fintype V]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) : ℝ :=
  Probability.eventProb
    (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
      pairSamplePointDisagreement P R)

/-- `pairSamplePointDisagreementProb` is the probability of the pullback of point-pair
disagreement along `pairSampleToPointFiberPair`. -/
theorem pairSamplePointDisagreementProb_eq_preimage
    [Fintype V]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) :
    pairSamplePointDisagreementProb (t := t) P =
      Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          pointFiberPairSampleDisagreement P (pairSampleToPointFiberPair R)) := by
  rfl

/--
If every fiber of the forgetful map from core-pair samples to point-pair samples has the same
nonzero size, then the core-pair point-disagreement probability equals the independent point-pair
disagreement probability.
-/
theorem pointFiberPairDisagreementAvg_eq_pairSamplePointDisagreementProb_of_fiber_card_const
    [Fintype V] [Nonempty V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    [∀ R : PointFiberPairSample (K := K) (V := V) h,
      Fintype
        (RegularMap.Fiber
          (pairSampleToPointFiberPair (K := K) (V := V) (t := t) (h := h)) R)]
    [∀ R : PointFiberPairSample (K := K) (V := V) h,
      Nonempty
        (RegularMap.Fiber
          (pairSampleToPointFiberPair (K := K) (V := V) (t := t) (h := h)) R)]
    (fiberCard : ℕ)
    (hfiberCard :
      ∀ R : PointFiberPairSample (K := K) (V := V) h,
        Fintype.card
          (RegularMap.Fiber
            (pairSampleToPointFiberPair (K := K) (V := V) (t := t) (h := h)) R) =
          fiberCard)
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) :
    pointFiberPairDisagreementAvg P = pairSamplePointDisagreementProb (t := t) P := by
  have : Nonempty (PointFiberPairSample (K := K) (V := V) h) := by
    rcases (inferInstance : Nonempty V) with ⟨x⟩
    rcases (inferInstance : Nonempty (Through (K := K) (V := V) x h)) with ⟨S⟩
    exact ⟨⟨x, (S, S)⟩⟩
  rw [pointFiberPairDisagreementAvg_eq_eventProb P,
    pairSamplePointDisagreementProb_eq_preimage P]
  exact
    (RegularMap.eventProb_preimage_eq_of_fiber_card_const
      (pairSampleToPointFiberPair (K := K) (V := V) (t := t) (h := h))
      fiberCard hfiberCard
      (pointFiberPairSampleDisagreement P)).symm

/-- The probability, under the core-pair sampler, that the two sampled `h`-flats fail to agree
everywhere on the sampled core. -/
def pairSampleCoreDisagreementProb
    [Fintype V]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) : ℝ :=
  Probability.eventProb
    (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
      ¬ pairSampleCoreAgreement P R)

/--
Under the core-pair sampler, the probability of disagreement at the sampled point is at most the
probability of disagreement somewhere on the sampled core.
-/
theorem pairSample_pointDisagreement_le_coreDisagreement
    [Fintype V]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          pairSamplePointDisagreement P R) ≤
      Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          ¬ pairSampleCoreAgreement P R) := by
  exact Probability.eventProb_mono fun R hpoint hcore => hpoint (hcore R.point R.point_mem)

/-- If the core-disagreement probability is at most `ε`, so is the point-disagreement
probability. -/
theorem pairSample_pointDisagreement_le_of_coreDisagreement
    [Fintype V]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S) {ε : ℝ}
    (hcore :
      Probability.eventProb
          (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
            ¬ pairSampleCoreAgreement P R) ≤ ε) :
    Probability.eventProb
        (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
          pairSamplePointDisagreement P R) ≤ ε :=
  (pairSample_pointDisagreement_le_coreDisagreement P).trans hcore

/-- Restrictions of one ambient affine function `L x + c` agree on the core of every sample. -/
theorem pairSampleCoreAgreement_ambientRestriction
    (L : V →ₗ[K] K) (c : K)
    (R : (corePairGeometry (K := K) (V := V) t h).PairSample) :
    pairSampleCoreAgreement (fun S : CarrierAffFlat K V h => ambientRestriction S L c) R := by
  intro x hx
  calc
    ((ambientRestriction R.left L c).eval ⟨x, R.left_mem hx⟩)
        = L x + c := ambientRestriction_eval R.left L c ⟨x, R.left_mem hx⟩
    _ = (ambientRestriction R.right L c).eval ⟨x, R.right_mem hx⟩ :=
      (ambientRestriction_eval R.right L c ⟨x, R.right_mem hx⟩).symm

/-- The core-disagreement probability of the restrictions of an ambient affine function is
zero. -/
theorem pairSampleCoreDisagreementProb_ambientRestriction_eq_zero
    [Fintype V] (L : V →ₗ[K] K) (c : K) :
    pairSampleCoreDisagreementProb (t := t) (h := h)
        (fun S : CarrierAffFlat K V h => ambientRestriction S L c) = 0 := by
  unfold pairSampleCoreDisagreementProb
  rw [show
      (fun R : (corePairGeometry (K := K) (V := V) t h).PairSample =>
        ¬ pairSampleCoreAgreement
          (fun S : CarrierAffFlat K V h => ambientRestriction S L c) R) =
        fun _R : (corePairGeometry (K := K) (V := V) t h).PairSample => False by
    funext R
    simp [pairSampleCoreAgreement_ambientRestriction L c R]]
  simp

/--
Affine robust agreement from the core-pair sampler. Suppose `plurality x` is a most popular
value at `x` among the views through `x`, the independent point-pair disagreement probability is
at most the core-pair point-disagreement probability (hypothesis `hpointPair_le_coreSampler`),
the core-disagreement probability is at most `εCore`, and `plurality` differs from the affine
function `L x + c` on at most an `εGlobal` fraction of points. Then the fraction of `h`-flats
whose view is not the restriction of `L x + c` is at most
`(εCore + εGlobal) / (1 - 1 / |K|)`.
-/
theorem local_bad_eventProb_le_of_coreDisagreement_and_global_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (plurality : V → K) (L : V →ₗ[K] K) (c : K) {εCore εGlobal : ℝ}
    (hmax :
      ∀ (x : V) (a : K),
        Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = a) ≤
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = plurality x))
    (hpointPair_le_coreSampler :
      pointFiberPairDisagreementAvg P ≤ pairSamplePointDisagreementProb (t := t) P)
    (hcore : pairSampleCoreDisagreementProb (t := t) P ≤ εCore)
    (hglobal :
      Probability.eventProb (fun x : V => plurality x ≠ L x + c) ≤ εGlobal) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      (εCore + εGlobal) / (1 - 1 / (Fintype.card K : ℝ)) := by
  apply local_bad_eventProb_le_of_pair_disagreement_and_global_affine_error
    P plurality L c hmax
  · change pointFiberPairDisagreementAvg P ≤ εCore
    exact hpointPair_le_coreSampler.trans
      (pairSample_pointDisagreement_le_of_coreDisagreement P hcore)
  · exact hglobal

end AffineFunctional

end CarrierAffFlat

end

end Grassmann.Affine
