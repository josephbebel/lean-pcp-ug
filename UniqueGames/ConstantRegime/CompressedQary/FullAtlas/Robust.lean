import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightPatchOffDiagF2
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientVertexObservation
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightPatchOffDiagIncidenceF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RepresentativeAggregationBaseF2
import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals
import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.RobustDecodeF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.OneStepDescentF2

/-!
# Generic robust decoding for the full binary quotient-patch atlas

This file packages the full atlas `QuotientPatch 2 m r` as a vertex observation system and
builds the generic same-dual/inter-dual sampler layer needed by the compressed Grassmann route.
The module is dimension-parametric in the ambient label dimension `m`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_fullQuotientPatchAtlasRobust : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_fullQuotientPatchAtlasRobust : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

abbrev FullAtlasDualPatch (m r : ℕ) :=
  GrassmannAgreement.GrassmannSubspace F2
    (Module.Dual F2 (AffineLabelSpace 2 m)) r

/-- The full quotient-patch atlas as a quotient observation system. -/
def fullAtlasObservation {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    QuotientObservationSystem 2 m r where
  Patch := QuotientPatch 2 m r
  fintypePatch := by
    classical
    infer_instance
  weight := uniformObservationWeight
  patch := id
  value := decoded
  consistencyValue := consistencyValue

/-- Full quotient-patch observations have normalized uniform patch weight. -/
theorem fullAtlasObservation_weight_sum_eq_one
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ) :
    (∑ patch : (fullAtlasObservation (m := m) (r := r)
        decoded consistencyValue).Patch,
      (((fullAtlasObservation (m := m) (r := r)
        decoded consistencyValue).weight patch) : ℝ)) = 1 := by
  dsimp [fullAtlasObservation]
  exact uniformObservationWeight_sum_eq_one

/-- The local Grassmann functional represented by one decoded full-atlas patch. -/
def fullAtlasFunctional {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (patch : QuotientPatch 2 m r) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) patch.dualImageF2 :=
  patch.observationFunctionalF2 (decoded patch)

/-- A global label hits a decoded full-atlas quotient patch. -/
def fullAtlasPatchHit {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (lam : AffineLabelSpace 2 m) (patch : QuotientPatch 2 m r) : Prop :=
  patch.eval lam = decoded patch

/-- Uniform miss mass of a singleton global label against the full quotient-patch atlas. -/
def fullAtlasMissMass {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (lam : AffineLabelSpace 2 m) : ℝ :=
  Probability.avg (fun patch : QuotientPatch 2 m r =>
    if fullAtlasPatchHit decoded lam patch then 0 else 1)

/-- Uniform weighted predicate mass is the ordinary uniform average. -/
theorem fullAtlas_uniformObservationWeight_weightedMass_eq_avg
    {α : Type*} [Fintype α] (pred : α → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (fun x : α => uniformObservationWeight x) pred =
      Probability.avg (fun x : α => if pred x then (1 : ℝ) else 0) := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  calc
    (∑ x : α, (uniformObservationWeight x : ℝ) *
        if pred x then (1 : ℝ) else 0)
        =
      ∑ x : α, if pred x then (uniformObservationWeight x : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _hx
        by_cases hx : pred x <;> simp [hx]
    _ =
      Probability.avg (fun x : α => if pred x then (1 : ℝ) else 0) := by
        exact uniformObservationWeight_indicator_sum_eq_avg pred

/-- Singleton miss in the full-atlas observation is the uniform patch miss mass. -/
theorem fullAtlasObservation_missedMass_singleton_eq_fullAtlasMissMass
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (lam : AffineLabelSpace 2 m) :
    (fullAtlasObservation (m := m) (r := r)
        decoded consistencyValue).missedMassBy
        ({lam} : Finset (AffineLabelSpace 2 m)) =
      fullAtlasMissMass decoded lam := by
  classical
  let Obs := fullAtlasObservation (m := m) (r := r) decoded consistencyValue
  calc
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 m))
        =
      CompatibleEdgeMass.weightedMass Obs.weight
        (fun patch => (Obs.patch patch).eval lam ≠ Obs.value patch) := by
          exact QuotientObservationSystem.missedMass_singleton_eq Obs lam
    _ =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        (fun patch : QuotientPatch 2 m r => ¬ fullAtlasPatchHit decoded lam patch) := by
          unfold CompatibleEdgeMass.weightedMass
          apply Finset.sum_congr rfl
          intro patch _
          by_cases h : fullAtlasPatchHit decoded lam patch
          · have hObs : (Obs.patch patch).eval lam = Obs.value patch := by
              change patch.eval lam = decoded patch
              exact h
            simp [hObs, h]
          · have hObs : (Obs.patch patch).eval lam ≠ Obs.value patch := by
              change patch.eval lam ≠ decoded patch
              exact h
            simp [hObs, h]
            change uniformObservationWeight patch = uniformObservationWeight patch
            rfl
    _ = fullAtlasMissMass decoded lam := by
          rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
          unfold fullAtlasMissMass
          apply Probability.avg_eq_of_const
          intro patch
          by_cases hhit : fullAtlasPatchHit decoded lam patch <;> simp [hhit]

/-- Explicit alias for the existing full quotient-patch dual-image fiber. -/
abbrev QuotientPatchFiberByDual (m r : ℕ) (W : FullAtlasDualPatch m r) :=
  QuotientPatchDualImageFiber m r W

/-- Uniform quotient-patch averages disintegrate by the dual-image fiber. -/
theorem fullAtlas_avg_eq_avg_dualImageFiber
    {m r : ℕ}
    [Nonempty (FullAtlasDualPatch m r)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg (fun patch : QuotientPatch 2 m r => F patch) =
      Probability.avg (fun W : FullAtlasDualPatch m r =>
        Probability.avg (fun patch : QuotientPatchFiberByDual m r W => F patch.1)) := by
  exact quotientPatch_avg_eq_avg_dualImageFiber (m := m) (r := r) F

/-- Dual-first same-image pair sampler for the full quotient-patch atlas. -/
structure FullAtlasFiberPair (m r : ℕ) where
  W : FullAtlasDualPatch m r
  p1 : QuotientPatchFiberByDual m r W
  p2 : QuotientPatchFiberByDual m r W

namespace FullAtlasFiberPair

def equivSigma (m r : ℕ) :
    FullAtlasFiberPair m r ≃
      (Σ W : FullAtlasDualPatch m r,
        QuotientPatchFiberByDual m r W × QuotientPatchFiberByDual m r W) where
  toFun p := ⟨p.W, p.p1, p.p2⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    rcases p with ⟨W, p1, p2⟩
    rfl

instance instFintype (m r : ℕ) :
    Fintype (FullAtlasFiberPair m r) := by
  classical
  exact Fintype.ofEquiv _ (equivSigma m r).symm

end FullAtlasFiberPair

/-- Transport the decoded functional of a fiber element to its explicit dual-image index. -/
def fullAtlasFiberFunctional {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (W : FullAtlasDualPatch m r)
    (patch : QuotientPatchFiberByDual m r W) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) W :=
  Eq.ndrec
    (motive := fun W' =>
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W')
    (fullAtlasFunctional decoded patch.1) patch.2

/-- Two full-atlas fiber samples agree exactly as functionals on their shared dual image. -/
def fullAtlasFiberPairAgree {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (pair : FullAtlasFiberPair m r) : Prop :=
  fullAtlasFiberFunctional decoded pair.W pair.p1 =
    fullAtlasFiberFunctional decoded pair.W pair.p2

/-- Uniform same-dual fiber-pair agreement for the full quotient-patch atlas. -/
def fullAtlasFiberPairAgreement {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) : ℝ :=
  Probability.avg (fun pair : FullAtlasFiberPair m r =>
    if fullAtlasFiberPairAgree decoded pair then (1 : ℝ) else 0)

/-- Conditional mass of a local functional inside one full-atlas dual-image fiber. -/
def fullAtlasDualImageFunctionalMass {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (W : FullAtlasDualPatch m r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W) : NNReal :=
  ∑ patch : QuotientPatchFiberByDual m r W,
    if fullAtlasFiberFunctional decoded W patch = φ then
      uniformObservationWeight patch
    else 0

theorem fullAtlasDualImageFunctionalMass_sum_eq_one
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (W : FullAtlasDualPatch m r)
    [Nonempty (QuotientPatchFiberByDual m r W)] :
    (∑ φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W,
      (fullAtlasDualImageFunctionalMass decoded W φ : ℝ)) = 1 := by
  classical
  rw [← uniformObservationWeight_sum_eq_one
    (Patch := QuotientPatchFiberByDual m r W)]
  unfold fullAtlasDualImageFunctionalMass
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro patch _hpatch
  rw [Finset.sum_eq_single (fullAtlasFiberFunctional decoded W patch)]
  · simp
  · intro φ _hφ hφ
    have hf : fullAtlasFiberFunctional decoded W patch ≠ φ := fun h => hφ h.symm
    simp [hf]
  · intro hmem
    simp at hmem

/-- The plurality functional in a fixed full-atlas dual-image fiber. -/
def fullAtlasRepresentative
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) :
    QuotientObservationDualRepresentative m r :=
  fun W =>
    Classical.choose <|
      Finset.exists_max_image
        (s := (Finset.univ :
          Finset (GrassmannAgreement.GrassmannFunctional F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) W)))
        (f := fun φ => (fullAtlasDualImageFunctionalMass decoded W φ : ℝ))
        (by simp)

theorem fullAtlasDualImageFunctionalMass_le_representative
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (W : FullAtlasDualPatch m r)
    (φ :
      GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) W) :
    fullAtlasDualImageFunctionalMass decoded W φ ≤
      fullAtlasDualImageFunctionalMass decoded W
        (fullAtlasRepresentative decoded W) := by
  classical
  obtain ⟨_hmem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ :
          Finset (GrassmannAgreement.GrassmannFunctional F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) W)))
        (f := fun φ => (fullAtlasDualImageFunctionalMass decoded W φ : ℝ))
        (by simp)
  exact_mod_cast hmax φ (by simp)

/-- Full-atlas inter sampler, staged through the existing off-diagonal Grassmann sampler. -/
abbrev FullAtlasInterPair (m r : ℕ) :=
  RightQuotientPatchOffDiagKey m r

/-- Concrete inter agreement of the two decoded endpoint quotient-patch functionals. -/
def fullAtlasInterPairAgree {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (pair : FullAtlasInterPair m r) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (fullAtlasFunctional decoded pair.leftPatch)
    (fullAtlasFunctional decoded pair.rightPatch)

/-- Uniform inter-dual-image agreement for the full quotient-patch atlas. -/
def fullAtlasInterPairAgreement {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fullAtlasInterPairAgree decoded)

/-- Representative inter agreement on a full-atlas inter pair. -/
def fullAtlasInterPairRepresentativeAgree {m r : ℕ}
    (rep : QuotientObservationDualRepresentative m r)
    (pair : FullAtlasInterPair m r) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (rep pair.leftPatch.dualImageF2)
    (rep pair.rightPatch.dualImageF2)

theorem fullAtlasInterPair_coherent_endpoints_and_agree_imply_repAgree
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (pair : FullAtlasInterPair m r)
    (h1 : fullAtlasFunctional decoded pair.leftPatch = rep pair.leftPatch.dualImageF2)
    (h2 : fullAtlasFunctional decoded pair.rightPatch = rep pair.rightPatch.dualImageF2)
    (hagree : fullAtlasInterPairAgree decoded pair) :
    fullAtlasInterPairRepresentativeAgree rep pair := by
  unfold fullAtlasInterPairRepresentativeAgree fullAtlasInterPairAgree at *
  rw [← h1, ← h2]
  exact hagree

/-- Representative sampler attached to the generic full-atlas inter-pair type. -/
def fullAtlasRepresentativePairSampler
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative m r) :
    RepresentativePairSampler
      (fullAtlasObservation (m := m) (r := r) decoded consistencyValue) rep where
  Pair := FullAtlasInterPair m r
  fintypePair := by
    classical
    infer_instance
  pairWeight := uniformObservationWeight
  leftPatch := fun pair => pair.leftPatch
  rightPatch := fun pair => pair.rightPatch
  interAgree := fullAtlasInterPairAgree decoded
  representativeAgree := fullAtlasInterPairRepresentativeAgree rep
  point := by
    intro pair h1 h2 hagree
    exact fullAtlasInterPair_coherent_endpoints_and_agree_imply_repAgree
      decoded rep pair h1 h2 hagree

@[simp]
theorem fullAtlasRepresentativePairSampler_pairWeight_sum
    {m r : ℕ} [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative m r) :
    (∑ pair : (fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded consistencyValue rep).Pair,
      (((fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded consistencyValue rep).pairWeight pair) : ℝ)) = 1 := by
  change (∑ pair : FullAtlasInterPair m r,
      (uniformObservationWeight pair : ℝ)) = 1
  exact uniformObservationWeight_sum_eq_one

@[simp]
theorem fullAtlasRepresentativePairSampler_interPairAgreement_eq
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative m r) :
    (fullAtlasRepresentativePairSampler
      (m := m) (r := r) decoded consistencyValue rep).interPairAgreement =
      fullAtlasInterPairAgreement decoded := by
  classical
  unfold RepresentativePairSampler.interPairAgreement fullAtlasInterPairAgreement
  rfl

/-- Incoherence predicate for the full-atlas representative family. -/
def fullAtlasRepresentativeIncoherent {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative m r)
    (patch : QuotientPatch 2 m r) : Prop :=
  ¬ (fullAtlasObservation (m := m) (r := r)
      decoded consistencyValue).RepresentativeCoherent rep patch

theorem fullAtlasInterPair_leftEndpoint_avg_eq_patch_avg
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty (FullAtlasDualPatch m r)]
    [Fintype (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S : FullAtlasDualPatch m r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S : FullAtlasDualPatch m r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg (fun pair : FullAtlasInterPair m r => F pair.leftPatch) =
      Probability.avg F := by
  exact RightQuotientPatchOffDiagKey.leftPatch_avg_eq_quotientPatch_avg
    (m := m) (r := r) hr F

theorem fullAtlasInterPair_rightEndpoint_avg_eq_patch_avg
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty (FullAtlasDualPatch m r)]
    [Fintype (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S : FullAtlasDualPatch m r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S : FullAtlasDualPatch m r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg (fun pair : FullAtlasInterPair m r => F pair.rightPatch) =
      Probability.avg F := by
  exact RightQuotientPatchOffDiagKey.rightPatch_avg_eq_quotientPatch_avg
    (m := m) (r := r) hr F

theorem fullAtlasInterPair_leftEndpoint_weightedMass_eq_patch_weightedMass
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty (FullAtlasDualPatch m r)]
    [Fintype (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S : FullAtlasDualPatch m r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S : FullAtlasDualPatch m r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (pred : QuotientPatch 2 m r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
        (fun pair => pred pair.leftPatch) =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        pred := by
  classical
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg,
    fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  exact fullAtlasInterPair_leftEndpoint_avg_eq_patch_avg
    (m := m) (r := r) hr
    (fun patch : QuotientPatch 2 m r => if pred patch then (1 : ℝ) else 0)

theorem fullAtlasInterPair_rightEndpoint_weightedMass_eq_patch_weightedMass
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty (FullAtlasDualPatch m r)]
    [Fintype (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty (GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S : FullAtlasDualPatch m r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S : FullAtlasDualPatch m r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W : GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (pred : QuotientPatch 2 m r → Prop) [DecidablePred pred] :
    CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
        (fun pair => pred pair.rightPatch) =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        pred := by
  classical
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg,
    fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  exact fullAtlasInterPair_rightEndpoint_avg_eq_patch_avg
    (m := m) (r := r) hr
    (fun patch : QuotientPatch 2 m r => if pred patch then (1 : ℝ) else 0)

def fullAtlasRepresentativeCoherent {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (patch : QuotientPatch 2 m r) : Prop :=
  fullAtlasFunctional decoded patch = rep patch.dualImageF2

def fullAtlasRepresentativeCoherenceMass {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fullAtlasRepresentativeCoherent decoded rep)

def fullAtlasRepresentativeCoherenceMiss {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch => ¬ fullAtlasRepresentativeCoherent decoded rep patch)

def fullAtlasInterLeftCoherenceMiss {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.leftPatch)

def fullAtlasInterRightCoherenceMiss {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.rightPatch)

def fullAtlasRepresentativeExplainedBy {m r : ℕ}
    (rep : QuotientObservationDualRepresentative m r)
    (lam : AffineLabelSpace 2 m)
    (patch : QuotientPatch 2 m r) : Prop :=
  rep patch.dualImageF2 =
    GrassmannAgreement.GrassmannFunctional.globalRestrict
      (GrassmannAgreement.dualEvalLinearF2 lam) patch.dualImageF2

def fullAtlasRepresentativeMissMass {m r : ℕ}
    (rep : QuotientObservationDualRepresentative m r)
    (lam : AffineLabelSpace 2 m) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
    (fun patch => ¬ fullAtlasRepresentativeExplainedBy rep lam patch)

def fullAtlasRepresentativePairAgreement {m r : ℕ}
    (rep : QuotientObservationDualRepresentative m r) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
    (fullAtlasInterPairRepresentativeAgree rep)

/--
The full-atlas representative inter-pair predicate is exactly the Grassmann off-diagonal
face-consistency predicate after forgetting the concrete quotient-patch fibers.
-/
theorem fullAtlasInterPairRepresentativeAgree_iff_offDiagFaceConsistent
    {m r : ℕ}
    (rep : QuotientObservationDualRepresentative m r)
    (pair : FullAtlasInterPair m r) :
    fullAtlasInterPairRepresentativeAgree rep pair ↔
      GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 m))
        (k := Nat.succ r) rep pair.grassmannKey := by
  unfold fullAtlasInterPairRepresentativeAgree
    GrassmannAgreement.grassmannOffDiagFaceConsistent
    GrassmannAgreement.grassmannFaceConsistent
  rw [RightQuotientPatchOffDiagKey.leftPatch_dualImageF2,
    RightQuotientPatchOffDiagKey.rightPatch_dualImageF2]

/--
Representative agreement over the full quotient-patch inter sampler is the ordinary Grassmann
off-diagonal face-consistency mass of the representative family.
-/
theorem fullAtlasRepresentativePairAgreement_eq_offDiagFaceConsistent_avg
    {m r : ℕ}
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (FullAtlasDualPatch m r)]
    (rep : QuotientObservationDualRepresentative m r)
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 m))
        (k := Nat.succ r) rep)] :
    fullAtlasRepresentativePairAgreement rep =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if GrassmannAgreement.grassmannOffDiagFaceConsistent
            (V := Module.Dual F2 (AffineLabelSpace 2 m))
            (k := Nat.succ r) rep s then (1 : ℝ) else 0) := by
  classical
  unfold fullAtlasRepresentativePairAgreement
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  calc
    Probability.avg (fun pair : FullAtlasInterPair m r =>
        if fullAtlasInterPairRepresentativeAgree rep pair then (1 : ℝ) else 0)
        =
      Probability.avg (fun pair : FullAtlasInterPair m r =>
        if GrassmannAgreement.grassmannOffDiagFaceConsistent
            (V := Module.Dual F2 (AffineLabelSpace 2 m))
            (k := Nat.succ r) rep pair.grassmannKey then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro pair
        by_cases hrep : fullAtlasInterPairRepresentativeAgree rep pair
        · have hgrass :
            GrassmannAgreement.grassmannOffDiagFaceConsistent
              (V := Module.Dual F2 (AffineLabelSpace 2 m))
              (k := Nat.succ r) rep pair.grassmannKey :=
            (fullAtlasInterPairRepresentativeAgree_iff_offDiagFaceConsistent
              rep pair).1 hrep
          simp [hrep, hgrass]
        · have hgrass :
            ¬ GrassmannAgreement.grassmannOffDiagFaceConsistent
              (V := Module.Dual F2 (AffineLabelSpace 2 m))
              (k := Nat.succ r) rep pair.grassmannKey := by
            intro hgrass
            exact hrep
              ((fullAtlasInterPairRepresentativeAgree_iff_offDiagFaceConsistent
                rep pair).2 hgrass)
          simp [hrep, hgrass]
    _ =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if GrassmannAgreement.grassmannOffDiagFaceConsistent
            (V := Module.Dual F2 (AffineLabelSpace 2 m))
            (k := Nat.succ r) rep s then (1 : ℝ) else 0) := by
        exact RightQuotientPatchOffDiagKey.grassmannKey_avg
          (m := m) (r := r)
          (F := fun s : RightQuotientPatchOffDiagBase m r =>
            if GrassmannAgreement.grassmannOffDiagFaceConsistent
                (V := Module.Dual F2 (AffineLabelSpace 2 m))
                (k := Nat.succ r) rep s then (1 : ℝ) else 0)

/--
Full-atlas representative agreement is bounded by ordinary lower Grassmann pair agreement.

The only non-uniform hypothesis is the standard binary hyperplane-extension cardinality used by
the off-diagonal-to-pair-agreement comparison.
-/
theorem fullAtlasRepresentativePairAgreement_le_grassmannPairAgreement
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (FullAtlasDualPatch m r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2),
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m))
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2),
      DecidableEq (GrassmannAgreement.GrassmannFunctional F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) S)]
    (rep : QuotientObservationDualRepresentative m r)
    [DecidablePred
      (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 m))
        (k := Nat.succ r) rep)]
    [DecidablePred
      (GrassmannAgreement.grassmannOffDiagFaceConsistent
        (V := Module.Dual F2 (AffineLabelSpace 2 m))
        (k := Nat.succ r) rep)]
    (S₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2))
    (hcard_gt :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 2),
        1 < Fintype.card
          (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 m))
            (r := Nat.succ r - 2) (k := Nat.succ r - 1) S)) :
    fullAtlasRepresentativePairAgreement rep ≤
      GrassmannAgreement.grassmannPairAgreement F2
        (Module.Dual F2 (AffineLabelSpace 2 m))
        (r := Nat.succ r - 2) (k := Nat.succ r - 1) rep := by
  classical
  rw [fullAtlasRepresentativePairAgreement_eq_offDiagFaceConsistent_avg
    (m := m) (r := r) rep]
  exact
    GrassmannAgreement.grassmannOffDiagFaceConsistent_avg_le_pairAgreement
      (V := Module.Dual F2 (AffineLabelSpace 2 m))
      (k := Nat.succ r) (by omega) rep S₀ hcard_gt

theorem fullAtlasInterPairAgreement_eq_weightedMass {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r) :
    fullAtlasInterPairAgreement decoded =
      CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
        (fullAtlasInterPairAgree decoded) := by
  rfl

theorem fullAtlasRepresentativeCoherenceMiss_le_of_mass_ge
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {ζ : ℝ}
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    fullAtlasRepresentativeCoherenceMiss decoded rep ≤ ζ := by
  classical
  have hpartition :=
    CompatibleEdgeMass.weightedMass_add_compl
      (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
      (fullAtlasRepresentativeCoherent decoded rep)
  have hweight :
      (∑ patch : QuotientPatch 2 m r, (uniformObservationWeight patch : ℝ)) = 1 :=
    uniformObservationWeight_sum_eq_one
  change
    fullAtlasRepresentativeCoherenceMass decoded rep +
        fullAtlasRepresentativeCoherenceMiss decoded rep =
      ∑ patch : QuotientPatch 2 m r, (uniformObservationWeight patch : ℝ) at hpartition
  nlinarith

theorem fullAtlasRepresentativePairAgreement_ge_of_interAgreement_and_coherence
    {m r : ℕ}
    [Nonempty (FullAtlasInterPair m r)]
    [Nonempty (QuotientPatch 2 m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    {ξ ζ : ℝ}
    (hmargL :
      fullAtlasInterLeftCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hmargR :
      fullAtlasInterRightCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep) :
    1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep := by
  classical
  let RepBad : FullAtlasInterPair m r → Prop :=
    fun pair => ¬ fullAtlasInterPairRepresentativeAgree rep pair
  let LeftBad : FullAtlasInterPair m r → Prop :=
    fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.leftPatch
  let RightBad : FullAtlasInterPair m r → Prop :=
    fun pair => ¬ fullAtlasRepresentativeCoherent decoded rep pair.rightPatch
  let InterBad : FullAtlasInterPair m r → Prop :=
    fun pair => ¬ fullAtlasInterPairAgree decoded pair
  have hweight :
      (∑ pair : FullAtlasInterPair m r, (uniformObservationWeight pair : ℝ)) = 1 :=
    uniformObservationWeight_sum_eq_one
  have hcohMiss : fullAtlasRepresentativeCoherenceMiss decoded rep ≤ ζ :=
    fullAtlasRepresentativeCoherenceMiss_le_of_mass_ge decoded rep hcoh
  have hleftMiss : fullAtlasInterLeftCoherenceMiss decoded rep ≤ ζ := by
    rw [hmargL]
    exact hcohMiss
  have hrightMiss : fullAtlasInterRightCoherenceMiss decoded rep ≤ ζ := by
    rw [hmargR]
    exact hcohMiss
  have hinterMiss :
      CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair) InterBad ≤ ξ := by
    have hpartition :=
      CompatibleEdgeMass.weightedMass_add_compl
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
        (fullAtlasInterPairAgree decoded)
    have hinterWeighted :
        CompatibleEdgeMass.weightedMass
            (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
            (fullAtlasInterPairAgree decoded) =
          fullAtlasInterPairAgreement decoded := by
      exact (fullAtlasInterPairAgreement_eq_weightedMass decoded).symm
    change
      CompatibleEdgeMass.weightedMass
          (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
          (fullAtlasInterPairAgree decoded) +
        CompatibleEdgeMass.weightedMass
          (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
          InterBad =
        ∑ pair : FullAtlasInterPair m r, (uniformObservationWeight pair : ℝ) at hpartition
    nlinarith
  have hcover : ∀ pair, RepBad pair → LeftBad pair ∨ RightBad pair ∨ InterBad pair := by
    intro pair hrepBad
    by_cases hL : fullAtlasRepresentativeCoherent decoded rep pair.leftPatch
    · by_cases hR : fullAtlasRepresentativeCoherent decoded rep pair.rightPatch
      · by_cases hI : fullAtlasInterPairAgree decoded pair
        · have hrepGood :=
            fullAtlasInterPair_coherent_endpoints_and_agree_imply_repAgree
              decoded rep pair hL hR hI
          exact False.elim (hrepBad hrepGood)
        · exact Or.inr (Or.inr hI)
      · exact Or.inr (Or.inl hR)
    · exact Or.inl hL
  have hrepBadMass :
      CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair) RepBad ≤
        ξ + 2 * ζ := by
    have hmass :=
      CompatibleEdgeMass.weightedMass_le_add_three_of_subset_union
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
        RepBad LeftBad RightBad InterBad hcover
    have hleft_eq :
        CompatibleEdgeMass.weightedMass
            (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair) LeftBad =
          fullAtlasInterLeftCoherenceMiss decoded rep := rfl
    have hright_eq :
        CompatibleEdgeMass.weightedMass
            (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair) RightBad =
          fullAtlasInterRightCoherenceMiss decoded rep := rfl
    rw [hleft_eq, hright_eq] at hmass
    nlinarith
  have hpartitionRep :=
    CompatibleEdgeMass.weightedMass_add_compl
      (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair)
      (fullAtlasInterPairRepresentativeAgree rep)
  change
    fullAtlasRepresentativePairAgreement rep +
      CompatibleEdgeMass.weightedMass
        (fun pair : FullAtlasInterPair m r => uniformObservationWeight pair) RepBad =
      ∑ pair : FullAtlasInterPair m r, (uniformObservationWeight pair : ℝ) at hpartitionRep
  nlinarith

theorem fullAtlasMissMass_eq_weightedMass_not_hit
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (lam : AffineLabelSpace 2 m) :
    fullAtlasMissMass decoded lam =
      CompatibleEdgeMass.weightedMass
        (fun patch : QuotientPatch 2 m r => uniformObservationWeight patch)
        (fun patch => ¬ fullAtlasPatchHit decoded lam patch) := by
  classical
  rw [fullAtlas_uniformObservationWeight_weightedMass_eq_avg]
  unfold fullAtlasMissMass
  apply Probability.avg_eq_of_const
  intro patch
  by_cases hhit : fullAtlasPatchHit decoded lam patch <;> simp [hhit]

theorem fullAtlasMissMass_le_coherenceMiss_add_representativeMiss
    {m r : ℕ}
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (lam : AffineLabelSpace 2 m) :
    fullAtlasMissMass decoded lam ≤
      fullAtlasRepresentativeCoherenceMiss decoded rep +
        fullAtlasRepresentativeMissMass rep lam := by
  classical
  rw [fullAtlasMissMass_eq_weightedMass_not_hit]
  unfold fullAtlasRepresentativeCoherenceMiss fullAtlasRepresentativeMissMass
  apply CompatibleEdgeMass.weightedMass_le_add_of_subset_union
  intro patch hmiss
  by_cases hcoh : fullAtlasRepresentativeCoherent decoded rep patch
  · right
    intro hexpl
    have hfun :
        fullAtlasFunctional decoded patch =
          GrassmannAgreement.GrassmannFunctional.globalRestrict
            (GrassmannAgreement.dualEvalLinearF2 lam) patch.dualImageF2 := by
      rw [hcoh, hexpl]
    have hhit : fullAtlasPatchHit decoded lam patch := by
      exact ((patch.eval_iff_observationFunctionalF2_eq_globalRestrict
        (decoded patch) lam).2 hfun)
    exact hmiss hhit
  · exact Or.inl hcoh

theorem fullQuotientPatchAtlas_robustDecode_F2_withBase_direct
    {m r : ℕ}
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hmargL :
      fullAtlasInterLeftCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hmargR :
      fullAtlasInterRightCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hfiber_le_coh :
      fiberPairAgreement ≤ fullAtlasRepresentativeCoherenceMass decoded rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep →
        ∃ lam : AffineLabelSpace 2 m,
          fullAtlasRepresentativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasMissMass decoded lam ≤
        ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ) := by
  classical
  have hcoh : 1 - ζ ≤ fullAtlasRepresentativeCoherenceMass decoded rep :=
    le_trans hfiber hfiber_le_coh
  have hrepPair :
      1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep :=
    fullAtlasRepresentativePairAgreement_ge_of_interAgreement_and_coherence
      decoded rep hmargL hmargR hinter hcoh
  rcases hrobust hrepPair with ⟨lam, hrepMiss⟩
  refine ⟨lam, ?_⟩
  have hcohMiss : fullAtlasRepresentativeCoherenceMiss decoded rep ≤ ζ :=
    fullAtlasRepresentativeCoherenceMiss_le_of_mass_ge decoded rep hcoh
  have hmiss :=
    fullAtlasMissMass_le_coherenceMiss_add_representativeMiss decoded rep lam
  nlinarith

theorem fullQuotientPatchAtlas_robustDecode_F2_linear_direct
    {m r : ℕ}
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hmargL :
      fullAtlasInterLeftCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hmargR :
      fullAtlasInterRightCoherenceMiss decoded rep =
        fullAtlasRepresentativeCoherenceMiss decoded rep)
    (hfiber_le_coh :
      fiberPairAgreement ≤ fullAtlasRepresentativeCoherenceMass decoded rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ fullAtlasRepresentativePairAgreement rep →
        ∃ lam : AffineLabelSpace 2 m,
          fullAtlasRepresentativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasMissMass decoded lam ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase B r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) * ζ := by
  classical
  rcases
      fullQuotientPatchAtlas_robustDecode_F2_withBase_direct
        decoded rep B hmargL hmargR hfiber_le_coh hrobust hinter hfiber with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  calc
    fullAtlasMissMass decoded lam
        ≤ ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase B r
            (ξ + 2 * ζ) := hmiss
    _ = GrassmannAgreement.robustGrassmannConstantF2WithBase B r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) * ζ := by
        rw [GrassmannAgreement.robustGrassmannErrorF2WithBase_eq_const_mul]
        ring

/--
Full-atlas robust decoding from a representative family whose same-dual fiber coherence
dominates the supplied fiber-agreement quantity.  The remaining Grassmann robust step is supplied
as an input, so this theorem is reusable for both the auxiliary left atlas and the right atlas.
-/
theorem fullQuotientPatchAtlas_robustDecode_F2_withBase_of_representative
    {m r : ℕ}
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hfiber_le_coh :
      fiberPairAgreement ≤
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤
          (fullAtlasRepresentativePairSampler
            (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
            rep).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 m,
          (fullAtlasObservation (m := m) (r := r)
            decoded (fullAtlasInterPairAgreement decoded)).representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hmargL :
      (fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
        rep).leftCoherenceMiss =
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMiss rep)
    (hmargR :
      (fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
        rep).rightCoherenceMiss =
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMiss rep)
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasMissMass decoded lam ≤
        ζ + GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ) := by
  classical
  let Obs :=
    fullAtlasObservation (m := m) (r := r) decoded
      (fullAtlasInterPairAgreement decoded)
  let S :=
    fullAtlasRepresentativePairSampler
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) rep
  have hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1 := by
    dsimp [S]
    exact fullAtlasRepresentativePairSampler_pairWeight_sum
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) rep
  have hobsWeight : (∑ patch : Obs.Patch, (Obs.weight patch : ℝ)) = 1 := by
    dsimp [Obs]
    exact fullAtlasObservation_weight_sum_eq_one
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
  have hinterS : 1 - ξ ≤ S.interPairAgreement := by
    dsimp [S]
    rw [fullAtlasRepresentativePairSampler_interPairAgreement_eq]
    exact hinter
  rcases
      robustVertexwiseQuotientListDecode_F2_weightedRepresentative_withBase
        Obs rep S B hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
        hinterS hfiber with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  rw [← fullAtlasObservation_missedMass_singleton_eq_fullAtlasMissMass
    (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) lam]
  exact hmiss

theorem fullQuotientPatchAtlas_robustDecode_F2_linear_of_representative
    {m r : ℕ}
    [Nonempty (QuotientPatch 2 m r)]
    [Nonempty (FullAtlasInterPair m r)]
    (decoded : QuotientPatch 2 m r → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative m r)
    (B : ℝ)
    {fiberPairAgreement ξ ζ : ℝ}
    (hfiber_le_coh :
      fiberPairAgreement ≤
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤
          (fullAtlasRepresentativePairSampler
            (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
            rep).representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 m,
          (fullAtlasObservation (m := m) (r := r)
            decoded (fullAtlasInterPairAgreement decoded)).representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2WithBase B r (ξ + 2 * ζ))
    (hmargL :
      (fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
        rep).leftCoherenceMiss =
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMiss rep)
    (hmargR :
      (fullAtlasRepresentativePairSampler
        (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
        rep).rightCoherenceMiss =
        (fullAtlasObservation (m := m) (r := r)
          decoded (fullAtlasInterPairAgreement decoded)).representativeCoherenceMiss rep)
    (hinter : 1 - ξ ≤ fullAtlasInterPairAgreement decoded)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 m,
      fullAtlasMissMass decoded lam ≤
        GrassmannAgreement.robustGrassmannConstantF2WithBase B r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2WithBase B r + 1) * ζ := by
  classical
  let Obs :=
    fullAtlasObservation (m := m) (r := r) decoded
      (fullAtlasInterPairAgreement decoded)
  let S :=
    fullAtlasRepresentativePairSampler
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) rep
  have hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1 := by
    dsimp [S]
    exact fullAtlasRepresentativePairSampler_pairWeight_sum
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) rep
  have hobsWeight : (∑ patch : Obs.Patch, (Obs.weight patch : ℝ)) = 1 := by
    dsimp [Obs]
    exact fullAtlasObservation_weight_sum_eq_one
      (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded)
  have hinterS : 1 - ξ ≤ S.interPairAgreement := by
    dsimp [S]
    rw [fullAtlasRepresentativePairSampler_interPairAgreement_eq]
    exact hinter
  rcases
      robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear_withBase
        Obs rep S B hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
        hinterS hfiber with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  rw [← fullAtlasObservation_missedMass_singleton_eq_fullAtlasMissMass
    (m := m) (r := r) decoded (fullAtlasInterPairAgreement decoded) lam]
  exact hmiss

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
