import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.InterWeightsF2
import UniqueGames.ConstantRegime.CompressedQary.Core.ProjectionStitching

/-!
# Left pullback atlas for the concrete binary mixed-Grassmann sampler

The left endpoint observations are pullbacks `P ∘ π_{u,k}` of right quotient patches along the
outer affine projections.  Their dual images are therefore contained in the atlas of projection
dual images `im π_{u,k}^*`; they are not uniformly distributed over all `r`-planes in the left
dual label space.

This file records that atlas geometry and proves the finite exact-to-robust principle used by the
left side of the concrete sampler route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_leftPullbackAtlas : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_leftPullbackAtlas : NeZero 2 :=
  ⟨by decide⟩

section
open UniqueGames.AffineMapData

/-- The linear part of a composition is the composition of the linear parts. -/
theorem _root_.UniqueGames.AffineMapData.linearPartF2_comp {m r s : ℕ}
    (A : AffineMapData 2 r s) (B : AffineMapData 2 m r) :
    (A.comp B).linearPartF2 = A.linearPartF2.comp B.linearPartF2 := by
  ext x j
  simp only [linearPartF2_apply, comp, LinearMap.comp_apply]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/--
The dual image of a composed binary affine map is contained in the dual image of the inner map.
-/
theorem _root_.UniqueGames.AffineMapData.linearPartF2_comp_dualMap_range_le {m r s : ℕ}
    (A : AffineMapData 2 r s) (B : AffineMapData 2 m r) :
    LinearMap.range (A.comp B).linearPartF2.dualMap ≤
      LinearMap.range B.linearPartF2.dualMap := by
  intro φ hφ
  rcases hφ with ⟨ψ, hψ⟩
  refine ⟨A.linearPartF2.dualMap ψ, ?_⟩
  rw [← hψ]
  ext x
  simp [linearPartF2_comp, LinearMap.dualMap_apply]

end

namespace AffineSurjMap
open Boolean

variable {a b : ℕ}

/-- A binary surjective affine projection as a quotient patch. -/
def asQuotientPatchF2 (π : AffineSurjMap 2 a b) : QuotientPatch 2 a b where
  data := π.toMap
  surj := π.surjective

/-- The dual image of the linear part of a binary surjective affine projection. -/
def dualImageF2 (π : AffineSurjMap 2 a b) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 a)) b :=
  π.asQuotientPatchF2.dualImageF2

end AffineSurjMap

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Projection-dual atlas image `im (π_{u,k})^*` at a left outer vertex. -/
def leftProjectionDualImage
    (G : AffineProjectionOuter 2 D) (u : G.U) (k : Fin D) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) G.b :=
  (G.proj u k).dualImageF2

/-- The span of all projection-dual atlas charts at a left outer vertex. -/
def leftProjectionDualSpan
    (G : AffineProjectionOuter 2 D) (u : G.U) :
    Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)) :=
  ⨆ k : Fin D,
    (leftProjectionDualImage G u k :
      Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))

theorem leftProjectionDualImage_le_span
    (G : AffineProjectionOuter 2 D) (u : G.U) (k : Fin D) :
    (leftProjectionDualImage G u k :
      Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ≤
      leftProjectionDualSpan G u := by
  simpa [leftProjectionDualSpan] using
    (le_iSup
      (fun k : Fin D =>
        (leftProjectionDualImage G u k :
          Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))) k)

/--
The actual left observation dual image is contained in the projection-dual chart for its
outer incidence.
-/
theorem leftPatch_dualImageF2_le_leftProjectionDualImage
    (e : AffineProjectionQuotientEdge G r) :
    ((e.leftPatch).dualImageF2 :
      Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ≤
      (leftProjectionDualImage G e.u e.k :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) := by
  change
    LinearMap.range (e.patch.data.comp (G.proj e.u e.k).toMap).linearPartF2.dualMap ≤
      LinearMap.range ((G.proj e.u e.k).toMap.linearPartF2.dualMap)
  exact AffineMapData.linearPartF2_comp_dualMap_range_le e.patch.data (G.proj e.u e.k).toMap

theorem leftObsDualImage_le_leftProjectionDualImage
    (u : G.U) (p : LeftObservationPatch (G := G) (r := r) u) :
    (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ≤
      (leftProjectionDualImage G u p.1.k :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) := by
  rcases p with ⟨e, he⟩
  subst u
  exact leftPatch_dualImageF2_le_leftProjectionDualImage (G := G) (r := r) e

/-- Every observed left dual image lies in the span of the projection-dual atlas at that vertex. -/
theorem leftObsDualImage_le_leftProjectionDualSpan
    (u : G.U) (p : LeftObservationPatch (G := G) (r := r) u) :
    (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ≤
      leftProjectionDualSpan G u := by
  exact le_trans
    (leftObsDualImage_le_leftProjectionDualImage (G := G) (r := r) u p)
    (leftProjectionDualImage_le_span G u p.1.k)

namespace LeftInterStagedSampler

/-- Decoded assignments on the actual left pullback observations at one vertex. -/
abbrev LeftPullbackObservationAssignment (u : G.U) :=
  LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r

/-- Inter-pair agreement mass for a staged left sampler and one decoded left observation fiber. -/
def interAgreement {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass S.keyWeight
    (fun key => leftInterPairAgree decoded (S.toInterPair key))

theorem interAgreement_nonneg {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u) :
    0 ≤ S.interAgreement decoded := by
  exact CompatibleEdgeMass.weightedMass_nonneg S.keyWeight
    (fun key => leftInterPairAgree decoded (S.toInterPair key))

theorem interAgreement_le_one {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u) :
    S.interAgreement decoded ≤ 1 := by
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total S.keyWeight
      (fun key => leftInterPairAgree decoded (S.toInterPair key)))
    (le_of_eq S.keyWeight_sum)

/--
Exact atlas-detection property for a staged left sampler.

This is the sampler-facing exact-gluing input: if the staged agreement mass is perfect, then the
decoded local quotient values on the actual observed left patches are all induced by one ambient
left label.
-/
def ExactlyDetectsAtlasAgreement {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u) : Prop :=
  ∀ decoded : LeftPullbackObservationAssignment (G := G) (r := r) u,
    S.interAgreement decoded = 1 →
      ∃ lam : AffineLabelSpace 2 G.a,
        ∀ p : LeftObservationPatch (G := G) (r := r) u,
          p.1.leftPatch.eval lam = decoded p

/--
Support-level exact atlas detection.  This is the non-probabilistic form that an actual atlas
gluing theorem should prove from the staged sampler support.
-/
def SupportDetectsAtlasAgreement {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u) : Prop :=
  ∀ decoded : LeftPullbackObservationAssignment (G := G) (r := r) u,
    (∀ key : S.Key, 0 < S.keyWeight key →
      leftInterPairAgree decoded (S.toInterPair key)) →
      ∃ lam : AffineLabelSpace 2 G.a,
        ∀ p : LeftObservationPatch (G := G) (r := r) u,
          p.1.leftPatch.eval lam = decoded p

/--
If staged inter agreement has mass one, every positive-weight staged key is an agreeing key.
-/
theorem support_agreement_of_interAgreement_eq_one {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u)
    (hagreeMass : S.interAgreement decoded = 1) :
    ∀ key : S.Key, 0 < S.keyWeight key →
      leftInterPairAgree decoded (S.toInterPair key) := by
  classical
  have hpartition :=
    CompatibleEdgeMass.weightedMass_add_compl S.keyWeight
      (fun key : S.Key => leftInterPairAgree decoded (S.toInterPair key))
  unfold interAgreement at hagreeMass
  rw [hagreeMass, S.keyWeight_sum] at hpartition
  have hcompl_zero :
      CompatibleEdgeMass.weightedMass S.keyWeight
        (fun key : S.Key => ¬ leftInterPairAgree decoded (S.toInterPair key)) = 0 := by
    nlinarith
  intro key hkey_pos
  by_contra hkey_bad
  have hterm_nonneg :
      ∀ x ∈ (Finset.univ : Finset S.Key),
        0 ≤ (S.keyWeight x : ℝ) *
          (if ¬ leftInterPairAgree decoded (S.toInterPair x) then (1 : ℝ) else 0) := by
    intro x _hx
    by_cases hx : ¬ leftInterPairAgree decoded (S.toInterPair x)
    · simp [hx]
    · simp [hx]
  have hkey_le_compl :
      (S.keyWeight key : ℝ) ≤
        CompatibleEdgeMass.weightedMass S.keyWeight
          (fun key : S.Key => ¬ leftInterPairAgree decoded (S.toInterPair key)) := by
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    have hsingle :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_univ key)
    simpa [hkey_bad] using hsingle
  have hkey_nonpos : (S.keyWeight key : ℝ) ≤ 0 := by
    simpa [hcompl_zero] using hkey_le_compl
  have hkey_real_pos : 0 < (S.keyWeight key : ℝ) := by
    exact_mod_cast hkey_pos
  exact (not_lt_of_ge hkey_nonpos) hkey_real_pos

/--
If every positive-weight staged key is agreeing, then staged inter agreement has mass one.
-/
theorem interAgreement_eq_one_of_support_agreement {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u)
    (hSupport : ∀ key : S.Key, 0 < S.keyWeight key →
      leftInterPairAgree decoded (S.toInterPair key)) :
    S.interAgreement decoded = 1 := by
  classical
  have hbad_zero :
      ∀ key : S.Key,
        ¬ leftInterPairAgree decoded (S.toInterPair key) →
          (S.keyWeight key : ℝ) = 0 := by
    intro key hbad
    have hnot_pos : ¬ 0 < S.keyWeight key := fun hpos => hbad (hSupport key hpos)
    have hnonpos : S.keyWeight key ≤ 0 := le_of_not_gt hnot_pos
    have hzero : S.keyWeight key = 0 := le_antisymm hnonpos zero_le
    simp [hzero]
  have hcompl_zero :
      CompatibleEdgeMass.weightedMass S.keyWeight
        (fun key : S.Key => ¬ leftInterPairAgree decoded (S.toInterPair key)) = 0 := by
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    apply Finset.sum_eq_zero
    intro key _hkey
    by_cases hbad : ¬ leftInterPairAgree decoded (S.toInterPair key)
    · simp [hbad, hbad_zero key hbad]
    · simp [hbad]
  have hpartition :=
    CompatibleEdgeMass.weightedMass_add_compl S.keyWeight
      (fun key : S.Key => leftInterPairAgree decoded (S.toInterPair key))
  unfold interAgreement
  rw [hcompl_zero, S.keyWeight_sum] at hpartition
  nlinarith

/-- Perfect staged agreement is equivalent to agreement on the positive-weight support. -/
theorem interAgreement_eq_one_iff_support_agreement {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u) :
    S.interAgreement decoded = 1 ↔
      ∀ key : S.Key, 0 < S.keyWeight key →
        leftInterPairAgree decoded (S.toInterPair key) := by
  constructor
  · exact S.support_agreement_of_interAgreement_eq_one decoded
  · exact S.interAgreement_eq_one_of_support_agreement decoded

/-- A support-level exact detector implies the probability-mass exact detector. -/
theorem exactlyDetectsAtlasAgreement_of_supportDetects {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (hSupport : S.SupportDetectsAtlasAgreement) :
    S.ExactlyDetectsAtlasAgreement := by
  intro decoded hagreeMass
  exact hSupport decoded
    (S.support_agreement_of_interAgreement_eq_one decoded hagreeMass)

end LeftInterStagedSampler

/-- Miss mass of one ambient label against the actual left pullback observations at `u`. -/
def leftPullbackMissMass
    (u : G.U)
    (decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u)
    (lam : AffineLabelSpace 2 G.a) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass
    (fun p : LeftObservationPatch (G := G) (r := r) u => uniformObservationWeight p)
    (fun p => p.1.leftPatch.eval lam ≠ decoded p)

theorem leftPullbackMissMass_eq_leftVertexObservation_missedMass
    (u : G.U)
    (decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u)
    (consistencyValue : ℝ)
    (lam : AffineLabelSpace 2 G.a) :
    leftPullbackMissMass (G := G) (r := r) u decoded lam =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).missedMassBy ({lam} : Finset (AffineLabelSpace 2 G.a)) := by
  classical
  let Obs := leftVertexObservation (G := G) (r := r) u decoded consistencyValue
  rw [Obs.missedMass_singleton_eq lam]
  unfold leftPullbackMissMass Obs leftVertexObservation
  rfl

section FiniteRobust

variable {X Y : Type*} [Fintype Y] [Nonempty Y]

/-- Minimum miss value over a finite witness type. -/
def finiteBestMiss (Miss : X → Y → ℝ) (x : X) : ℝ :=
  (Finset.univ.image (Miss x)).min' (by
    rcases (inferInstance : Nonempty Y) with ⟨y⟩
    exact ⟨Miss x y, by simp⟩)

theorem finiteBestMiss_exists (Miss : X → Y → ℝ) (x : X) :
    ∃ y : Y, Miss x y = finiteBestMiss Miss x := by
  classical
  have hmem :
      finiteBestMiss Miss x ∈ Finset.univ.image (Miss x) := by
    unfold finiteBestMiss
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨y, _hy, hvalue⟩
  exact ⟨y, hvalue⟩

theorem finiteBestMiss_le (Miss : X → Y → ℝ) (x : X) (y : Y) :
    finiteBestMiss Miss x ≤ Miss x y := by
  classical
  unfold finiteBestMiss
  exact Finset.min'_le _ _ (by simp)

theorem finiteBestMiss_nonneg
    (Miss : X → Y → ℝ) (hMiss_nonneg : ∀ x y, 0 ≤ Miss x y) (x : X) :
    0 ≤ finiteBestMiss Miss x := by
  rcases finiteBestMiss_exists Miss x with ⟨y, hy⟩
  rw [← hy]
  exact hMiss_nonneg x y

theorem finiteBestMiss_le_one
    (Miss : X → Y → ℝ) (hMiss_le : ∀ x y, Miss x y ≤ 1) (x : X) :
    finiteBestMiss Miss x ≤ 1 := by
  rcases finiteBestMiss_exists Miss x with ⟨y, hy⟩
  rw [← hy]
  exact hMiss_le x y

theorem finiteBestMiss_eq_zero_of_exists_zero
    (Miss : X → Y → ℝ)
    (hMiss_nonneg : ∀ x y, 0 ≤ Miss x y)
    {x : X} (hzero : ∃ y : Y, Miss x y = 0) :
    finiteBestMiss Miss x = 0 := by
  rcases hzero with ⟨y, hy⟩
  have hle : finiteBestMiss Miss x ≤ 0 := by
    simpa [hy] using finiteBestMiss_le Miss x y
  have hnonneg : 0 ≤ finiteBestMiss Miss x :=
    finiteBestMiss_nonneg Miss hMiss_nonneg x
  exact le_antisymm hle hnonneg

theorem finiteRobust_mul_of_ratio_le {miss agr C : ℝ}
    (hden : 0 < 1 - agr)
    (hratio : miss / (1 - agr) ≤ C) :
    miss ≤ C * (1 - agr) := by
  have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hden)
  rw [div_mul_cancel₀ miss (ne_of_gt hden)] at hmul
  exact hmul

variable [Fintype X]

/--
Finite robustification of an exact theorem.  The constant is the finite sum of the bad-case
ratios, so no compactness or limiting argument is involved.
-/
theorem finiteRobust_of_exact
    (Agr Miss : X → ℝ)
    (hAgr_le : ∀ x, Agr x ≤ 1)
    (hMiss_nonneg : ∀ x, 0 ≤ Miss x)
    (hexact : ∀ x, Agr x = 1 → Miss x = 0) :
    ∃ C : ℝ,
      0 ≤ C ∧ ∀ x, Miss x ≤ C * (1 - Agr x) := by
  classical
  let ratio : X → ℝ := fun x =>
    if Miss x = 0 then 0 else Miss x / (1 - Agr x)
  have hratio_nonneg : ∀ x, 0 ≤ ratio x := by
    intro x
    by_cases hmiss0 : Miss x = 0
    · simp [ratio, hmiss0]
    · have hAgr_ne : Agr x ≠ 1 := by
        intro hAgr
        exact hmiss0 (hexact x hAgr)
      have hAgr_lt : Agr x < 1 := lt_of_le_of_ne (hAgr_le x) hAgr_ne
      have hden : 0 < 1 - Agr x := sub_pos.mpr hAgr_lt
      simp [ratio, hmiss0, div_nonneg (hMiss_nonneg x) (le_of_lt hden)]
  refine ⟨∑ x : X, ratio x, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun x _ => hratio_nonneg x)
  · intro x
    by_cases hmiss0 : Miss x = 0
    · rw [hmiss0]
      exact mul_nonneg
        (Finset.sum_nonneg (fun y _ => hratio_nonneg y))
        (sub_nonneg.mpr (hAgr_le x))
    · have hAgr_ne : Agr x ≠ 1 := by
        intro hAgr
        exact hmiss0 (hexact x hAgr)
      have hAgr_lt : Agr x < 1 := lt_of_le_of_ne (hAgr_le x) hAgr_ne
      have hden : 0 < 1 - Agr x := sub_pos.mpr hAgr_lt
      have hratio_le_sum : ratio x ≤ ∑ y : X, ratio y :=
        Finset.single_le_sum (fun y _ => hratio_nonneg y) (Finset.mem_univ x)
      have hratio_eq : ratio x = Miss x / (1 - Agr x) := by
        simp [ratio, hmiss0]
      exact finiteRobust_mul_of_ratio_le hden (by simpa [hratio_eq] using hratio_le_sum)

/--
Finite robustification with an explicit witness.  If perfect agreement always has some zero-miss
witness, then uniformly over the finite assignment space there is a constant and every assignment
has a witness with miss bounded by the agreement deficit.
-/
theorem finiteRobustExists_of_exact
    (Agr : X → ℝ) (Miss : X → Y → ℝ)
    (hAgr_le : ∀ x, Agr x ≤ 1)
    (hMiss_nonneg : ∀ x y, 0 ≤ Miss x y)
    (hexact : ∀ x, Agr x = 1 → ∃ y, Miss x y = 0) :
    ∃ C : ℝ,
      0 ≤ C ∧ ∀ x, ∃ y : Y, Miss x y ≤ C * (1 - Agr x) := by
  classical
  rcases finiteRobust_of_exact
      Agr (fun x => finiteBestMiss Miss x)
      hAgr_le
      (finiteBestMiss_nonneg Miss hMiss_nonneg)
      (fun x hAgr =>
        finiteBestMiss_eq_zero_of_exists_zero Miss hMiss_nonneg (hexact x hAgr)) with
    ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro x
  rcases finiteBestMiss_exists Miss x with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  rw [hy]
  exact hC x

end FiniteRobust

/--
Robust decoding from exact left pullback-atlas detection at one vertex.

The conclusion is stated for the actual left vertex observation distribution.  No uniformity over
the full left Grassmannian is assumed.
-/
theorem leftPullbackAtlas_robustDecode
    (u : G.U)
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (hDetect : S.ExactlyDetectsAtlasAgreement)
    [Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    ∃ CLeft_u : ℝ,
      0 ≤ CLeft_u ∧
      ∀ decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u,
        ∃ lam : AffineLabelSpace 2 G.a,
          leftPullbackMissMass (G := G) (r := r) u decoded lam ≤
            CLeft_u * (1 - S.interAgreement decoded) := by
  classical
  let Agr :
      LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u → ℝ :=
    fun decoded => S.interAgreement decoded
  let Miss :
      LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u →
        AffineLabelSpace 2 G.a → ℝ :=
    fun decoded lam => leftPullbackMissMass (G := G) (r := r) u decoded lam
  have hAgr_le : ∀ decoded, Agr decoded ≤ 1 := by
    intro decoded
    exact S.interAgreement_le_one decoded
  have hMiss_nonneg : ∀ decoded lam, 0 ≤ Miss decoded lam := by
    intro decoded lam
    unfold Miss leftPullbackMissMass
    exact CompatibleEdgeMass.weightedMass_nonneg
      (fun p : LeftObservationPatch (G := G) (r := r) u => uniformObservationWeight p)
      (fun p => p.1.leftPatch.eval lam ≠ decoded p)
  have hexact :
      ∀ decoded, Agr decoded = 1 → ∃ lam, Miss decoded lam = 0 := by
    intro decoded hagree
    rcases hDetect decoded hagree with ⟨lam, hlam⟩
    refine ⟨lam, ?_⟩
    unfold Miss leftPullbackMissMass
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
    apply Finset.sum_eq_zero
    intro p _hp
    have hhit : p.1.leftPatch.eval lam = decoded p := hlam p
    simp [hhit]
  rcases finiteRobustExists_of_exact Agr Miss hAgr_le hMiss_nonneg hexact with
    ⟨CLeft_u, hC_nonneg, hC⟩
  refine ⟨CLeft_u, hC_nonneg, ?_⟩
  intro decoded
  exact hC decoded

/-- Robust decoding restated in the existing `leftVertexObservation.missedMassBy` language. -/
theorem leftPullbackAtlas_robustDecode_observation
    (u : G.U)
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (hDetect : S.ExactlyDetectsAtlasAgreement)
    [Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    ∃ CLeft_u : ℝ,
      0 ≤ CLeft_u ∧
      ∀ decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u,
        ∃ lam : AffineLabelSpace 2 G.a,
          (leftVertexObservation (G := G) (r := r) u decoded (S.interAgreement decoded)
            ).missedMassBy ({lam} : Finset (AffineLabelSpace 2 G.a))
            ≤ CLeft_u * (1 - S.interAgreement decoded) := by
  rcases leftPullbackAtlas_robustDecode
      (G := G) (r := r) u S hDetect with
    ⟨CLeft_u, hC_nonneg, hC⟩
  refine ⟨CLeft_u, hC_nonneg, ?_⟩
  intro decoded
  rcases hC decoded with ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  rw [← leftPullbackMissMass_eq_leftVertexObservation_missedMass
    (G := G) (r := r) u decoded (S.interAgreement decoded) lam]
  exact hmiss

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
