import UniqueGames.ConstantRegime.CompressedQary.Quotient.ObservationDualF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseRobustStitchingF2
import UniqueGames.ConstantRegime.MixedGrassmann.WeightedF2

/-!
# Weighted representative aggregation for binary quotient observations

This file formalizes the many-to-one dual-image aggregation step.  The actual
quotient sampler is not dual-image-bijective: several concrete affine quotient
patches can induce the same dual Grassmann patch.  The theorem
below therefore works with a representative Grassmann functional on each dual image and charges
one extra same-fiber coherence error.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_quotientRepresentativeAggregation : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_quotientRepresentativeAggregation : NeZero 2 :=
  ⟨by decide⟩

namespace CompatibleEdgeMass

/-- Weighted mass of a predicate and its complement partitions the total weight. -/
theorem weightedMass_add_compl
    {E : Type*} [Fintype E] (w : E → NNReal)
    (P : E → Prop) [DecidablePred P] :
    weightedMass w P + weightedMass w (fun e => ¬ P e) =
      ∑ e : E, (w e : ℝ) := by
  classical
  unfold weightedMass weightedValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hP : P e <;> simp [hP]

/-- Three-class union bound for weighted finite masses. -/
theorem weightedMass_le_add_three_of_subset_union
    {E : Type*} [Fintype E] (w : E → NNReal)
    (A B C D : E → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (hcover : ∀ e, A e → B e ∨ C e ∨ D e) :
    weightedMass w A ≤ weightedMass w B + weightedMass w C + weightedMass w D := by
  classical
  have hcover4 : ∀ e, A e → B e ∨ C e ∨ D e ∨ False := by
    intro e hA
    rcases hcover e hA with hB | hC | hD
    · exact Or.inl hB
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr (Or.inl hD))
  have hmass :=
    weightedMass_le_add_four_of_subset_union
      w A B C D (fun _ : E => False) hcover4
  have hfalse : weightedMass w (fun _ : E => False) = 0 := by
    unfold weightedMass weightedValue
    simp
  nlinarith

end CompatibleEdgeMass

/--
For one weighted fiber, pair agreement among two independent fiber samples is bounded by the
weight of any plurality atom.
-/
theorem fiberPairAgreement_le_pluralityWeight
    {Label : Type*} [Fintype Label]
    (p : Label → NNReal) (plurality : Label)
    (hprob : (∑ a : Label, (p a : ℝ)) = 1)
    (hmax : ∀ a : Label, p a ≤ p plurality) :
    (∑ a : Label, (p a : ℝ) ^ 2) ≤ (p plurality : ℝ) := by
  classical
  calc
    (∑ a : Label, (p a : ℝ) ^ 2)
        ≤ ∑ a : Label, (p a : ℝ) * (p plurality : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          have ha_nonneg : 0 ≤ (p a : ℝ) := NNReal.coe_nonneg _
          have hle : (p a : ℝ) ≤ (p plurality : ℝ) := by
            exact_mod_cast hmax a
          nlinarith
    _ = (p plurality : ℝ) * ∑ a : Label, (p a : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = (p plurality : ℝ) := by
          rw [hprob]
          ring

/--
Weighted version of the fiber plurality theorem.  Averaging over dual-image fibers, the
same-fiber pair-agreement mass is at most the plurality coherence mass.
-/
theorem fiberPlurality_coherenceMass_ge_fiberPairAgreement
    {Image : Type*} [Fintype Image]
    {FiberLabel : Image → Type*} [∀ W, Fintype (FiberLabel W)]
    (imageWeight : Image → NNReal)
    (fiberProb : ∀ W, FiberLabel W → NNReal)
    (plurality : ∀ W, FiberLabel W)
    (hprob : ∀ W, (∑ a : FiberLabel W, (fiberProb W a : ℝ)) = 1)
    (hmax : ∀ W a, fiberProb W a ≤ fiberProb W (plurality W)) :
    (∑ W : Image,
        (imageWeight W : ℝ) * ∑ a : FiberLabel W, (fiberProb W a : ℝ) ^ 2)
      ≤
    ∑ W : Image, (imageWeight W : ℝ) * (fiberProb W (plurality W) : ℝ) := by
  classical
  apply Finset.sum_le_sum
  intro W _
  exact mul_le_mul_of_nonneg_left
    (fiberPairAgreement_le_pluralityWeight
      (fiberProb W) (plurality W) (hprob W) (hmax W))
    (NNReal.coe_nonneg _)

abbrev QuotientObservationDualGrassmannPatch (dim r : ℕ) :=
  GrassmannAgreement.GrassmannSubspace F2
    (Module.Dual F2 (AffineLabelSpace 2 dim)) r

abbrev QuotientObservationDualRepresentative (dim r : ℕ) :=
  ∀ W : QuotientObservationDualGrassmannPatch dim r,
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 dim)) W

namespace QuotientObservationSystem

variable {dim r : ℕ} (Obs : QuotientObservationSystem 2 dim r)

/-- A concrete observation patch agrees with the chosen representative on its dual image. -/
def RepresentativeCoherent (rep : QuotientObservationDualRepresentative dim r)
    (P : Obs.Patch) : Prop :=
  (Obs.patch P).observationFunctionalF2 (Obs.value P) =
    rep (Obs.patch P).dualImageF2

/-- Weighted mass of patches coherent with the representative family. -/
def representativeCoherenceMass (rep : QuotientObservationDualRepresentative dim r) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass Obs.weight (Obs.RepresentativeCoherent rep)

/-- Weighted mass of patches not coherent with the representative family. -/
def representativeCoherenceMiss (rep : QuotientObservationDualRepresentative dim r) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass Obs.weight
    (fun P => ¬ Obs.RepresentativeCoherent rep P)

/-- The representative on a patch's dual image is explained by a global ambient label. -/
def RepresentativeExplainedBy
    (rep : QuotientObservationDualRepresentative dim r) (lam : AffineLabelSpace 2 dim)
    (P : Obs.Patch) : Prop :=
  rep (Obs.patch P).dualImageF2 =
    GrassmannAgreement.GrassmannFunctional.globalRestrict
      (GrassmannAgreement.dualEvalLinearF2 lam) (Obs.patch P).dualImageF2

/-- Weighted mass of original patches whose representative is not explained by `lam`. -/
def representativeMissMass
    (rep : QuotientObservationDualRepresentative dim r)
    (lam : AffineLabelSpace 2 dim) : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass Obs.weight
    (fun P => ¬ Obs.RepresentativeExplainedBy rep lam P)

theorem representativeCoherenceMiss_le_of_mass_ge
    (rep : QuotientObservationDualRepresentative dim r)
    {ζ : ℝ}
    (hweight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hcoh : 1 - ζ ≤ Obs.representativeCoherenceMass rep) :
    Obs.representativeCoherenceMiss rep ≤ ζ := by
  classical
  have hpartition :=
    CompatibleEdgeMass.weightedMass_add_compl Obs.weight
      (Obs.RepresentativeCoherent rep)
  change
    Obs.representativeCoherenceMass rep + Obs.representativeCoherenceMiss rep =
      ∑ P : Obs.Patch, (Obs.weight P : ℝ) at hpartition
  nlinarith

/--
Original singleton miss is covered by representative incoherence plus representative miss.
This is the quotient-evaluation equivalence applied pointwise.
-/
theorem missedMassBy_singleton_le_coherenceMiss_add_representativeMiss
    (rep : QuotientObservationDualRepresentative dim r)
    (lam : AffineLabelSpace 2 dim) :
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
      Obs.representativeCoherenceMiss rep + Obs.representativeMissMass rep lam := by
  classical
  unfold missedMassBy representativeCoherenceMiss representativeMissMass
  apply CompatibleEdgeMass.weightedMass_le_add_of_subset_union
  intro P hmiss
  by_cases hcoh : Obs.RepresentativeCoherent rep P
  · right
    intro hexpl
    have hfun :
        (Obs.patch P).observationFunctionalF2 (Obs.value P) =
          GrassmannAgreement.GrassmannFunctional.globalRestrict
            (GrassmannAgreement.dualEvalLinearF2 lam) (Obs.patch P).dualImageF2 := by
      rw [hcoh, hexpl]
    have hhit_eval :
        (Obs.patch P).eval lam = Obs.value P :=
      ((Obs.patch P).eval_iff_observationFunctionalF2_eq_globalRestrict
        (Obs.value P) lam).2 hfun
    exact hmiss ⟨lam, by simp, hhit_eval⟩
  · exact Or.inl hcoh

end QuotientObservationSystem

/--
A weighted inter-dual-image pair sampler attached to a representative quotient observation
system.  The sampler need only expose the two endpoint patches and the pointwise implication:
coherent endpoints plus original inter agreement imply representative agreement.
-/
structure RepresentativePairSampler {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r) where
  Pair : Type
  fintypePair : Fintype Pair
  pairWeight : Pair → NNReal
  leftPatch : Pair → Obs.Patch
  rightPatch : Pair → Obs.Patch
  interAgree : Pair → Prop
  representativeAgree : Pair → Prop
  point :
    ∀ e,
      Obs.RepresentativeCoherent rep (leftPatch e) →
      Obs.RepresentativeCoherent rep (rightPatch e) →
      interAgree e →
      representativeAgree e

namespace RepresentativePairSampler

attribute [instance] fintypePair

variable {dim r : ℕ} {Obs : QuotientObservationSystem 2 dim r}
variable {rep : QuotientObservationDualRepresentative dim r}
variable (S : RepresentativePairSampler Obs rep)

def interPairAgreement : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass S.pairWeight S.interAgree

def representativePairAgreement : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass S.pairWeight S.representativeAgree

def leftCoherenceMiss : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass S.pairWeight
    (fun e => ¬ Obs.RepresentativeCoherent rep (S.leftPatch e))

def rightCoherenceMiss : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass S.pairWeight
    (fun e => ¬ Obs.RepresentativeCoherent rep (S.rightPatch e))

theorem representativePairAgreement_ge_of_interAgreement_and_coherence
    {ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hcoh : 1 - ζ ≤ Obs.representativeCoherenceMass rep) :
    1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement := by
  classical
  let RepBad : S.Pair → Prop := fun e => ¬ S.representativeAgree e
  let LeftBad : S.Pair → Prop :=
    fun e => ¬ Obs.RepresentativeCoherent rep (S.leftPatch e)
  let RightBad : S.Pair → Prop :=
    fun e => ¬ Obs.RepresentativeCoherent rep (S.rightPatch e)
  let InterBad : S.Pair → Prop := fun e => ¬ S.interAgree e
  have hcohMiss : Obs.representativeCoherenceMiss rep ≤ ζ :=
    Obs.representativeCoherenceMiss_le_of_mass_ge rep hobsWeight hcoh
  have hleftMiss : S.leftCoherenceMiss ≤ ζ := by
    rw [hmargL]
    exact hcohMiss
  have hrightMiss : S.rightCoherenceMiss ≤ ζ := by
    rw [hmargR]
    exact hcohMiss
  have hinterMiss :
      CompatibleEdgeMass.weightedMass S.pairWeight InterBad ≤ ξ := by
    have hpartition :=
      CompatibleEdgeMass.weightedMass_add_compl S.pairWeight S.interAgree
    change
      S.interPairAgreement +
          CompatibleEdgeMass.weightedMass S.pairWeight InterBad =
        ∑ e : S.Pair, (S.pairWeight e : ℝ) at hpartition
    nlinarith
  have hcover : ∀ e, RepBad e → LeftBad e ∨ RightBad e ∨ InterBad e := by
    intro e hrepBad
    by_cases hL : Obs.RepresentativeCoherent rep (S.leftPatch e)
    · by_cases hR : Obs.RepresentativeCoherent rep (S.rightPatch e)
      · by_cases hI : S.interAgree e
        · have hgood := S.point e hL hR hI
          exact False.elim (hrepBad hgood)
        · exact Or.inr (Or.inr hI)
      · exact Or.inr (Or.inl hR)
    · exact Or.inl hL
  have hrepBadMass :
      CompatibleEdgeMass.weightedMass S.pairWeight RepBad ≤ ξ + 2 * ζ := by
    have hmass :=
      CompatibleEdgeMass.weightedMass_le_add_three_of_subset_union
        S.pairWeight RepBad LeftBad RightBad InterBad hcover
    have hleft_eq :
        CompatibleEdgeMass.weightedMass S.pairWeight LeftBad = S.leftCoherenceMiss := rfl
    have hright_eq :
        CompatibleEdgeMass.weightedMass S.pairWeight RightBad = S.rightCoherenceMiss := rfl
    rw [hleft_eq, hright_eq] at hmass
    nlinarith
  have hpartitionRep :=
    CompatibleEdgeMass.weightedMass_add_compl S.pairWeight S.representativeAgree
  change
    S.representativePairAgreement +
        CompatibleEdgeMass.weightedMass S.pairWeight RepBad =
      ∑ e : S.Pair, (S.pairWeight e : ℝ) at hpartitionRep
  nlinarith

end RepresentativePairSampler

/--
Weighted representative aggregation theorem.  The robust Grassmann step is supplied as the
representative-family decoder; this theorem proves the many-to-one quotient aggregation loss
`ζ + robustGrassmannErrorF2 r (ξ + 2ζ)`.
-/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2 r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        ζ + GrassmannAgreement.robustGrassmannErrorF2 r (ξ + 2 * ζ) := by
  classical
  have hcoh : 1 - ζ ≤ Obs.representativeCoherenceMass rep :=
    le_trans hfiber hfiber_le_coh
  have hrepPair :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement :=
    S.representativePairAgreement_ge_of_interAgreement_and_coherence
      hpairWeight hobsWeight hmargL hmargR hinter hcoh
  rcases hrobust hrepPair with ⟨lam, hrepMiss⟩
  refine ⟨lam, ?_⟩
  have hcohMiss : Obs.representativeCoherenceMiss rep ≤ ζ :=
    Obs.representativeCoherenceMiss_le_of_mass_ge rep hobsWeight hcoh
  have hmissUnion :=
    Obs.missedMassBy_singleton_le_coherenceMiss_add_representativeMiss rep lam
  nlinarith

/-- Linearized form of the weighted representative aggregation bound. -/
theorem robustVertexwiseQuotientListDecode_F2_weightedRepresentative_linear
    {dim r : ℕ}
    (Obs : QuotientObservationSystem 2 dim r)
    (rep : QuotientObservationDualRepresentative dim r)
    (S : RepresentativePairSampler Obs rep)
    {fiberPairAgreement ξ ζ : ℝ}
    (hpairWeight : (∑ e : S.Pair, (S.pairWeight e : ℝ)) = 1)
    (hobsWeight : (∑ P : Obs.Patch, (Obs.weight P : ℝ)) = 1)
    (hmargL : S.leftCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hmargR : S.rightCoherenceMiss = Obs.representativeCoherenceMiss rep)
    (hfiber_le_coh : fiberPairAgreement ≤ Obs.representativeCoherenceMass rep)
    (hrobust :
      1 - (ξ + 2 * ζ) ≤ S.representativePairAgreement →
        ∃ lam : AffineLabelSpace 2 dim,
          Obs.representativeMissMass rep lam ≤
            GrassmannAgreement.robustGrassmannErrorF2 r (ξ + 2 * ζ))
    (hinter : 1 - ξ ≤ S.interPairAgreement)
    (hfiber : 1 - ζ ≤ fiberPairAgreement) :
    ∃ lam : AffineLabelSpace 2 dim,
      Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim)) ≤
        GrassmannAgreement.robustGrassmannConstantF2 r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2 r + 1) * ζ := by
  classical
  rcases robustVertexwiseQuotientListDecode_F2_weightedRepresentative
      Obs rep S hpairWeight hobsWeight hmargL hmargR hfiber_le_coh hrobust
      hinter hfiber with
    ⟨lam, hmiss⟩
  refine ⟨lam, ?_⟩
  calc
    Obs.missedMassBy ({lam} : Finset (AffineLabelSpace 2 dim))
        ≤ ζ + GrassmannAgreement.robustGrassmannErrorF2 r (ξ + 2 * ζ) := hmiss
    _ = GrassmannAgreement.robustGrassmannConstantF2 r * ξ +
          (2 * GrassmannAgreement.robustGrassmannConstantF2 r + 1) * ζ := by
        rw [GrassmannAgreement.robustGrassmannErrorF2_eq_const_mul]
        ring

end

end UniqueGames.ConstantRegime
