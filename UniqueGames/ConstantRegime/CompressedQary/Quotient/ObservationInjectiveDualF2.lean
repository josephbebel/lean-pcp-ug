import UniqueGames.ConstantRegime.CompressedQary.Quotient.ObservationDualF2

/-!
# Injective binary quotient observation systems

This file adds the representative-free/injective quotient-observation layer.
The underlying patch-level theorem is already in
`QuotientPatchDualF2`; here we package observation systems whose
patches are faithfully indexed by their binary dual image.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_injectiveQuotientObservation : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_injectiveQuotientObservation : NeZero 2 :=
  ⟨by decide⟩

/--
Binary quotient observations whose quotient patches have distinct dual images.  The injectivity
hypothesis makes the dual-image Grassmann patch a faithful representative of the observation
patch.
-/
structure InjectiveQuotientObservationSystem (dim r : ℕ) where
  Patch : Type
  fintypePatch : Fintype Patch
  patch : Patch → QuotientPatch 2 dim r
  value : Patch → SmallLabelSpace 2 r
  dualImage_injective : Function.Injective (fun P => (patch P).dualImageF2)

namespace InjectiveQuotientObservationSystem
open Boolean

attribute [instance] fintypePatch

variable {dim r : ℕ} (Obs : InjectiveQuotientObservationSystem dim r)

/-- The dual-image Grassmann patch attached to an observation patch. -/
def dualImage (P : Obs.Patch) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 dim)) r :=
  (Obs.patch P).dualImageF2

/-- The Grassmann functional represented by an observation patch and its decoded value. -/
def observationFunctional (P : Obs.Patch) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 dim)) (Obs.dualImage P) :=
  (Obs.patch P).observationFunctionalF2 (Obs.value P)

/-- Patches are equal exactly when their dual images are equal. -/
theorem dualImage_eq_iff_eq (P Q : Obs.Patch) :
    Obs.dualImage P = Obs.dualImage Q ↔ P = Q := by
  constructor
  · intro h
    exact Obs.dualImage_injective h
  · intro h
    rw [h]

/-- The dual-image map embeds the patch type into the Grassmann patch space. -/
def dualImageEmbedding :
    Obs.Patch ↪
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 dim)) r where
  toFun := Obs.dualImage
  inj' := fun P Q h => (Obs.dualImage_eq_iff_eq P Q).1 h

/--
System-level quotient evaluation equivalence: a global label hits this observation patch iff the
corresponding local Grassmann functional is the restriction of the global evaluation functional
to the patch's dual image.
-/
theorem eval_iff_observationFunctional_eq_globalRestrict
    (P : Obs.Patch) (lam : AffineLabelSpace 2 dim) :
    (Obs.patch P).eval lam = Obs.value P ↔
      Obs.observationFunctional P =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam) (Obs.dualImage P) := by
  exact (Obs.patch P).eval_iff_observationFunctionalF2_eq_globalRestrict
    (Obs.value P) lam

end InjectiveQuotientObservationSystem

end

end UniqueGames.ConstantRegime
