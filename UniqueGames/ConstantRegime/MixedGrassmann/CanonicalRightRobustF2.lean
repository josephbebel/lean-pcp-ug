import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightPatchOffDiagRobustF2

/-!
# Canonical right off-diagonal robust input

This file packages the completed right quotient-patch off-diagonal sampler into the staged
decoded-split interface.  The theorem below constructs the canonical incoming-incidence
off-diagonal staged samplers and returns the robust-decoding input required by the staged split.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_canonicalRightRobust : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_canonicalRightRobust : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ}

/-- Right-side dual space used by the canonical robust sampler layer. -/
abbrev RightRobustDual (G : AffineProjectionOuter 2 D) :=
  Module.Dual F2 (AffineLabelSpace 2 G.b)

/-- Grassmann subspaces of the right-side dual space. -/
abbrev RightRobustGrass (G : AffineProjectionOuter 2 D) (j : ℕ) :=
  GrassmannAgreement.GrassmannSubspace F2 (RightRobustDual G) j

/-- Grassmann functionals on a right-side dual subspace. -/
abbrev RightRobustFunctional {G : AffineProjectionOuter 2 D} {j : ℕ}
    (S : RightRobustGrass G j) :=
  GrassmannAgreement.GrassmannFunctional F2 (RightRobustDual G) S

/-- Right-side patch-over fibers used by the off-diagonal comparison theorem. -/
abbrev RightRobustPatchOver (G : AffineProjectionOuter 2 D) {j k : ℕ}
    (S : RightRobustGrass G j) :=
  GrassmannAgreement.GrassmannPatchOver F2 (RightRobustDual G) (r := j) (k := k) S

/-- Right-side face-under fibers used by the off-diagonal sampler. -/
abbrev RightRobustFaceUnder (G : AffineProjectionOuter 2 D) {j k : ℕ}
    (W : RightRobustGrass G k) :=
  GrassmannAgreement.GrassmannFaceUnder F2 (RightRobustDual G) (r := j) W

/--
Typeclass data needed to instantiate the canonical right off-diagonal staged sampler and compare
its representative agreement with ordinary Grassmann pair agreement.

Keeping this as a structure makes downstream theorem headers small enough to elaborate reliably;
the fields are still the same concrete finite/nonempty hypotheses used by the lower-level right
off-diagonal files.
-/
structure RightCanonicalOffDiagGeometry (G : AffineProjectionOuter 2 D) (r : ℕ) where
  dualFintype : Fintype (RightRobustDual G)
  dualDecidableEq : DecidableEq (RightRobustDual G)
  dualFunctionalDecidableEq : DecidableEq (RightRobustDual G →ₗ[F2] F2)
  grassRNonempty : Nonempty (RightRobustGrass G r)
  grassLowerFintype : Fintype (RightRobustGrass G (Nat.succ r - 2))
  grassLowerNonempty : Nonempty (RightRobustGrass G (Nat.succ r - 2))
  grassSuccFintype : Fintype (RightRobustGrass G (Nat.succ r))
  grassSuccNonempty : Nonempty (RightRobustGrass G (Nat.succ r))
  functionalDecidableEq : ∀ j (S : RightRobustGrass G j), DecidableEq (RightRobustFunctional S)
  patchOverSuccFintype :
    ∀ S : RightRobustGrass G r,
      Fintype (RightRobustPatchOver G (j := r) (k := Nat.succ r) S)
  patchOverSuccNonempty :
    ∀ S : RightRobustGrass G r,
      Nonempty (RightRobustPatchOver G (j := r) (k := Nat.succ r) S)
  patchOverLowerFintype :
    ∀ S : RightRobustGrass G (Nat.succ r - 2),
      Fintype (RightRobustPatchOver G
        (j := Nat.succ r - 2) (k := Nat.succ r - 1) S)
  patchOverLowerCardGt :
    ∀ S : RightRobustGrass G (Nat.succ r - 2),
      1 <
        @Fintype.card
          (RightRobustPatchOver G
            (j := Nat.succ r - 2) (k := Nat.succ r - 1) S)
          (patchOverLowerFintype S)
  faceUnderSuccFintype :
    ∀ W : RightRobustGrass G (Nat.succ r),
      Fintype (RightRobustFaceUnder G (j := Nat.succ r - 1) W)
  faceUnderSuccDecidableEq :
    ∀ W : RightRobustGrass G (Nat.succ r),
      DecidableEq (RightRobustFaceUnder G (j := Nat.succ r - 1) W)
  offDiagBaseFintype : Fintype (RightQuotientPatchOffDiagBase G.b r)
  offDiagBaseNonempty : Nonempty (RightQuotientPatchOffDiagBase G.b r)
  incomingNonempty : ∀ v : G.V, Nonempty (RightIncomingIncidence (G := G) v)
  observationNonempty : ∀ v : G.V, Nonempty (RightObservationPatch (G := G) (r := r) v)
  vertexKeyFintype :
    ∀ v : G.V, Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)
  vertexKeyNonempty :
    ∀ v : G.V, Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v)

/-- Representative-dependent decidability needed by the right robust decoder. -/
structure RightCanonicalOffDiagDecidability
    (G : AffineProjectionOuter 2 D) (r : ℕ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r) where
  patchExplained :
    ∀ v (ell : RightRobustDual G →ₗ[F2] F2),
      DecidablePred
        (GrassmannAgreement.grassmannPatchExplainedByList (rightRep v)
          ({ell} : Finset (RightRobustDual G →ₗ[F2] F2)))
  lowerOffDiag :
    ∀ v : G.V,
      DecidablePred
        (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
          (V := RightRobustDual G) (k := Nat.succ r) (rightRep v))
  offDiag :
    ∀ v : G.V,
      DecidablePred
        (GrassmannAgreement.grassmannOffDiagFaceConsistent
          (V := RightRobustDual G) (k := Nat.succ r) (rightRep v))

/--
Geometry-indexed version of the canonical stage-agreement bound.

The right off-diagonal comparison theorem is proved using the finite Grassmann and patch
instances carried by `RightCanonicalOffDiagGeometry`.  Exposing the same instances here prevents
downstream comparison proofs from getting stuck on representation-independent `Fintype.card`
normalization.
-/
def RightCanonicalStageAgreementBoundOfGeometry
    {G : AffineProjectionOuter 2 D} {r : ℕ}
    (geom : RightCanonicalOffDiagGeometry G r)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (rightStage : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v) : Prop :=
  letI : Fintype (RightRobustGrass G (Nat.succ r - 2)) := geom.grassLowerFintype
  letI :
      ∀ j (S : RightRobustGrass G j), DecidableEq (RightRobustFunctional S) :=
    geom.functionalDecidableEq
  letI :
      ∀ S : RightRobustGrass G (Nat.succ r - 2),
        Fintype (RightRobustPatchOver G
          (j := Nat.succ r - 2) (k := Nat.succ r - 1) S) :=
    geom.patchOverLowerFintype
  ∀ v : G.V,
    (rightRepresentativePairSamplerOfStagedInter
      (G := G) (r := r) v rightDecoded rightVertexConsistency
      (rightRep v) (rightStage v)).representativePairAgreement ≤
      GrassmannAgreement.grassmannPairAgreement F2
        (RightRobustDual G) (r := Nat.succ r - 2) (k := Nat.succ r - 1)
        (rightRep v)

/-- A staged sampler family together with the right canonical agreement comparison. -/
structure RightCanonicalStageAgreementPackage
    {G : AffineProjectionOuter 2 D} {r : ℕ}
    (geom : RightCanonicalOffDiagGeometry G r)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r) where
  rightStage : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v
  bound :
    RightCanonicalStageAgreementBoundOfGeometry
      geom rightDecoded rightVertexConsistency rightRep rightStage

/-- Bundled inputs for the canonical right robust endpoint. -/
structure RightCanonicalRobustInput (G : AffineProjectionOuter 2 D) (r : ℕ) where
  geom : RightCanonicalOffDiagGeometry G r
  hr : 2 ≤ r
  hdim : r ≤ Module.finrank F2 (RightRobustDual G)
  rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r
  rightVertexConsistency : G.V → ℝ
  rightRep : G.V → QuotientObservationDualRepresentative G.b r
  dec : RightCanonicalOffDiagDecidability G r rightRep
  Bpair : Pairing (RightRobustDual G)
  hBpair : Bpair.flip.Nondegenerate
  rightξ : G.V → ℝ
  rightζ : G.V → ℝ

namespace RightCanonicalOffDiagGeometry

variable {G : AffineProjectionOuter 2 D}

/-- Construct the canonical right staged sampler from bundled off-diagonal geometry. -/
def rightStage
    (geom : RightCanonicalOffDiagGeometry G r) (hr : 1 ≤ r) :
    ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v := by
  classical
  letI : Nonempty (RightRobustGrass G r) := geom.grassRNonempty
  letI : Fintype (RightRobustGrass G (Nat.succ r)) := geom.grassSuccFintype
  letI : Nonempty (RightRobustGrass G (Nat.succ r)) := geom.grassSuccNonempty
  letI :
      ∀ S : RightRobustGrass G r,
        Fintype (RightRobustPatchOver G (j := r) (k := Nat.succ r) S) :=
    geom.patchOverSuccFintype
  letI :
      ∀ S : RightRobustGrass G r,
        Nonempty (RightRobustPatchOver G (j := r) (k := Nat.succ r) S) :=
    geom.patchOverSuccNonempty
  letI :
      ∀ W : RightRobustGrass G (Nat.succ r),
        Fintype (RightRobustFaceUnder G (j := Nat.succ r - 1) W) :=
    geom.faceUnderSuccFintype
  letI :
      ∀ W : RightRobustGrass G (Nat.succ r),
        DecidableEq (RightRobustFaceUnder G (j := Nat.succ r - 1) W) :=
    geom.faceUnderSuccDecidableEq
  letI : ∀ v : G.V, Nonempty (RightIncomingIncidence (G := G) v) :=
    geom.incomingNonempty
  letI :
      ∀ v : G.V, Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :=
    geom.vertexKeyFintype
  letI :
      ∀ v : G.V, Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :=
    geom.vertexKeyNonempty
  exact fun v =>
    RightVertexQuotientPatchOffDiagKey.toRightInterStagedSampler
      (G := G) (r := r) v hr

/--
Build canonical right staged samplers together with their representative-agreement bound.

The proof uses the existential comparison from
`LongCodeVerifierCompressedQaryRightQuotientPatchOffDiagRobustF2`, avoiding a theorem statement
that exposes the fully expanded canonical staged sampler term.
-/
theorem exists_stageAgreementBound
    (geom : RightCanonicalOffDiagGeometry G r)
    (hr : 1 ≤ r)
    (rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r)
    (rightVertexConsistency : G.V → ℝ)
    (rightRep : G.V → QuotientObservationDualRepresentative G.b r)
    (dec : RightCanonicalOffDiagDecidability G r rightRep) :
    ∃ rightStage : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v,
      RightCanonicalStageAgreementBoundOfGeometry
        geom rightDecoded rightVertexConsistency rightRep rightStage := by
  classical
  let : Fintype (RightRobustDual G) := geom.dualFintype
  let : DecidableEq (RightRobustDual G) := geom.dualDecidableEq
  let : DecidableEq (RightRobustDual G →ₗ[F2] F2) := geom.dualFunctionalDecidableEq
  let : Nonempty (RightRobustGrass G r) := geom.grassRNonempty
  let : Fintype (RightRobustGrass G (Nat.succ r - 2)) := geom.grassLowerFintype
  let : Nonempty (RightRobustGrass G (Nat.succ r - 2)) := geom.grassLowerNonempty
  let : Fintype (RightRobustGrass G (Nat.succ r)) := geom.grassSuccFintype
  let : Nonempty (RightRobustGrass G (Nat.succ r)) := geom.grassSuccNonempty
  let :
      ∀ j (S : RightRobustGrass G j), DecidableEq (RightRobustFunctional S) :=
    geom.functionalDecidableEq
  let :
      ∀ S : RightRobustGrass G r,
        Fintype (RightRobustPatchOver G (j := r) (k := Nat.succ r) S) :=
    geom.patchOverSuccFintype
  let :
      ∀ S : RightRobustGrass G r,
        Nonempty (RightRobustPatchOver G (j := r) (k := Nat.succ r) S) :=
    geom.patchOverSuccNonempty
  let :
      ∀ S : RightRobustGrass G (Nat.succ r - 2),
        Fintype (RightRobustPatchOver G
          (j := Nat.succ r - 2) (k := Nat.succ r - 1) S) :=
    geom.patchOverLowerFintype
  let :
      ∀ W : RightRobustGrass G (Nat.succ r),
        Fintype (RightRobustFaceUnder G (j := Nat.succ r - 1) W) :=
    geom.faceUnderSuccFintype
  let :
      ∀ W : RightRobustGrass G (Nat.succ r),
        DecidableEq (RightRobustFaceUnder G (j := Nat.succ r - 1) W) :=
    geom.faceUnderSuccDecidableEq
  let : Fintype (RightQuotientPatchOffDiagBase G.b r) := geom.offDiagBaseFintype
  let : Nonempty (RightQuotientPatchOffDiagBase G.b r) := geom.offDiagBaseNonempty
  let : ∀ v : G.V, Nonempty (RightIncomingIncidence (G := G) v) :=
    geom.incomingNonempty
  let :
      ∀ v : G.V, Fintype (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :=
    geom.vertexKeyFintype
  let :
      ∀ v : G.V, Nonempty (RightVertexQuotientPatchOffDiagKey (G := G) (r := r) v) :=
    geom.vertexKeyNonempty
  let :
      ∀ v : G.V,
        DecidablePred
          (GrassmannAgreement.grassmannLowerOffDiagFaceConsistent
            (V := RightRobustDual G) (k := Nat.succ r) (rightRep v)) :=
    dec.lowerOffDiag
  let :
      ∀ v : G.V,
        DecidablePred
          (GrassmannAgreement.grassmannOffDiagFaceConsistent
            (V := RightRobustDual G) (k := Nat.succ r) (rightRep v)) :=
    dec.offDiag
  have hlocal :
      ∀ v : G.V,
        ∃ stage : RightInterStagedSampler (G := G) (r := r) v,
          (rightRepresentativePairSamplerOfStagedInter
            (G := G) (r := r) v rightDecoded rightVertexConsistency (rightRep v) stage
            ).representativePairAgreement ≤
            GrassmannAgreement.grassmannPairAgreement F2
              (RightRobustDual G) (r := Nat.succ r - 2) (k := Nat.succ r - 1)
              (rightRep v) := by
    intro v
    exact
      exists_rightInterStagedSampler_representativePairAgreement_le_grassmannPairAgreement
        (G := G) (r := r) (v := v) hr
        rightDecoded rightVertexConsistency (rightRep v) geom.patchOverLowerCardGt
  choose rightStage hstage using hlocal
  exact ⟨rightStage, by
    intro v
    exact hstage v⟩

/-- Choose the canonical right staged sampler family from bundled robust input. -/
def robustStage
    (input : RightCanonicalRobustInput G r) :
    ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v :=
  Classical.choose
    (input.geom.exists_stageAgreementBound (Nat.le_trans (by norm_num) input.hr)
      input.rightDecoded input.rightVertexConsistency input.rightRep input.dec)

/-- The canonical right staged sampler satisfies the off-diagonal agreement comparison. -/
theorem robustStageAgreementBound
    (input : RightCanonicalRobustInput G r) :
    RightCanonicalStageAgreementBoundOfGeometry input.geom
      input.rightDecoded input.rightVertexConsistency input.rightRep
      (robustStage (G := G) (r := r) input) :=
  Classical.choose_spec
    (input.geom.exists_stageAgreementBound (Nat.le_trans (by norm_num) input.hr)
      input.rightDecoded input.rightVertexConsistency input.rightRep input.dec)

end RightCanonicalOffDiagGeometry

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
