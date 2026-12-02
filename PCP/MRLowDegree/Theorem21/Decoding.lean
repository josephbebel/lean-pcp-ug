import Mathlib.Algebra.MvPolynomial.Monad
import PCP.MRLowDegree.Theorem21.Patching
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Represented SpacePoint decoding and the nonzero Figure-8 sampler

A reduction, in represented coordinates, from SpacePoint decoding to decoding for the nonzero
Figure-8 sampler.

Theorem 2 of Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size", is a
theorem for an oracle indexed by affine subspaces, not by raw basis representations.  A
theorem for an arbitrary oracle on triples `(z,y₁,y₂)` would be stronger and is not what the
paper states.  The represented SpacePoint decoding statement is therefore a hypothesis
(`PlowDimRepresentedSpacePointDecodingAvailable`) below; Theorem 21 itself is
`PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound`, which does not use it.

The finite lemmas below prove that this represented decoding statement implies the nonzero
Figure-8 decoding certificate `ManifoldNonzeroDecodingCertificate`: fix the nonzero parameter
`(t₀,t₁,t₂)`, change variables from the Figure-8 base point to the queried point, and
average over the fixed parameters.
-/

namespace PCP.MRLowDegree
section
open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/-- A represented SpacePoint sample `(z,y₁,y₂)`. -/
abbrev PlowDimSpacePointSample (K F : Type*) [Field K] [Field F] (m : ℕ) :=
  ManifoldAmbient F m × ManifoldDirection K m × ManifoldDirection K m

/-- A represented SpacePoint local oracle: a trivariate polynomial of total degree at most `d0`
for each sampled triple `(z,y₁,y₂)`. -/
structure PlowDimSpacePointOracle
    (K F : Type*) [Field K] [Field F] (m d0 : ℕ) where
  poly : PlowDimSpacePointSample K F m → MvPolynomial (Fin 3) F
  degree_le : ∀ sample, (poly sample).totalDegree ≤ d0

namespace PlowDimSpacePointOracle

instance : CoeFun (PlowDimSpacePointOracle K F m d0)
    (fun _ => PlowDimSpacePointSample K F m → MvPolynomial (Fin 3) F) where
  coe A := A.poly

end PlowDimSpacePointOracle

/-- The parameter `(1,0,0)`: in SpacePoint, the checked point is the first basis vector `z` of
the view. -/
def plowDimSpacePointParam : ManifoldParam F :=
  fun i => if i = 0 then 1 else 0

/-- The represented SpacePoint tester accepts a sample `(z,y₁,y₂)` when the local polynomial at
`(1,0,0)` equals `B z`. -/
def plowDimSpacePointAccepts
    (B : ManifoldAmbient F m → F)
    (A : PlowDimSpacePointOracle K F m d0)
    (sample : PlowDimSpacePointSample K F m) : Prop :=
  MvPolynomial.eval (plowDimSpacePointParam (F := F)) (A sample) = B sample.1

/--
The represented SpacePoint decoding statement: for `3 ≤ m`, every word `B` and every
represented SpacePoint oracle `A` admit a global polynomial `P` of degree `≤ d0` whose
agreement with `B` is at least the acceptance probability of `A` minus
`mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0`.

This is a strong universal claim and is not proved in the library: the paper's SpacePoint
oracle is subspace-indexed, while this represented form lets the local polynomial depend on
the sampled basis.  The lemmas below take it as a hypothesis and show what it implies for
the nonzero Figure-8 sampler.
-/
def PlowDimRepresentedSpacePointDecodingAvailable
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ) : Prop :=
  ∀ (_ : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimSpacePointOracle K F m d0),
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun sample : PlowDimSpacePointSample K F m =>
            plowDimSpacePointAccepts (K := K) (F := F) (m := m) B A sample) -
          (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P

/-- The decoding conclusion of `PlowDimRepresentedSpacePointDecodingAvailable` for given
`B` and `A`. -/
theorem plowDim_spacePoint_decoding_of_available
    (H : PlowDimRepresentedSpacePointDecodingAvailable K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimSpacePointOracle K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun sample : PlowDimSpacePointSample K F m =>
            plowDimSpacePointAccepts (K := K) (F := F) (m := m) B A sample) -
          (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P :=
  H hm3 B A

/-- A fixed nonzero Figure-8 parameter `(t₀,t₁,t₂)` with `t₀` a unit. -/
abbrev PlowDimFixedCore (F : Type*) [Field F] := Fˣ × F × F

/-- The trivariate parameter associated to a fixed nonzero Figure-8 core. -/
def plowDimFixedCoreParam (c : PlowDimFixedCore F) : ManifoldParam F :=
  fun i =>
    if i = 0 then (c.1 : F)
    else if i = 1 then c.2.1
    else c.2.2

/--
Recover the Figure-8 base point from the exposed queried point and a fixed
nonzero core.
-/
def plowDimBasePointFromQuery
    (x : ManifoldAmbient F m) (c : PlowDimFixedCore F)
    (y₁ y₂ : ManifoldDirection K m) : ManifoldAmbient F m :=
  ((c.1 : F)⁻¹) •
    (x - c.2.1 • embeddedDirection (F := F) y₁ -
      c.2.2 • embeddedDirection (F := F) y₂)

/--
The linear coordinate substitution

`u ↦ (t₀ u₀, t₁ u₀ + u₁, t₂ u₀ + u₂)`.
-/
def plowDimFixedCoreSubstitution (c : PlowDimFixedCore F) :
    Fin 3 → MvPolynomial (Fin 3) F :=
  fun i =>
    if i = 0 then MvPolynomial.C (c.1 : F) * MvPolynomial.X 0
    else if i = 1 then MvPolynomial.C c.2.1 * MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.C c.2.2 * MvPolynomial.X 0 + MvPolynomial.X 2

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimFixedCoreSubstitution_totalDegree_le_one
    (c : PlowDimFixedCore F) (i : Fin 3) :
    (plowDimFixedCoreSubstitution (F := F) c i).totalDegree ≤ 1 := by
  let x0 : MvPolynomial (Fin 3) F := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) F := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) F := MvPolynomial.X 2
  have hmul0 :
      (MvPolynomial.C (c.1 : F) * x0).totalDegree ≤ 1 := by
    calc
      (MvPolynomial.C (c.1 : F) * x0).totalDegree
          ≤ (MvPolynomial.C (c.1 : F) : MvPolynomial (Fin 3) F).totalDegree +
              x0.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp [x0]
  have hmul1 :
      (MvPolynomial.C c.2.1 * x0).totalDegree ≤ 1 := by
    calc
      (MvPolynomial.C c.2.1 * x0).totalDegree
          ≤ (MvPolynomial.C c.2.1 : MvPolynomial (Fin 3) F).totalDegree +
              x0.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp [x0]
  have hmul2 :
      (MvPolynomial.C c.2.2 * x0).totalDegree ≤ 1 := by
    calc
      (MvPolynomial.C c.2.2 * x0).totalDegree
          ≤ (MvPolynomial.C c.2.2 : MvPolynomial (Fin 3) F).totalDegree +
              x0.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp [x0]
  have h1 : x1.totalDegree ≤ 1 := by simp [x1]
  have h2 : x2.totalDegree ≤ 1 := by simp [x2]
  fin_cases i
  · simpa [plowDimFixedCoreSubstitution, x0] using hmul0
  · simpa [plowDimFixedCoreSubstitution, x0, x1] using
      (MvPolynomial.totalDegree_add
        (MvPolynomial.C c.2.1 * x0) x1).trans (max_le hmul1 h1)
  · simpa [plowDimFixedCoreSubstitution, x0, x2] using
      (MvPolynomial.totalDegree_add
        (MvPolynomial.C c.2.2 * x0) x2).trans (max_le hmul2 h2)

/-- Pull a Figure-8 local polynomial back to SpacePoint coordinates. -/
def plowDimFixedCorePullback
    (c : PlowDimFixedCore F) (P : MvPolynomial (Fin 3) F) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (plowDimFixedCoreSubstitution (F := F) c) P

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimFixedCorePullback_totalDegree_le
    (c : PlowDimFixedCore F) (P : MvPolynomial (Fin 3) F) :
    (plowDimFixedCorePullback (F := F) c P).totalDegree ≤ P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (plowDimFixedCoreSubstitution (F := F) c)
    (plowDimFixedCoreSubstitution_totalDegree_le_one (F := F) c) P

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem eval_plowDimFixedCorePullback_spacePointParam
    (c : PlowDimFixedCore F) (P : MvPolynomial (Fin 3) F) :
    MvPolynomial.eval (plowDimSpacePointParam (F := F))
        (plowDimFixedCorePullback (F := F) c P) =
      MvPolynomial.eval (plowDimFixedCoreParam (F := F) c) P := by
  change
    MvPolynomial.aeval (plowDimSpacePointParam (F := F))
        (plowDimFixedCorePullback (F := F) c P) =
      MvPolynomial.aeval (plowDimFixedCoreParam (F := F) c) P
  rw [plowDimFixedCorePullback]
  rw [MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.aeval_bind₁]
  apply congrArg (fun f : Fin 3 → F => MvPolynomial.eval f P)
  funext i
  fin_cases i <;>
    simp [plowDimFixedCoreSubstitution, plowDimSpacePointParam,
      plowDimFixedCoreParam]

/--
For fixed `(t₀,t₁,t₂)`, convert the representation-dependent Figure-8 oracle
to the SpacePoint oracle on queried-point coordinates.
-/
def plowDimSpacePointOracleOfFixedCore
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (c : PlowDimFixedCore F) :
    PlowDimSpacePointOracle K F m d0 where
  poly sample :=
    plowDimFixedCorePullback (F := F) c
      (A (plowDimBasePointFromQuery (K := K) (F := F) sample.1 c
            sample.2.1 sample.2.2,
          sample.2.1, sample.2.2))
  degree_le sample :=
    (plowDimFixedCorePullback_totalDegree_le (F := F) c
        (A (plowDimBasePointFromQuery (K := K) (F := F) sample.1 c
              sample.2.1 sample.2.2,
            sample.2.1, sample.2.2))).trans
      (A.degree_le
        (plowDimBasePointFromQuery (K := K) (F := F) sample.1 c
          sample.2.1 sample.2.2,
          sample.2.1, sample.2.2))

/-- Convert fixed-core SpacePoint samples back to nonzero Figure-8 samples. -/
def plowDimFixedCoreSpacePointToNonzero
    (sample : PlowDimFixedCore F × PlowDimSpacePointSample K F m) :
    ManifoldLDTNonzeroSample K F m :=
  (sample.1.1,
    (plowDimBasePointFromQuery (K := K) (F := F) sample.2.1 sample.1
      sample.2.2.1 sample.2.2.2,
      sample.2.2.1, sample.2.2.2, sample.1.2.1, sample.1.2.2))

/-- Extract fixed-core SpacePoint coordinates from a nonzero Figure-8 sample. -/
def plowDimNonzeroToFixedCoreSpacePoint
    (sample : ManifoldLDTNonzeroSample K F m) :
    PlowDimFixedCore F × PlowDimSpacePointSample K F m :=
  ((sample.1, sample.2.t₁, sample.2.t₂),
    (manifoldNonzeroQuery (K := K) (F := F) (m := m) sample,
      sample.2.y₁, sample.2.y₂))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimNonzeroToFixedCoreSpacePoint_toNonzero
    (sample : ManifoldLDTNonzeroSample K F m) :
    plowDimFixedCoreSpacePointToNonzero (K := K) (F := F) (m := m)
        (plowDimNonzeroToFixedCoreSpacePoint (K := K) (F := F) (m := m) sample) =
      sample := by
  cases sample with
  | mk t rest =>
    rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
    ext i <;>
      simp [plowDimNonzeroToFixedCoreSpacePoint, plowDimFixedCoreSpacePointToNonzero,
        plowDimBasePointFromQuery, manifoldNonzeroQuery, manifoldNonzeroToFull,
        manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    field_simp [t.ne_zero]
    ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimFixedCoreSpacePointToNonzero_toFixedCoreSpacePoint
    (sample : PlowDimFixedCore F × PlowDimSpacePointSample K F m) :
    plowDimNonzeroToFixedCoreSpacePoint (K := K) (F := F) (m := m)
        (plowDimFixedCoreSpacePointToNonzero (K := K) (F := F) (m := m) sample) =
      sample := by
  rcases sample with ⟨c, x, y₁, y₂⟩
  apply Prod.ext
  · cases c
    rfl
  · apply Prod.ext
    · ext i
      simp [plowDimNonzeroToFixedCoreSpacePoint, plowDimFixedCoreSpacePointToNonzero,
        plowDimBasePointFromQuery, manifoldNonzeroQuery, manifoldNonzeroToFull,
        manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      field_simp [c.1.ne_zero]
      ring
    · rfl

/-- Point-first fixed-core coordinates are equivalent to the nonzero sampler. -/
def plowDimFixedCoreSpacePointEquivNonzero :
    (PlowDimFixedCore F × PlowDimSpacePointSample K F m) ≃
      ManifoldLDTNonzeroSample K F m where
  toFun := plowDimFixedCoreSpacePointToNonzero (K := K) (F := F)
  invFun := plowDimNonzeroToFixedCoreSpacePoint (K := K) (F := F) (m := m)
  left_inv := plowDimFixedCoreSpacePointToNonzero_toFixedCoreSpacePoint
    (K := K) (F := F) (m := m)
  right_inv := plowDimNonzeroToFixedCoreSpacePoint_toNonzero
    (K := K) (F := F) (m := m)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimSpacePointAccepts_fixedCore_iff_nonzero
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (sample : PlowDimFixedCore F × PlowDimSpacePointSample K F m) :
    plowDimSpacePointAccepts (K := K) (F := F) (m := m) B
        (plowDimSpacePointOracleOfFixedCore (K := K) (F := F) (m := m) A sample.1)
        sample.2 ↔
      manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A
        (plowDimFixedCoreSpacePointToNonzero (K := K) (F := F) (m := m) sample) := by
  rcases sample with ⟨c, x, y₁, y₂⟩
  let R : ManifoldLDTNonzeroSample K F m :=
    plowDimFixedCoreSpacePointToNonzero (K := K) (F := F) (m := m)
      (c, x, y₁, y₂)
  have hquery :
      manifoldNonzeroQuery (K := K) (F := F) (m := m) R = x := by
    ext i
    simp [R, plowDimFixedCoreSpacePointToNonzero, plowDimBasePointFromQuery,
      manifoldNonzeroQuery, manifoldNonzeroToFull, manifoldQuery,
      ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    field_simp [c.1.ne_zero]
    ring
  have hparam :
      manifoldNonzeroParam (K := K) (F := F) (m := m) R =
        plowDimFixedCoreParam (F := F) c := by
    funext i
    fin_cases i <;>
      simp [R, plowDimFixedCoreSpacePointToNonzero, manifoldNonzeroParam,
        manifoldNonzeroToFull, manifoldParam, plowDimFixedCoreParam,
        ManifoldLDTRest.t₁, ManifoldLDTRest.t₂]
  have hview :
      manifoldNonzeroView (K := K) (F := F) (m := m) R =
        (plowDimBasePointFromQuery (K := K) (F := F) x c y₁ y₂, y₁, y₂) := by
    rfl
  change
      MvPolynomial.eval (plowDimSpacePointParam (F := F))
          (plowDimFixedCorePullback (F := F) c
            (A (plowDimBasePointFromQuery (K := K) (F := F) x c y₁ y₂,
              y₁, y₂))) =
        B x ↔
      MvPolynomial.eval
          (manifoldNonzeroParam (K := K) (F := F) (m := m) R)
          (A (manifoldNonzeroView (K := K) (F := F) (m := m) R)) =
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)
  rw [eval_plowDimFixedCorePullback_spacePointParam, hparam, hview, hquery]

/-- Under the represented decoding hypothesis, a family `A c` of represented oracles indexed by a
finite nonempty type has a single degree-`≤ d0` decoding `P` for the acceptance probability
averaged over `c`. -/
theorem plowDim_spacePoint_decoding_randomized
    {Core : Type*} [Fintype Core] [Nonempty Core]
    (H : PlowDimRepresentedSpacePointDecodingAvailable K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : Core → PlowDimSpacePointOracle K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun sample : Core × PlowDimSpacePointSample K F m =>
            plowDimSpacePointAccepts (K := K) (F := F) (m := m)
              B (A sample.1) sample.2) -
          (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  let score : Core → ℝ := fun c =>
    eventProb (fun sample : PlowDimSpacePointSample K F m =>
      plowDimSpacePointAccepts (K := K) (F := F) (m := m) B (A c) sample)
  let total : ℝ :=
    eventProb (fun sample : Core × PlowDimSpacePointSample K F m =>
      plowDimSpacePointAccepts (K := K) (F := F) (m := m)
        B (A sample.1) sample.2)
  have havg : total ≤ Probability.avg score := by
    dsimp [total, score]
    rw [eventProb_prod_eq_avg_right]
  rcases exists_le_score_of_le_avg score havg with ⟨c, hc⟩
  rcases plowDim_spacePoint_decoding_of_available
      (K := K) (F := F) (m := m) (d0 := d0) H hm3 B (A c) with
    ⟨P, hPdeg, hPagree⟩
  refine ⟨P, hPdeg, ?_⟩
  dsimp [total, score] at hc
  linarith

/--
Represented SpacePoint decoding supplies the nonzero Figure-8 decoding
certificate after fixed-parameter averaging and the linear coordinate change.
-/
theorem plowDim_nonzero_decodingCertificate
    (H : PlowDimRepresentedSpacePointDecodingAvailable K F m d0)
    (hm3 : 3 ≤ m) :
    ManifoldNonzeroDecodingCertificate K F m d0
      (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) where
  decodes := by
    intro B A
    have : Nonempty (PlowDimFixedCore F) := ⟨((1 : Fˣ), (0, 0))⟩
    rcases
        plowDim_spacePoint_decoding_randomized
          (K := K) (F := F) (m := m) (d0 := d0)
          (Core := PlowDimFixedCore F) H hm3 B
          (fun c => plowDimSpacePointOracleOfFixedCore
            (K := K) (F := F) (m := m) A c) with
      ⟨P, hPdeg, hPagree⟩
    refine ⟨P, hPdeg, ?_⟩
    have heq :
        eventProb (fun sample : PlowDimFixedCore F × PlowDimSpacePointSample K F m =>
            plowDimSpacePointAccepts (K := K) (F := F) (m := m)
              B
              (plowDimSpacePointOracleOfFixedCore (K := K) (F := F) (m := m)
                A sample.1)
              sample.2) =
          eventProb (fun sample : ManifoldLDTNonzeroSample K F m =>
            manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A sample) := by
      exact
        eventProb_equiv
          (plowDimFixedCoreSpacePointEquivNonzero (K := K) (F := F) (m := m))
          (fun sample : PlowDimFixedCore F × PlowDimSpacePointSample K F m =>
            plowDimSpacePointAccepts (K := K) (F := F) (m := m)
              B
              (plowDimSpacePointOracleOfFixedCore (K := K) (F := F) (m := m)
                A sample.1)
              sample.2)
          (fun sample : ManifoldLDTNonzeroSample K F m =>
            manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A sample)
          (fun sample => plowDimSpacePointAccepts_fixedCore_iff_nonzero
            (K := K) (F := F) (m := m) B A sample)
    rw [← heq]
    exact hPagree

end

end
end PCP.MRLowDegree
