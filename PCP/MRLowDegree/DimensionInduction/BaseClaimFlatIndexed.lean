import PCP.MRLowDegree.DimensionInduction.BaseClaim
import PCP.MRLowDegree.DimensionInduction.RecursiveGeometry

/-!
# Flat-indexed base case of the dimension induction

The base case of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, concerns the flat-indexed plane oracle: in dimension two there is only one
affine two-flat, so its local polynomial is a global witness.

The plane-point oracle `PlowDimPlanePointOracle` is indexed by representations `(x, y₁, y₂)` of
planes, and the test accepts degenerate direction pairs (`manifoldDirectionPairBad`)
automatically. A witness `PlowDimPlaneOracleFlatIndexedBaseWitness` is a degree-`≤ d0`
polynomial that agrees with the pulled-back oracle on every nondegenerate sample. This file shows
that such a witness explains the consistency of the pulled-back dimension-two surface up to the
probability of a degenerate pair, and so gives `MRLemma9BaseClaim1Data`.

It also defines `PlowDimPlaneOracleFlatIndexedGeometryData`, a family of oracles closed under
restriction to represented hyperplanes together with the base and inductive statements of
Lemma 9.1 for each member, and runs the induction over the dimension (`flatGeometry`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
A flat-indexed base witness for the pulled-back dimension-two surface: a polynomial `witness`
of total degree `≤ d0`, written in the coordinate chart of `s`, such that every represented
sample with linearly independent directions sees the restriction of `witness` (`local_eq`).

Agreement on degenerate samples is not required. Lemma 9.1 of the paper works over affine planes
whose subfield directions are linearly independent; the dependent pairs are charged to the error
term when passing from represented to actual planes in the proof of Theorem 1
(`Pr[y₁, y₂ dependent] ≤ 2/|H|`), and that loss is dominated by the subfield term of `θ_k`.
Requiring agreement there would force `B` itself to have degree `≤ d0`, since taking `dir₁ = 0`
makes `manifoldDirectionPairBad` hold at every point.
-/
structure PlowDimPlaneOracleFlatIndexedBaseWitness
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) where
  witness : MvPolynomial (Fin 2) F
  degree_le : witness.totalDegree ≤ d0
  local_eq :
    ∀ sample : PlowDimPlanePointSample K F 2,
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample →
        PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
            (K := K) (F := F) (d0 := d0) s A sample =
          plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := 2) witness sample

namespace PlowDimPlaneOracleFlatIndexedBaseWitness

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Every accepted represented sample either has `B` equal to the base witness at its point, or has
a degenerate (linearly dependent) direction pair.
-/
theorem accepts_imp_pointAgreement_or_bad
    {s : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A)
    (sample : PlowDimPlanePointSample K F 2)
    (haccept :
      plowDimPlanePointAccepts (K := K) (F := F) (m := 2)
        (fun x : ManifoldAmbient F 2 => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A)
        sample) :
    B (s.point sample.1) = MvPolynomial.eval sample.1 data.witness ∨
      manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample := by
  classical
  by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample
  · exact Or.inr hbad
  · rcases haccept with hbad' | hvalue
    · exact False.elim (hbad hbad')
    · left
      have hlocal := data.local_eq sample hbad
      have hbase :=
        eval_plowDimPlanePointGlobalRestriction_base
          (K := K) (F := F) (m := 2) data.witness sample
      rw [hlocal] at hvalue
      rw [hbase] at hvalue
      exact hvalue.symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
The consistency of the pulled-back dimension-two surface is at most the point agreement of the
base witness plus the probability of a degenerate direction pair, the mass the paper charges to
the error term in the proof of Theorem 1.

Without the degenerate term the bound fails for general `B`. Compare
`plowDimPlanePointOracleSurface_acceptExplainedMass_le_pointAgreement_add_bad`.
-/
theorem consistency_le_pointAgreement_add_bad
    {s : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A) :
    (plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0) s B A).consistency ≤
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).pointAgreement data.witness +
        eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
          manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) := by
  classical
  change
    eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := 2)
        (fun x : ManifoldAmbient F 2 => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A)
        sample) ≤
      lowDegreeAgreementProb (fun x : ManifoldAmbient F 2 => B (s.point x)) data.witness +
        eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
          manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample)
  set Bad : PlowDimPlanePointSample K F 2 → Prop := fun sample =>
    manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample with hBad_def
  set BaseAgree : PlowDimPlanePointSample K F 2 → Prop := fun sample =>
    B (s.point sample.1) = MvPolynomial.eval sample.1 data.witness with hBaseAgree_def
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := 2)
          (fun x : ManifoldAmbient F 2 => B (s.point x))
          (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
            (K := K) (F := F) (d0 := d0) s A)
          sample)
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
          BaseAgree sample ∨ Bad sample) := by
          exact eventProb_mono fun sample hsample =>
            data.accepts_imp_pointAgreement_or_bad sample hsample
    _ ≤ eventProb BaseAgree + eventProb Bad := eventProb_or_le BaseAgree Bad
    _ = lowDegreeAgreementProb
          (fun x : ManifoldAmbient F 2 => B (s.point x)) data.witness +
        eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
          manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) := by
          rw [hBaseAgree_def, hBad_def,
            eventProb_plowDimPlanePoint_baseAgreement_eq_lowDegreeAgreementProb
              (K := K) (F := F) (m := 2)
              (fun x : ManifoldAmbient F 2 => B (s.point x)) data.witness]

/--
A flat-indexed dimension-two witness gives the base data `MRLemma9BaseClaim1Data` for the
pulled-back surface, with the degenerate-direction probability as `badMass`; that probability is
at most `θ₂`.
-/
def toBaseClaim1Data
    {s : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A) :
    MRLemma9BaseClaim1Data K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 where
  witness := data.witness
  degree_le := by
    have hle : d0 ≤ 2 * d0 :=
      Nat.le_mul_of_pos_left d0 (by decide : 0 < 2)
    exact data.degree_le.trans (by simpa using hle)
  badMass :=
    eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
      manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample)
  badMass_nonneg := eventProb_nonneg _
  consistency_le_pointAgreement_add_bad := data.consistency_le_pointAgreement_add_bad
  badMass_le_theta := by
    -- Pr[degenerate] ≤ Δ₂ ≤ θ₂ (the represented-to-actual-plane charge in the
    -- proof of Theorem 1 of the paper).
    refine
      (eventProb_manifoldDirectionPairBad_le_mrTheorem21DeltaLowerBound
        (K := K) (F := F) (m := 2) (d0 := d0) (le_refl 2)).trans ?_
    exact mrTheorem21DeltaLowerBound_two_le_mrLemma9DimensionTheta K F

end PlowDimPlaneOracleFlatIndexedBaseWitness

/--
Data for running the dimension induction of Lemma 9.1 on a family of flat-indexed plane oracles.

`Stable s B A` singles out the family, and `restrictStable` says that the family is closed under
restriction to represented hyperplanes. The remaining fields are, for every member, the
statements of the induction: `Claim2` in dimension two (`baseClaim2`), and for the steps from
dimension `k` to `k + 1` the going-up statement, candidate list, degree collapse and selection.
`baseList`, `baseCollapse` and `baseSelection` give the corresponding dimension-two statements.
`ofStableOnTwoFlatRestrictions` builds this data with `Stable` taken to be
`PlowDimPlaneOracleStableOnTwoFlatRestrictions`.
-/
structure PlowDimPlaneOracleFlatIndexedGeometryData
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] (d0 : ℕ) where
  Stable :
    ∀ {n m : ℕ},
      SubfieldAffineFlat K F n m →
        (ManifoldAmbient F m → F) →
          PlowDimPlanePointOracle K F m d0 → Prop
  restrictStable :
    ∀ {k m : ℕ} (_ : 2 ≤ k)
      (s : SubfieldAffineFlat K F (k + 1) m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
          Stable
            (s.relative
              (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
            B A
  baseClaim2 :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F 2 m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        Claim2 K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
  baseList :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F 2 m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        Claim1 K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0 →
          CandidateList K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0
  baseCollapse :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F 2 m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        DegreeCollapse K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
  baseSelection :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F 2 m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        Selection K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
  stepGoingUp :
    ∀ {k m : ℕ} (hk : 2 ≤ k)
      (s : SubfieldAffineFlat K F (k + 1) m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        GoingUpFor K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A)
  stepList :
    ∀ {k m : ℕ} (_ : 2 ≤ k)
      (s : SubfieldAffineFlat K F (k + 1) m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        Claim1 K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0 →
          CandidateList K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0
  stepCollapse :
    ∀ {k m : ℕ} (_ : 2 ≤ k)
      (s : SubfieldAffineFlat K F (k + 1) m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        DegreeCollapse K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0
  stepSelection :
    ∀ {k m : ℕ} (_ : 2 ≤ k)
      (s : SubfieldAffineFlat K F (k + 1) m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0),
      Stable s B A →
        Selection K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) d0

namespace PlowDimPlaneOracleFlatIndexedGeometryData

omit [Fintype Fˣ] in
/--
The dimension induction of Lemma 9.1: every stable flat-indexed oracle of dimension `n ≥ 2`
satisfies `FlatGeometry` for its pulled-back surface.
-/
theorem flatGeometry
    (data : PlowDimPlaneOracleFlatIndexedGeometryData K F d0) :
    ∀ {n m : ℕ}, 2 ≤ n →
      (s : SubfieldAffineFlat K F n m) →
      (B : ManifoldAmbient F m → F) →
      (A : PlowDimPlanePointOracle K F m d0) →
      data.Stable s B A →
        FlatGeometry K F d0 n
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A) := by
  intro n
  induction n with
  | zero =>
      intro m hn
      omega
  | succ n ih =>
      intro m hn s B A hstable
      by_cases hk : 2 ≤ n
      · exact
          plowDimPlaneOracleFlatSurface_stepFlatGeometry
            (K := K) (F := F) (d0 := d0) hk s B A
            (fun i =>
              ih (m := m) hk
                (s.relative
                  (plowDimRepresentedHyperplaneOfIndex
                    (K := K) (F := F) (k := n) i))
                B A
                (data.restrictStable hk s B A hstable i))
            (data.stepGoingUp hk s B A hstable)
            (data.stepList hk s B A hstable)
            (data.stepCollapse hk s B A hstable)
            (data.stepSelection hk s B A hstable)
      · have hn_eq : n = 1 := by omega
        cases hn_eq
        exact
          FlatGeometry.base
            (K := K) (F := F) (d := d0)
            (data.baseClaim2 s B A hstable)

end PlowDimPlaneOracleFlatIndexedGeometryData

end

end
end PCP.MRLowDegree
