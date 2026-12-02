import PCP.MRLowDegree.SpacePoint.FlatIndexed.Stability
import Codes.ReedMuller.Uniqueness

/-!
# Base case of the dimension induction on two-flats

This file treats the dimension-two base case of the induction on dimension in the proof of
Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
for the plane-vs-point oracle obtained from a subspace-vs-point ("SpacePoint") oracle by
patching at a fixed core.  On a two-flat `s`, the base witness exists once the local bivariate
answers on samples with independent directions are given, pointwise, by one polynomial on `s`
(`PlowDimFixedCorePatchedTwoFlatBaseModel`).  Samples with dependent directions, which the
plane-vs-point predicate accepts automatically, are charged to the error term and need not
agree with the witness.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m n d0 : ℕ}

omit [Algebra K F] [Fintype K] [Fintype Fˣ] in
/--
Two bivariate polynomials of total degree at most `D` over a finite field with `D < |F|` that
agree at every point are equal.  This turns pointwise agreement of two plane restrictions into
equality of polynomials.
-/
theorem bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le
    {D : ℕ} {P Q : MvPolynomial (Fin 2) F}
    (hfield : ((D : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D)
    (heval : ∀ u : Fin 2 → F, MvPolynomial.eval u P = MvPolynomial.eval u Q) :
    P = Q := by
  classical
  have hpred :
      (fun u : Fin 2 → F => MvPolynomial.eval u P = MvPolynomial.eval u Q) =
        (fun _ : Fin 2 → F => True) := by
    funext u
    exact propext ⟨fun _ => True.intro, fun _ => heval u⟩
  have hprob :
      eventProb (fun u : Fin 2 → F => MvPolynomial.eval u P = MvPolynomial.eval u Q) =
        1 := by
    rw [hpred]
    unfold eventProb Probability.avg
    have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin 2 → F) ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul]
  refine lowDegree_eq_of_agreement_eventProb_gt (K := F) (n := 2) (d := D) hP hQ ?_
  rw [hprob]
  exact hfield

/--
The bivariate polynomial that the plane-vs-point oracle obtained by patching `A` at the fixed
core `c` assigns to a sample of the two-flat `s`, i.e. to the sample lifted along `s`.
-/
def fixedCorePatchedTwoFlatLocalPolynomial
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F 2) :
    MvPolynomial (Fin 2) F :=
  deterministicPlanePointOracleOfSpacePointAtCorePatched
    (K := K) (F := F) (m := m) (d0 := d0) B A c
    (s.liftPlanePointSample sample)

/--
A base model on the two-flat `s` for the oracle obtained by patching `A` at the fixed core `c`:
a bivariate polynomial `witness` of total degree at most `d0`, with `d0 < |F|`, such that for
every sample whose direction pair is not degenerate, the local polynomial
`fixedCorePatchedTwoFlatLocalPolynomial` agrees at every point with the restriction of
`witness` to the sample's plane.

No agreement is required on samples with linearly dependent directions: asking for
`B(s.point x) = eval x witness` on the whole two-flat fails for an arbitrary point function `B`,
and in the proof of Lemma 9.1 such samples are charged to the error term.
-/
structure PlowDimFixedCorePatchedTwoFlatBaseModel
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) where
  witness : MvPolynomial (Fin 2) F
  degree_le : witness.totalDegree ≤ d0
  field_size : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1
  local_eval :
    ∀ sample : PlowDimPlanePointSample K F 2,
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample →
        ∀ u : Fin 2 → F,
          MvPolynomial.eval u
              (fixedCorePatchedTwoFlatLocalPolynomial
                (K := K) (F := F) (d0 := d0) s B A c sample) =
            MvPolynomial.eval u
              (plowDimPlanePointGlobalRestriction
                (K := K) (F := F) (m := 2) witness sample)

namespace PlowDimFixedCorePatchedTwoFlatBaseModel

omit [Fintype Fˣ] in
/--
A base model gives the flat-indexed dimension-two base witness used in the induction for MR
Lemma 9.1: pointwise agreement on nondegenerate samples becomes equality of polynomials by
`bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le`.
-/
def toFlatIndexedBaseWitness
    {s : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : DeterministicSpacePointOracle K F m d0}
    {c : PlanePointFixedCore F}
    (model : PlowDimFixedCorePatchedTwoFlatBaseModel
      (K := K) (F := F) (d0 := d0) s B A c) :
    PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c) where
  witness := model.witness
  degree_le := model.degree_le
  local_eq := by
    intro sample hgood
    change
      fixedCorePatchedTwoFlatLocalPolynomial
          (K := K) (F := F) (d0 := d0) s B A c sample =
        plowDimPlanePointGlobalRestriction
          (K := K) (F := F) (m := 2) model.witness sample
    have hleft :
        (fixedCorePatchedTwoFlatLocalPolynomial
          (K := K) (F := F) (d0 := d0) s B A c sample).totalDegree ≤ d0 := by
      exact
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c).degree_le
          (s.liftPlanePointSample sample)
    have hright :
        (plowDimPlanePointGlobalRestriction
          (K := K) (F := F) (m := 2) model.witness sample).totalDegree ≤ d0 := by
      exact
        (plowDimPlanePointGlobalRestriction_totalDegree_le
          (K := K) (F := F) (m := 2) model.witness sample).trans model.degree_le
    exact
      bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le
        (F := F) (D := d0) model.field_size hleft hright
        (model.local_eval sample hgood)

end PlowDimFixedCorePatchedTwoFlatBaseModel

omit [Fintype K] [Fintype Fˣ] in
/--
If every two-flat below `s` has a base model, the oracle obtained by patching `A` at the fixed
core `c` satisfies `PlowDimFixedCorePatchedFlatIndexedStable` on `s`.
-/
theorem plowDimFixedCorePatchedFlatIndexedStable_of_twoFlatBaseModels
    (s : SubfieldAffineFlat K F n m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (models :
      ∀ t : SubfieldAffineFlat K F 2 n,
        PlowDimFixedCorePatchedTwoFlatBaseModel
          (K := K) (F := F) (d0 := d0) (s.relative t) B A c) :
    PlowDimFixedCorePatchedFlatIndexedStable
      (K := K) (F := F) (d0 := d0) s B A c := by
  intro t
  exact ⟨(models t).toFlatIndexedBaseWitness⟩

end

end
end PCP.MRLowDegree
