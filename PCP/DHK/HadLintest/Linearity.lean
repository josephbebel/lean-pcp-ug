import PCP.Composition.Soundness
import Codes.ListDecoding.LocalDecoding
import Probability.Events.ProductConditioning
import PCP.DHK.HadLintest.Statement

/-!
# The plane-vs-point linearity test

This file formalizes the subspace-vs-point linearity test of Moshkovitz–Raz (MR) as used in
Lemma 6.11 of Dinur–Harsha–Kindler (DHK); in the code it is called the line test (`LinTest`).
A sample consists of two ambient vectors `z y : F^m` and a parameter `t : F^2`; the oracle `A`
answers with a linear functional on the parameter plane `F^2`, and the test accepts when its
value at `t` equals the point table `f` at `t 0 • z + t 1 • y`. This sampler is not an
affine-Grassmann adjacent-flat sampler.

The inverse theorem for the test is taken as the hypothesis structure
`LinTestInverseBLRContract`: a word accepted with probability `p` agrees with some global linear
function on at least a `p³ - loss` fraction of points. From it and a filler word
(`HadamardFillerData`) with small agreement against every linear function, the file proves the
list-decoding bound: accepting while `f` disagrees with every heavy linear map at the queried
point has small probability (`linTestOutside_heavyLinearCandidates_prob_le_two_delta`,
`exists_linearList_linTestOutside_prob_le_two_delta`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m : ℕ}

/-- The ambient space `F^m` of the plane-vs-point test. -/
abbrev HadAmbient (F : Type*) (m : ℕ) := Fin m → F

/-- The parameter plane `F^2` of the plane-vs-point test. -/
abbrev HadPlaneParam (F : Type*) := Fin 2 → F

/-- A plane oracle: for each pair `(z, y)` it gives a linear functional on the parameter plane
`F^2`, the claimed restriction of the tested word to the plane spanned by `z` and `y`. -/
abbrev LinTestOracle (F : Type*) [Semiring F] (m : ℕ) :=
  HadAmbient F m × HadAmbient F m → HadPlaneParam F →ₗ[F] F

/-- One sample of the plane-vs-point test: two ambient vectors `z`, `y` and a plane parameter
`t`. -/
structure LinTestSample (F : Type*) (m : ℕ) where
  z : HadAmbient F m
  y : HadAmbient F m
  t : HadPlaneParam F
deriving DecidableEq

namespace LinTestSample

instance [Fintype F] : Fintype (LinTestSample F m) := by
  classical
  exact Fintype.ofEquiv
    (HadAmbient F m × HadAmbient F m × HadPlaneParam F)
    { toFun := fun R => ⟨R.1, R.2.1, R.2.2⟩
      invFun := fun R => ⟨R.z, R.y, R.t⟩
      left_inv := by
        intro R
        cases R with
        | mk z yt =>
          cases yt
          rfl
      right_inv := by
        intro R
        cases R
        rfl
    }

variable [Field F]

/-- The linear parameterization of the plane spanned by `z` and `y`. -/
def planeLinearMap (z y : HadAmbient F m) : HadPlaneParam F →ₗ[F] HadAmbient F m where
  toFun t := t 0 • z + t 1 • y
  map_add' t u := by
    ext i
    simp [Pi.add_apply, add_smul]
    ring
  map_smul' c t := by
    ext i
    simp [Pi.smul_apply, mul_smul]
    ring

/-- The ambient point `t 0 • z + t 1 • y` queried by a sample. -/
def query (R : LinTestSample F m) : HadAmbient F m :=
  planeLinearMap R.z R.y R.t

@[simp]
theorem planeLinearMap_apply (z y : HadAmbient F m) (t : HadPlaneParam F) :
    planeLinearMap z y t = t 0 • z + t 1 • y := rfl

/-- The pair `(z, y)` determining the plane on which the oracle is queried. -/
def view (R : LinTestSample F m) : HadAmbient F m × HadAmbient F m :=
  (R.z, R.y)

/-- The oracle's value at the sampled plane parameter `t`. -/
def oracleValue (A : LinTestOracle F m) (R : LinTestSample F m) : F :=
  A R.view R.t

end LinTestSample

section LineTest

variable [Field F]

/-- The test accepts when the oracle value at `t` equals `f` at the queried point. -/
def linTestAccepts (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (R : LinTestSample F m) : Prop :=
  R.oracleValue A = f R.query

/-- Acceptance at a fixed view `(z,y)` and parameter `t`. -/
def linTestAcceptsAt (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (z y : HadAmbient F m) (t : HadPlaneParam F) : Prop :=
  A (z, y) t = f (LinTestSample.planeLinearMap z y t)

theorem linTestAccepts_iff_acceptsAt
    (f : HadAmbient F m → F) (A : LinTestOracle F m) (R : LinTestSample F m) :
    linTestAccepts f A R ↔ linTestAcceptsAt f A R.z R.y R.t := by
  rfl

/-- Acceptance probability of the plane-vs-point test, over a uniform sample. -/
def linTestAcceptProb [Fintype F] (f : HadAmbient F m → F) (A : LinTestOracle F m) : ℝ :=
  eventProb (fun R : LinTestSample F m => linTestAccepts f A R)

/--
The additive BLR check `f(u) + f(v) = f(u + v)` on the three points of the plane spanned by `z`
and `y` with parameters `u`, `v` and `u + v`.
-/
def planeBLRAdditiveAccepts
    (f : HadAmbient F m → F) (z y : HadAmbient F m)
    (u v : HadPlaneParam F) : Prop :=
  f (LinTestSample.planeLinearMap z y u) +
      f (LinTestSample.planeLinearMap z y v) =
    f (LinTestSample.planeLinearMap z y (u + v))

/--
If the local bivariate linear answer agrees with `f` at `u`, `v`, and
`u + v`, then `f` passes the additive BLR check on the corresponding three
ambient points in the sampled plane.
-/
theorem planeBLRAdditiveAccepts_of_three_linTestAcceptsAt
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (z y : HadAmbient F m) (u v : HadPlaneParam F)
    (hu : linTestAcceptsAt f A z y u)
    (hv : linTestAcceptsAt f A z y v)
    (huv : linTestAcceptsAt f A z y (u + v)) :
    planeBLRAdditiveAccepts f z y u v := by
  unfold linTestAcceptsAt at hu hv huv
  unfold planeBLRAdditiveAccepts
  calc
    f (LinTestSample.planeLinearMap z y u) +
        f (LinTestSample.planeLinearMap z y v)
        = A (z, y) u + A (z, y) v := by rw [← hu, ← hv]
    _ = A (z, y) (u + v) := by rw [map_add]
    _ = f (LinTestSample.planeLinearMap z y (u + v)) := huv

/-- A sample `(z, y, u, v)` for three plane-vs-point checks in one plane, at parameters `u`, `v`
and `u + v`. -/
structure LinTestTripleSample (F : Type*) (m : ℕ) where
  z : HadAmbient F m
  y : HadAmbient F m
  u : HadPlaneParam F
  v : HadPlaneParam F
deriving DecidableEq

namespace LinTestTripleSample

instance [Fintype F] : Fintype (LinTestTripleSample F m) := by
  classical
  exact Fintype.ofEquiv
    (HadAmbient F m × HadAmbient F m × HadPlaneParam F × HadPlaneParam F)
    { toFun := fun R => ⟨R.1, R.2.1, R.2.2.1, R.2.2.2⟩
      invFun := fun R => ⟨R.z, R.y, R.u, R.v⟩
      left_inv := by
        intro R
        cases R with
        | mk z rest =>
          cases rest with
          | mk y rest' =>
            cases rest'
            rfl
      right_inv := by
        intro R
        cases R
        rfl }

end LinTestTripleSample

/-- All three line-test consistency checks needed for one plane BLR check. -/
def threeLinTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (R : LinTestTripleSample F m) : Prop :=
  linTestAcceptsAt f A R.z R.y R.u ∧
    linTestAcceptsAt f A R.z R.y R.v ∧
      linTestAcceptsAt f A R.z R.y (R.u + R.v)

/-- The plane BLR check `planeBLRAdditiveAccepts` on a triple sample. -/
def triplePlaneBLRAdditiveAccepts
    (f : HadAmbient F m → F) (R : LinTestTripleSample F m) : Prop :=
  planeBLRAdditiveAccepts f R.z R.y R.u R.v

theorem triplePlaneBLRAdditiveAccepts_of_threeLinTestAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (R : LinTestTripleSample F m)
    (hR : threeLinTestAccepts f A R) :
    triplePlaneBLRAdditiveAccepts f R := by
  exact planeBLRAdditiveAccepts_of_three_linTestAcceptsAt f A R.z R.y R.u R.v
    hR.1 hR.2.1 hR.2.2

theorem threeLinTestAccepts_eventProb_le_triplePlaneBLR
    [Fintype F]
    (f : HadAmbient F m → F) (A : LinTestOracle F m) :
    eventProb (fun R : LinTestTripleSample F m => threeLinTestAccepts f A R) ≤
      eventProb (fun R : LinTestTripleSample F m => triplePlaneBLRAdditiveAccepts f R) := by
  exact eventProb_mono
    (fun R hR => triplePlaneBLRAdditiveAccepts_of_threeLinTestAccepts f A R hR)

/-- `f x` differs from `L x` for every linear map `L` in `candidates`. -/
def outsideLinearValueList
    (f : HadAmbient F m → F)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : HadAmbient F m) : Prop :=
  ∀ L : HadAmbient F m →ₗ[F] F, L ∈ candidates → f x ≠ L x

/-- The test accepts and `f` disagrees with every candidate at the queried point. -/
def linTestOutsideListAccepts
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (R : LinTestSample F m) : Prop :=
  linTestAccepts f A R ∧ outsideLinearValueList f candidates R.query

/-- The probability of `linTestOutsideListAccepts` for a fixed candidate set. -/
def linTestOutsideListAcceptProb [Fintype F]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) : ℝ :=
  eventProb (fun R : LinTestSample F m => linTestOutsideListAccepts f A candidates R)

/-- `outsideLinearValueList` for a candidate `List` instead of a `Finset`. -/
def outsideLinearValueListFromList
    (f : HadAmbient F m → F)
    (candidates : List (HadAmbient F m →ₗ[F] F))
    (x : HadAmbient F m) : Prop :=
  ∀ L : HadAmbient F m →ₗ[F] F, L ∈ candidates → f x ≠ L x

/-- `linTestOutsideListAccepts` for a candidate `List` instead of a `Finset`. -/
def linTestOutsideListAcceptsFromList
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : List (HadAmbient F m →ₗ[F] F))
    (R : LinTestSample F m) : Prop :=
  linTestAccepts f A R ∧ outsideLinearValueListFromList f candidates R.query

/-- `linTestOutsideListAcceptProb` for a candidate `List` instead of a `Finset`. -/
def linTestOutsideListAcceptProbFromList [Fintype F]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : List (HadAmbient F m →ₗ[F] F)) : ℝ :=
  eventProb (fun R : LinTestSample F m => linTestOutsideListAcceptsFromList f A candidates R)

theorem linTestOutsideListAcceptProbFromList_toList
    [Fintype F] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    linTestOutsideListAcceptProbFromList f A candidates.toList =
      linTestOutsideListAcceptProb f A candidates := by
  classical
  unfold linTestOutsideListAcceptProbFromList linTestOutsideListAcceptProb
  apply congrArg eventProb
  funext R
  apply propext
  constructor
  · intro hR
    exact ⟨hR.1, by
      intro L hL
      exact hR.2 L (by simpa using hL)⟩
  · intro hR
    exact ⟨hR.1, by
      intro L hL
      exact hR.2 L (by simpa using hL)⟩

/--
The word equal to `f` at points where `f` disagrees with every candidate, and to `filler`
elsewhere.
-/
def patchOutsideLinearList
    (f filler : HadAmbient F m → F)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : HadAmbient F m) : F :=
  by
    classical
    exact if outsideLinearValueList f candidates x then f x else filler x

@[simp]
theorem patchOutsideLinearList_of_outside
    {f filler : HadAmbient F m → F}
    {candidates : Finset (HadAmbient F m →ₗ[F] F)}
    {x : HadAmbient F m}
    (hout : outsideLinearValueList f candidates x) :
    patchOutsideLinearList f filler candidates x = f x := by
  rw [patchOutsideLinearList]
  simp [hout]

theorem patchOutsideLinearList_eq_f_or_filler
    (f filler : HadAmbient F m → F)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : HadAmbient F m) :
    patchOutsideLinearList f filler candidates x = f x ∨
      patchOutsideLinearList f filler candidates x = filler x := by
  classical
  by_cases hout : outsideLinearValueList f candidates x
  · left
    exact patchOutsideLinearList_of_outside hout
  · right
    rw [patchOutsideLinearList]
    simp [hout]

theorem linTestOutsideListAcceptProb_le_patchedAcceptProb
    [Fintype F]
    (f filler : HadAmbient F m → F) (A : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    linTestOutsideListAcceptProb f A candidates ≤
      linTestAcceptProb (patchOutsideLinearList f filler candidates) A := by
  apply eventProb_mono
  intro R hR
  unfold linTestOutsideListAccepts linTestAccepts at hR
  unfold linTestAccepts
  rw [patchOutsideLinearList_of_outside hR.2]
  exact hR.1

theorem patched_linearAgreementProb_le_original_add_filler
    [Fintype F]
    (f filler : HadAmbient F m → F)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (L : HadAmbient F m →ₗ[F] F) :
    linearAgreementProb (patchOutsideLinearList f filler candidates) L ≤
      linearAgreementProb f L + linearAgreementProb filler L := by
  have hsubset :
      ∀ x : HadAmbient F m,
        patchOutsideLinearList f filler candidates x = L x →
          f x = L x ∨ filler x = L x := by
    intro x hx
    rcases patchOutsideLinearList_eq_f_or_filler f filler candidates x with hpatch | hpatch
    · exact Or.inl (hpatch.symm.trans hx)
    · exact Or.inr (hpatch.symm.trans hx)
  exact (eventProb_mono hsubset).trans (eventProb_or_le _ _)

theorem patched_linearAgreementProb_le_filler_of_heavy_mem
    [Fintype F]
    (f filler : HadAmbient F m → F)
    {candidates : Finset (HadAmbient F m →ₗ[F] F)}
    {L : HadAmbient F m →ₗ[F] F}
    (hLmem : L ∈ candidates) :
    linearAgreementProb (patchOutsideLinearList f filler candidates) L ≤
      linearAgreementProb filler L := by
  apply eventProb_mono
  intro x hx
  classical
  by_cases hout : outsideLinearValueList f candidates x
  · have hfx : f x = L x := by
      rw [patchOutsideLinearList_of_outside hout] at hx
      exact hx
    exact False.elim (hout L hLmem hfx)
  · simpa [patchOutsideLinearList, hout] using hx

/--
The inverse theorem for the plane-vs-point test (MR Appendix C / Theorem 19), stated for every
word as a hypothesis structure: for every word `f` and oracle `A` there is a linear map agreeing
with `f` on at least a `p³ - loss` fraction of points, where `p` is the acceptance probability.
The form stated in MR, for homogeneous folded words only, is `FoldedLinTestInverseBLRContract`;
that version is constructed as `foldedLinTestInverseBLRContract` in
`PCP.DHK.BLR.Plane.FinalLower`.
-/
structure LinTestInverseBLRContract (F : Type*) [Field F] [Fintype F] (m : ℕ) where
  loss : ℝ
  exists_linear :
    ∀ (f : HadAmbient F m → F) (A : LinTestOracle F m),
      ∃ L : HadAmbient F m →ₗ[F] F,
        linTestAcceptProb f A ^ (3 : ℕ) - loss ≤ linearAgreementProb f L

/--
A filler word together with a bound `agreementBound` on its agreement probability with every
global linear function. MR obtains such a word by a random-filler and Chernoff argument.
-/
structure HadamardFillerData (F : Type*) [Field F] [Fintype F] (m : ℕ) where
  filler : HadAmbient F m → F
  agreementBound : ℝ
  agreement_le :
    ∀ L : HadAmbient F m →ₗ[F] F,
      linearAgreementProb filler L ≤ agreementBound

theorem cube_lt_cube_of_nonneg_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ (3 : ℕ) < b ^ (3 : ℕ) := by
  exact pow_lt_pow_left₀ hab ha (by norm_num)

theorem cube_le_cube_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := by
  exact pow_le_pow_left₀ ha hab 3

/--
The list-decoding reduction for the plane-vs-point test: if
`τ ≤ ε³ - Inv.loss - Fill.agreementBound` and `Fill.agreementBound < ε³ - Inv.loss`, then
accepting while `f` disagrees with every map of `heavyLinearCandidates f τ` has probability at
most `ε`.

Otherwise, replacing `f` by the filler on points explained by the heavy list gives a word
accepted with probability greater than `ε`. The inverse theorem gives a global linear function
close to the patched word; the filler bound forces it into the heavy list, after which the
patched word agrees with it only on filler points, a contradiction.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_of_inverse_and_filler
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : LinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    {ε τ : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hheavy : τ ≤ ε ^ (3 : ℕ) - Inv.loss - Fill.agreementBound)
    (hcontra : Fill.agreementBound < ε ^ (3 : ℕ) - Inv.loss) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f τ) ≤ ε := by
  classical
  by_contra hnot
  let candidates : Finset (HadAmbient F m →ₗ[F] F) := heavyLinearCandidates f τ
  let g : HadAmbient F m → F := patchOutsideLinearList f Fill.filler candidates
  have hout_gt :
      ε < linTestOutsideListAcceptProb f A candidates := not_le.mp hnot
  have hout_nonneg :
      0 ≤ linTestOutsideListAcceptProb f A candidates := eventProb_nonneg _
  have hout_cube_gt :
      ε ^ (3 : ℕ) < linTestOutsideListAcceptProb f A candidates ^ (3 : ℕ) :=
    cube_lt_cube_of_nonneg_lt hε_nonneg hout_gt
  have hout_le_gaccept :
      linTestOutsideListAcceptProb f A candidates ≤ linTestAcceptProb g A :=
    linTestOutsideListAcceptProb_le_patchedAcceptProb f Fill.filler A candidates
  have hgaccept_cube_ge :
      linTestOutsideListAcceptProb f A candidates ^ (3 : ℕ) ≤
        linTestAcceptProb g A ^ (3 : ℕ) :=
    cube_le_cube_of_nonneg_le hout_nonneg hout_le_gaccept
  rcases Inv.exists_linear g A with ⟨L, hL⟩
  have hg_agree_gt :
      ε ^ (3 : ℕ) - Inv.loss < linearAgreementProb g L := by
    nlinarith
  have hg_le_f_add_fill :
      linearAgreementProb g L ≤ linearAgreementProb f L + linearAgreementProb Fill.filler L := by
    exact patched_linearAgreementProb_le_original_add_filler f Fill.filler candidates L
  have hfiller_le : linearAgreementProb Fill.filler L ≤ Fill.agreementBound :=
    Fill.agreement_le L
  have hheavy_L : τ ≤ linearAgreementProb f L := by
    nlinarith
  have hLmem : L ∈ candidates := (mem_heavyLinearCandidates f τ L).2 hheavy_L
  have hg_le_filler : linearAgreementProb g L ≤ linearAgreementProb Fill.filler L :=
    patched_linearAgreementProb_le_filler_of_heavy_mem f Fill.filler hLmem
  nlinarith

/--
A `HadLintestCertificate` with list `heavyLinearCandidates f τ`, built from the inverse theorem,
a filler, and a list-size bound `|heavyLinearCandidates f τ| ≤ C / δ³`, under the parameter
conditions of `linTestOutside_heavyLinearCandidates_prob_le_of_inverse_and_filler` and
`ε ≤ C δ`.
-/
def hadLintestCertificateOfLinearityInverse
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : LinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    {δ C ε τ : ℝ}
    (hδ_pos : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hε_nonneg : 0 ≤ ε)
    (hε_budget : ε ≤ C * δ)
    (hheavy : τ ≤ ε ^ (3 : ℕ) - Inv.loss - Fill.agreementBound)
    (hcontra : Fill.agreementBound < ε ^ (3 : ℕ) - Inv.loss)
    (hcard_budget : ((heavyLinearCandidates f τ).card : ℝ) ≤ C / δ ^ (3 : ℕ)) :
    HadLintestCertificate
      (K := F) (V := HadAmbient F m) (Rand := LinTestSample F m) where
  delta := δ
  constant := C
  point := LinTestSample.query
  accepts := linTestAccepts f A
  B := f
  candidates := heavyLinearCandidates f τ
  delta_pos := hδ_pos
  constant_nonneg := hC_nonneg
  outsideListBound := by
    have hout :
        eventProb (fun R : LinTestSample F m =>
          linTestAccepts f A R ∧
            outsideLinearList LinTestSample.query f (heavyLinearCandidates f τ) R) ≤ ε := by
      have hsame :
          (fun R : LinTestSample F m =>
            linTestAccepts f A R ∧
              outsideLinearList LinTestSample.query f (heavyLinearCandidates f τ) R) =
          (fun R : LinTestSample F m =>
            linTestOutsideListAccepts f A (heavyLinearCandidates f τ) R) := by
        funext R
        apply propext
        constructor
        · intro hR
          exact ⟨hR.1, hR.2⟩
        · intro hR
          exact ⟨hR.1, hR.2⟩
      rw [hsame]
      exact linTestOutside_heavyLinearCandidates_prob_le_of_inverse_and_filler
        Inv Fill f A hε_nonneg hheavy hcontra
    exact hout.trans hε_budget
  card_bound := hcard_budget

/--
The certificate of `hadLintestCertificateOfLinearityInverse` at `C = 2`, `ε = 2δ`, `τ = δ³`.

Its hypotheses are that `Inv.loss + Fill.agreementBound ≤ 7 δ³` and that the heavy linear list
at threshold `δ³` has at most `2 / δ³` elements. The first is what the contradiction argument
needs at outside mass `2δ`, since `(2δ)³ = 8δ³`.
-/
def hadLintestCertificateOfLinearityInverse_delta
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : LinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hloss_fill : Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ))
    (hcard :
      ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
        2 / δ ^ (3 : ℕ)) :
    HadLintestCertificate
      (K := F) (V := HadAmbient F m) (Rand := LinTestSample F m) := by
  refine hadLintestCertificateOfLinearityInverse
    (Inv := Inv) (Fill := Fill) (f := f) (A := A)
    (δ := δ) (C := 2) (ε := 2 * δ) (τ := δ ^ (3 : ℕ))
    hδ_pos (by norm_num) ?_ ?_ ?_ ?_ ?_
  · positivity
  · nlinarith [hδ_pos.le]
  · nlinarith [hloss_fill]
  · have hδcube_pos : 0 < δ ^ (3 : ℕ) := by positivity
    nlinarith [hloss_fill, hδcube_pos]
  · simpa using hcard

/--
If `Inv.loss + Fill.agreementBound ≤ 7 δ³`, then for every oracle `A`, accepting while `f`
disagrees with every map of `heavyLinearCandidates f (δ³)` has probability at most `2δ`. The
candidate list depends only on `f`, not on `A`.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_two_delta
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : LinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hloss_fill : Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ))
    (A : LinTestOracle F m) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) ≤
      2 * δ := by
  refine linTestOutside_heavyLinearCandidates_prob_le_of_inverse_and_filler
    (Inv := Inv) (Fill := Fill) (f := f) (A := A)
    (ε := 2 * δ) (τ := δ ^ (3 : ℕ)) ?_ ?_ ?_
  · positivity
  · nlinarith [hloss_fill]
  · have hδcube_pos : 0 < δ ^ (3 : ℕ) := by positivity
    nlinarith [hloss_fill, hδcube_pos]

/--
List form of `linTestOutside_heavyLinearCandidates_prob_le_two_delta`: if the heavy list at
threshold `δ³` has at most `2 / δ³` elements, there is a list of at most `⌈2 / δ³⌉` linear maps
such that, for every oracle `A`, accepting outside the list has probability at most `2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta
    [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (Inv : LinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hloss_fill : Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ))
    (hcard :
      ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
        2 / δ ^ (3 : ℕ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  classical
  let candidatesFinset : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let candidates : List (HadAmbient F m →ₗ[F] F) := candidatesFinset.toList
  refine ⟨candidates, ?_, ?_⟩
  · have hlen_real :
        (candidates.length : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
      simpa [candidates, candidatesFinset] using hcard
    have hceil : 2 / δ ^ (3 : ℕ) ≤
        (Nat.ceil (2 / δ ^ (3 : ℕ)) : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast hlen_real.trans hceil
  · intro A
    rw [linTestOutsideListAcceptProbFromList_toList]
    exact linTestOutside_heavyLinearCandidates_prob_le_two_delta
      Inv Fill f hδ_pos hloss_fill A

end LineTest

end HadLintest

end

end PCP.DHK
