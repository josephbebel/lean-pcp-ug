import PCP.DFKRS.RestrictedReader
import PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader
import PCP.DFKRS.SubspaceVsPoint.Lemma42

/-!
# Restricted active readers for the DFKRS test

This module implements the restriction to active coordinates and proves the reader and decoder estimates with checked reconstruction dependencies.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The affine coordinate polynomials of an `SPRand` chart.  Evaluating
`spRandPolyMap R a` at chart parameter `t` returns the `a`th coordinate of
`R.affineMap t`. -/
def spRandPolyMap {d k : ℕ} (R : SPRand F d k) :
    Fin d → MvPolynomial (Fin (k + 2)) F :=
  fun a => MvPolynomial.C (R.basePoint a) +
    MvPolynomial.linearComb (fun j : Fin (k + 2) => R.directions j a)

omit [Fintype F] [DecidableEq F] in
/-- Each affine coordinate polynomial has total degree at most one. -/
theorem spRandPolyMap_totalDegree_le {d k : ℕ} (R : SPRand F d k)
    (a : Fin d) : (spRandPolyMap R a).totalDegree ≤ 1 := by
  unfold spRandPolyMap
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  apply max_le
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · exact MvPolynomial.linearComb_totalDegree_le _

omit [Fintype F] [DecidableEq F] in
/-- Evaluating the affine coordinate polynomial recovers the sampled chart
coordinate. -/
theorem spRandPolyMap_eval {d k : ℕ} (R : SPRand F d k)
    (t : Fin (k + 2) → F) (a : Fin d) :
    MvPolynomial.eval t (spRandPolyMap R a) = R.affineMap t a := by
  unfold spRandPolyMap SPRand.affineMap
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]

omit [Fintype F] [DecidableEq F] in
/-- The restriction of an ambient LDF to the affine chart sampled by `SPRand`,
as an LDF on the active domain (the chart coordinates). -/
def spRandRestrictLDF {d k r : ℕ} (R : SPRand F d k) (f : LDF F d r) :
    LDF F (k + 2) r :=
  (f.comp (spRandPolyMap R) (spRandPolyMap_totalDegree_le R)).ofLE
    (by rw [Nat.mul_one])

omit [Fintype F] [DecidableEq F] in
/-- The `SPRand` restriction LDF evaluates as expected on every chart point. -/
theorem spRandRestrictLDF_eval {d k r : ℕ} (R : SPRand F d k)
    (f : LDF F d r) (t : Fin (k + 2) → F) :
    (spRandRestrictLDF R f).eval t = f.eval (R.affineMap t) := by
  unfold spRandRestrictLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  congr 1
  funext a
  exact spRandPolyMap_eval R t a

omit [Fintype F] [DecidableEq F] in
/-- At chart parameter `0`, the restriction LDF reads the sampled base point. -/
theorem spRandRestrictLDF_zero {d k r : ℕ} (R : SPRand F d k)
    (f : LDF F d r) :
    (spRandRestrictLDF R f).eval (0 : Fin (k + 2) → F) = f.eval R.basePoint := by
  rw [spRandRestrictLDF_eval, R.affineMap_zero]

omit [Fintype F] [DecidableEq F] in
/-- Restricting an ambient LDF along the canonical fixed-tuple chart obtained
from a `SubSpThree` sample is the same as restricting along the paper
`U₀ + three directions` chart and then reading at the converted active
coordinate. This is the deterministic chart-transport identity behind the
SP base reader used by the CR constructor. -/
theorem spRandRestrictLDF_subSpThreeCanonicalFixedTupleRand_eval {d m r : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (ω : SubSpThree F d m)
    (f : LDF F d r) (u : Fin (m + 3) → F) :
    (spRandRestrictLDF ((subSpThreeCanonicalFixedTupleRand xs ω).toSPRand xs) f).eval u =
      (spRestrictLDF (canonicalTupleCommonFlat xs) ω.1 f).eval
        (spActiveParam (canonicalTupleToSubSpParam ω.2.1 u)) := by
  rw [spRandRestrictLDF_eval, spRestrictLDF_eval_spActiveParam,
    subSpThreeCanonicalFixedTupleRand_affineMap_eq_subSpChartPoint]
  rfl

/-- Active-read variable codes for the concrete SP reader.  The active domain
is the sampled chart `R`, and the read point is a chart parameter. -/
abbrev SPRandActiveRead (F : Type*) (d k : ℕ) :=
  SPRand F d k × (Fin (k + 2) → F)

omit [Fintype F] [DecidableEq F] in
local instance spRandDecidableEq {d k : ℕ} :
    DecidableEq (SPRand F d k) :=
  Classical.decEq _

omit [Fintype F] [DecidableEq F] in
local instance spRandActiveReadDecidableEq {d k : ℕ} :
    DecidableEq (SPRandActiveRead F d k) :=
  Classical.decEq _

omit [Fintype F] [DecidableEq F] in
local instance linearActiveReadVarDecidableEq {d k : ℕ} :
    DecidableEq (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F)) :=
  Classical.decEq _

omit [Fintype F] [DecidableEq F] in
/-- The active-first version of the SP consistency equation
`G_R[0] = F[R.basePoint]`. -/
def spRandActiveConsistencyForm {d k : ℕ} (R : SPRand F d k) :
    LinearForm F (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F)) :=
  let active : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) := Sum.inl (R, 0)
  let base : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) := Sum.inr R.basePoint
  { coeff := fun v => if v = active then 1 else if v = base then -1 else 0
    const := 0
    support := {active, base} }

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem spRandActiveConsistencyForm_eval {d k : ℕ} (R : SPRand F d k)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    (spRandActiveConsistencyForm R).eval A =
      A (Sum.inl (R, 0)) - A (Sum.inr R.basePoint) := by
  simp [spRandActiveConsistencyForm, LinearForm.eval, sub_eq_add_neg]

omit [Fintype F] [DecidableEq F] in
theorem spRandActiveConsistencyForm_support_card_le {d k : ℕ} (R : SPRand F d k) :
    (spRandActiveConsistencyForm R).support.card ≤ 2 := by
  simp [spRandActiveConsistencyForm]

/-! ### Subspace-indexed fixed-tuple SP active reader -/

/-- Active-read variable codes for the subspace-indexed fixed-tuple SP reader.
The active domain is the sampled affine subspace `U`, represented by
`SubSpRand`; the read point is a coordinate in the fixed identification chart
`U ≃ F^(m+3)`. -/
abbrev SubSpActiveRead (F : Type*) (d m : ℕ) :=
  SubSpRand F d × (Fin (m + 3) → F)

omit [Fintype F] [DecidableEq F] in
local instance subSpActiveReadDecidableEq {d m : ℕ} :
    DecidableEq (SubSpActiveRead F d m) :=
  Classical.decEq _

omit [Fintype F] [DecidableEq F] in
local instance subSpLinearActiveReadVarDecidableEq {d m : ℕ} :
    DecidableEq (LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F)) :=
  Classical.decEq _

/-- The fixed tuple's chart coordinate in the paper's `U₀ + three directions`
identification.  `xs 0` is the origin of `U₀`; `xs (succ i)` is the `i`-th
one-hot coordinate in the common flat. -/
def subSpFixedTupleParam {m : ℕ} : Fin (m + 1) → SubSpParam F m :=
  Fin.cases ((0 : Fin m → F), (0 : Fin 3 → F))
    (fun i => (fun j : Fin m => if j = i then 1 else 0, (0 : Fin 3 → F)))

/-- The fixed tuple's read coordinate as a single active-domain parameter. -/
def subSpFixedTupleActiveQuery {m : ℕ} (i : Fin (m + 1)) :
    Fin (m + 3) → F :=
  spActiveParam (subSpFixedTupleParam (F := F) i)

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpFixedTupleParam_zero {m : ℕ} :
    subSpFixedTupleParam (F := F) (0 : Fin (m + 1)) =
      ((0 : Fin m → F), (0 : Fin 3 → F)) := by
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpFixedTupleParam_succ {m : ℕ} (i : Fin m) :
    subSpFixedTupleParam (F := F) (Fin.succ i) =
      (fun j : Fin m => if j = i then 1 else 0, (0 : Fin 3 → F)) := by
  rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpFixedTupleActiveQuery_zero {m : ℕ} :
    subSpFixedTupleActiveQuery (F := F) (0 : Fin (m + 1)) =
      (0 : Fin (m + 3) → F) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun r => ?_) j
  · rw [subSpFixedTupleActiveQuery, spActiveParam, subSpFixedTupleParam_zero,
      Fin.append_left]
    rfl
  · rw [subSpFixedTupleActiveQuery, spActiveParam, subSpFixedTupleParam_zero,
      Fin.append_right]
    rfl

omit [Fintype F] [DecidableEq F] in
/-- In the paper chart, the fixed tuple point `xs i` is read at
`subSpFixedTupleParam i`. -/
theorem subSpPoint_canonicalTupleCommonFlat_fixedQuery {d m : ℕ}
    (xs : Fin (m + 1) → Fin d → F) (V : SubSpRand F d)
    (i : Fin (m + 1)) :
    subSpPoint (canonicalTupleCommonFlat xs) V
        (subSpFixedTupleParam (F := F) i).1
        (subSpFixedTupleParam (F := F) i).2 =
      xs i := by
  refine Fin.cases ?zero ?succ i
  · funext a
    simp [subSpPoint, canonicalTupleCommonFlat]
  · intro i
    funext a
    simp [subSpPoint, canonicalTupleCommonFlat]

omit [Fintype F] [DecidableEq F] in
/-- The canonical fixed-tuple one-hot query reads the same tuple coordinate as
the `SubSpThree` fixed-query parameter after chart conversion.
This is the query-coordinate half of the identification of the canonical and the paper SP
charts. -/
@[simp]
theorem canonicalTupleToSubSpParam_activeQuery_eq_subSpFixedTupleParam {m : ℕ}
    (p : SubSpParam F m) (i : Fin (m + 1)) :
    canonicalTupleToSubSpParam p (canonicalSPActiveQuery (F := F) i) =
      subSpFixedTupleParam (F := F) i := by
  refine Fin.cases ?zero ?succ i
  · simp [subSpFixedTupleParam]
  · intro j
    simp [subSpFixedTupleParam]

omit [Fintype F] [DecidableEq F] in
/-- The active-first version of the paper fixed-tuple SP consistency equation
`G_U[φ^U(y)] = F[y]`. -/
def subSpActiveConsistencyForm {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m) :
    LinearForm F (LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F)) :=
  let active : LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F) :=
    Sum.inl (ω.1, subSpThreeParam ω 0)
  let base : LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F) :=
    Sum.inr (subSpThreePt C ω 0)
  { coeff := fun v => if v = active then 1 else if v = base then -1 else 0
    const := 0
    support := {active, base} }

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subSpActiveConsistencyForm_eval {d m : ℕ} (C : CommonFlat F d m)
    (ω : SubSpThree F d m)
    (A : LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F) → F) :
    (subSpActiveConsistencyForm C ω).eval A =
      A (Sum.inl (ω.1, subSpThreeParam ω 0)) -
        A (Sum.inr (subSpThreePt C ω 0)) := by
  simp [subSpActiveConsistencyForm, LinearForm.eval, sub_eq_add_neg]

omit [Fintype F] [DecidableEq F] in
theorem subSpActiveConsistencyForm_support_card_le {d m : ℕ}
    (C : CommonFlat F d m) (ω : SubSpThree F d m) :
    (subSpActiveConsistencyForm C ω).support.card ≤ 2 := by
  simp [subSpActiveConsistencyForm]

/-- The subspace-indexed fixed-tuple SP reader, packaged as a restricted
active-reader whose active domains are the affine subspaces `U ∈ SubSp(R)`,
not the local-reader presentations. -/
def concreteSubSpFixedTupleSPActiveReadData {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Fin (m + 1) → Fin d → F) :
    ActiveReadTupleData
      (spDomain F d s r hsr) (spDomain F (m + 3) s r hsr)
      (SubSpThree F d m) (m + 1)
      (SubSpRand F d) (SubSpActiveRead F d m) (Fin d → F) where
  xs := xs
  readAct := fun q => q.1
  readPoint := fun q => q.2
  readPoint_mem := by
    intro q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun ω => [subSpActiveConsistencyForm (canonicalTupleCommonFlat xs) ω]
  evaluators := fun ω i =>
    LinearForm.varForm (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) i))
  activeEncoding := fun f V => spRestrictLDF (canonicalTupleCommonFlat xs) V f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    rw [subSpActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRestrictLDF_eval_subSpThreeParam
      (canonicalTupleCommonFlat xs) ω (show LDF F d _ from f) 0
  encoding_evaluator := by
    intro f ω i
    rw [LinearForm.varForm_eval]
    change (spRestrictLDF (canonicalTupleCommonFlat xs) ω.1 f).eval
        (subSpFixedTupleActiveQuery (F := F) i) = f.eval (xs i)
    rw [show subSpFixedTupleActiveQuery (F := F) i =
        spActiveParam (subSpFixedTupleParam (F := F) i) from rfl]
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRestrictLDF_eval_spActiveParam]
    rw [subSpPoint_canonicalTupleCommonFlat_fixedQuery]
    rfl

theorem concreteSubSpFixedTupleSPActiveReadData_isErroneous_to_spChartErr_of_activeAssignment
    {d m s r : ℕ} (hsr : s ≤ r) (xs : Fin (m + 1) → Fin d → F)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) (ρ : ℝ)
    (A : LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F) → F)
    (hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inl (V, u)) = (G V).eval u) :
    ((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).isErroneous
        ω ρ A →
      spChartErr (canonicalTupleCommonFlat xs)
        (((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A)
        G ρ ω := by
  rintro ⟨hacc, hbad⟩
  refine ⟨?_, ?_⟩
  · have htest :
        (subSpActiveConsistencyForm (canonicalTupleCommonFlat xs) ω).eval A = 0 := by
      exact hacc (subSpActiveConsistencyForm (canonicalTupleCommonFlat xs) ω) (by
        change subSpActiveConsistencyForm (canonicalTupleCommonFlat xs) ω ∈
          [subSpActiveConsistencyForm (canonicalTupleCommonFlat xs) ω]
        simp)
    have hraw :
        A (Sum.inl (ω.1, subSpThreeParam ω 0)) -
            A (Sum.inr (subSpThreePt (canonicalTupleCommonFlat xs) ω 0)) = 0 := by
      exact (subSpActiveConsistencyForm_eval (canonicalTupleCommonFlat xs) ω A).symm.trans
        htest
    have heq :
        A (Sum.inl (ω.1, subSpThreeParam ω 0)) =
          A (Sum.inr (subSpThreePt (canonicalTupleCommonFlat xs) ω 0)) :=
      sub_eq_zero.mp hraw
    calc
      (G ω.1).eval (subSpThreeParam ω 0)
          = A (Sum.inl (ω.1, subSpThreeParam ω 0)) := (hactive ω.1 (subSpThreeParam ω 0)).symm
      _ = A (Sum.inr (subSpThreePt (canonicalTupleCommonFlat xs) ω 0)) := heq
      _ = ((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A
            (subSpThreePt (canonicalTupleCommonFlat xs) ω 0) := rfl
  · rintro ⟨f, hpermPoint, hrestrict⟩
    have hfperm :
        (spDomain F d s r hsr).IsPermissible ρ
          (((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A)
          f := by
      exact (spDomain_isPermissible_iff d s r hsr ρ
        (((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A)
        f).mpr hpermPoint
    rcases hbad f hfperm with ⟨i, hi⟩
    apply hi
    calc
      ((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).evaluator ω A i
          = A (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) i)) := by
            simp [ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader,
              concreteSubSpFixedTupleSPActiveReadData]
      _ = (G ω.1).eval (subSpFixedTupleActiveQuery (F := F) i) :=
            hactive ω.1 (subSpFixedTupleActiveQuery (F := F) i)
      _ = f.eval (subSpPoint (canonicalTupleCommonFlat xs) ω.1
            (subSpFixedTupleParam (F := F) i).1
            (subSpFixedTupleParam (F := F) i).2) := by
            rw [subSpFixedTupleActiveQuery]
            exact (hrestrict (subSpFixedTupleParam (F := F) i)).symm
      _ = f.eval (xs i) := by
            rw [subSpPoint_canonicalTupleCommonFlat_fixedQuery]

/-- The subspace-indexed fixed-tuple SP active-reader satisfies restricted
soundness from the §4.2 chart-error bound. -/
theorem concreteSubSpFixedTupleSPActiveReadData_activeSound_of_spChartErr_bound
    {d m s r : ℕ} (hsr : s ≤ r) (xs : Fin (m + 1) → Fin d → F) {ρ ε : ℝ}
    (hchart : ∀ G : SubSpRand F d → LDF F (m + 3) r,
      ∀ a : (Fin d → F) → F,
        Probability.eventProb (fun ω : SubSpThree F d m =>
          spChartErr (canonicalTupleCommonFlat xs) a G ρ ω) ≤ ε) :
    (concreteSubSpFixedTupleSPActiveReadData hsr xs).ActiveSound ρ ε := by
  intro A hA
  rcases hA with ⟨G, aux, hA⟩
  have hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inl (V, u)) = (G V).eval u := by
    intro V u
    rw [hA]
    rfl
  exact (Probability.eventProb_mono (fun ω hω =>
    concreteSubSpFixedTupleSPActiveReadData_isErroneous_to_spChartErr_of_activeAssignment
      hsr xs G ω ρ A hactive hω)).trans
    (hchart G (((concreteSubSpFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A))

/-! ### Shared subspace-indexed fixed-tuple SP active-reader family -/

/-- The subspace-indexed fixed-tuple SP active-reader, shared over a family of
target tuples.  The equation index chooses the target tuple `xs e`; active
domains are the sampled affine subspaces `U ∈ SubSp(R)`, matching the
Subspace-vs-Point reader of §4.2. -/
def concreteSubSpFixedTupleSPSharedActiveReadFamily {Eq : Type}
    {d m s r : ℕ} (hsr : s ≤ r) (xs : Eq → Fin (m + 1) → Fin d → F) :
    SharedActiveReadTupleFamily
      (spDomain F d s r hsr) (spDomain F (m + 3) s r hsr)
      Eq (SubSpThree F d m) (m + 1)
      (Eq × SubSpRand F d) (SubSpActiveRead F d m) (Fin d → F) where
  xs := xs
  readAct := fun e q => (e, q.1)
  readPoint := fun _ q => q.2
  readPoint_mem := by
    intro _ q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun e ω => [subSpActiveConsistencyForm (canonicalTupleCommonFlat (xs e)) ω]
  evaluators := fun _ ω i =>
    LinearForm.varForm (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) i))
  activeEncoding := fun f q => spRestrictLDF (canonicalTupleCommonFlat (xs q.1)) q.2 f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f e ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    rw [subSpActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRestrictLDF_eval_subSpThreeParam
      (canonicalTupleCommonFlat (xs e)) ω (show LDF F d _ from f) 0
  encoding_evaluator := by
    intro f e ω i
    rw [LinearForm.varForm_eval]
    change (spRestrictLDF (canonicalTupleCommonFlat (xs e)) ω.1 f).eval
        (subSpFixedTupleActiveQuery (F := F) i) = f.eval (xs e i)
    rw [show subSpFixedTupleActiveQuery (F := F) i =
        spActiveParam (subSpFixedTupleParam (F := F) i) from rfl]
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRestrictLDF_eval_spActiveParam]
    rw [subSpPoint_canonicalTupleCommonFlat_fixedQuery]
    rfl

/-- Shared-family erroneous SP local readers project to the pointwise
chart-error event for the selected equation fiber. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_isErroneous_to_spChartErr
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (G : SubSpRand F d → LDF F (m + 3) r)
    (ω : SubSpThree F d m) (ρ : ℝ)
    (A : LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F) → F)
    (hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inl (V, u)) = (G V).eval u) :
    ConcreteTupleReader.isErroneous
        (((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).toData e).toActiveReader)
        ω ρ A →
      spChartErr (canonicalTupleCommonFlat (xs e))
        (((concreteSubSpFixedTupleSPActiveReadData hsr (xs e)).toActiveReader).domainAssignment A)
        G ρ ω := by
  intro herr
  have hpoint :
      ((concreteSubSpFixedTupleSPActiveReadData hsr (xs e)).toActiveReader).isErroneous
        ω ρ A := by
    change (((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).toData e).toActiveReader).isErroneous
      ω ρ A
    exact herr
  exact concreteSubSpFixedTupleSPActiveReadData_isErroneous_to_spChartErr_of_activeAssignment
    hsr (xs e) G ω ρ A hactive hpoint

/-- Pointwise active soundness for the shared subspace-indexed SP family from the
same `spChartErr` bound used by each fixed-tuple reader. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_spChartErr_bound
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) {ρ ε : ℝ}
    (hchart : ∀ e : Eq, ∀ G : SubSpRand F d → LDF F (m + 3) r,
      ∀ a : (Fin d → F) → F,
        Probability.eventProb (fun ω : SubSpThree F d m =>
          spChartErr (canonicalTupleCommonFlat (xs e)) a G ρ ω) ≤ ε) :
    ∀ e : Eq,
      ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).toData e).ActiveSound
        ρ ε := by
  intro e A hA
  rcases hA with ⟨G, _, hA⟩
  have hactive :
      ∀ (V : SubSpRand F d) (u : Fin (m + 3) → F),
        A (Sum.inl (V, u)) = (G (e, V)).eval u := by
    intro V u
    rw [hA]
    rfl
  exact (Probability.eventProb_mono (fun ω hω =>
    concreteSubSpFixedTupleSPSharedActiveReadFamily_isErroneous_to_spChartErr
      hsr xs e (fun V => G (e, V)) ω ρ A hactive hω)).trans
    (hchart e (fun V => G (e, V))
      (((concreteSubSpFixedTupleSPActiveReadData hsr (xs e)).toActiveReader).domainAssignment A))

/-- The shared subspace-indexed SP family has one consistency test for every
equation and local sample. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_localTests
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (ω : SubSpThree F d m) :
    (concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω =
      [subSpActiveConsistencyForm (canonicalTupleCommonFlat (xs e)) ω] := by
  rfl

/-- Uniform local-test count for the shared subspace-indexed SP family. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_localTests_length_le
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (ω : SubSpThree F d m) :
    ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω).length ≤
      1 := by
  rw [concreteSubSpFixedTupleSPSharedActiveReadFamily_localTests]
  simp

/-- Uniform local-test support bound for the shared subspace-indexed SP family. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_localTest_support_card
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (ω : SubSpThree F d m)
    (L : LinearForm F (LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F)))
    (hL : L ∈ (concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω) :
    L.support.card ≤ 2 := by
  rw [concreteSubSpFixedTupleSPSharedActiveReadFamily_localTests] at hL
  have hL' : L = subSpActiveConsistencyForm (canonicalTupleCommonFlat (xs e)) ω :=
    List.mem_singleton.mp hL
  rw [hL']
  exact subSpActiveConsistencyForm_support_card_le (canonicalTupleCommonFlat (xs e)) ω

/-- Evaluator readout for the shared subspace-indexed SP family. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_evaluator
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (ω : SubSpThree F d m) (i : Fin (m + 1)) :
    (concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).evaluators e ω i =
      LinearForm.varForm (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) i)) := by
  rfl

/-- Uniform evaluator support bound for the shared subspace-indexed SP family. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_evaluator_support_card
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq)
    (ω : SubSpThree F d m) (i : Fin (m + 1)) :
    ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).evaluators e ω i).support.card =
      1 := by
  rw [concreteSubSpFixedTupleSPSharedActiveReadFamily_evaluator]
  change ({Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) i)} :
    Finset (LinearActiveReadVar (SubSpActiveRead F d m) (Fin d → F))).card = 1
  exact Finset.card_singleton _

/-- The shared subspace-indexed SP family uses the old-domain point itself as the
auxiliary variable representing that old-domain table entry. -/
theorem concreteSubSpFixedTupleSPSharedActiveReadFamily_domainVarAux
    {Eq : Type} {d m s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin (m + 1) → Fin d → F) (e : Eq) (x : Fin d → F) :
    ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).toData e).domainVarAux x =
      x := by
  rfl

/-! ### Positive-arity fixed tuples

The paper states the SP reader for a tuple of `k` active points.  The
`SubSpThree` chart proof above indexes the common flat by `m + 1` tuple points,
with active domain dimension `m + 3`.  For every nonempty tuple, `m = k - 1`
gives the paper's active dimension `k + 2`; the definitions below package this
cast once so product-check tuples can use their natural arity. -/

/-- The shared subspace-indexed SP family for an arbitrary nonempty tuple arity
`k`, implemented through the `SubSpThree` presentation with
`m = k - 1`. -/
def concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily {Eq : Type}
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) :
    SharedActiveReadTupleFamily
      (spDomain F d s r hsr) (spDomain F ((k - 1) + 3) s r hsr)
      Eq (SubSpThree F d (k - 1)) k
      (Eq × SubSpRand F d) (SubSpActiveRead F d (k - 1)) (Fin d → F) where
  xs := xs
  readAct := fun e q => (e, q.1)
  readPoint := fun _ q => q.2
  readPoint_mem := by
    intro _ q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun e ω =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    [subSpActiveConsistencyForm
      (canonicalTupleCommonFlat
        (fun j : Fin ((k - 1) + 1) => xs e (Fin.cast hks j))) ω]
  evaluators := fun _ ω i =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    LinearForm.varForm
      (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i)))
  activeEncoding := fun f q =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    spRestrictLDF
      (canonicalTupleCommonFlat
        (fun j : Fin ((k - 1) + 1) => xs q.1 (Fin.cast hks j))) q.2 f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f e ω L hL
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    let xsPred : Fin ((k - 1) + 1) → Fin d → F :=
      fun j => xs e (Fin.cast hks j)
    simp only [List.mem_singleton] at hL
    subst L
    rw [subSpActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRestrictLDF_eval_subSpThreeParam
      (canonicalTupleCommonFlat xsPred) ω (show LDF F d _ from f) 0
  encoding_evaluator := by
    intro f e ω i
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    let xsPred : Fin ((k - 1) + 1) → Fin d → F :=
      fun j => xs e (Fin.cast hks j)
    rw [LinearForm.varForm_eval]
    change (spRestrictLDF (canonicalTupleCommonFlat xsPred) ω.1 f).eval
        (subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i)) =
      f.eval (xs e i)
    rw [show subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i) =
        spActiveParam (subSpFixedTupleParam (F := F) (Fin.cast hks.symm i)) from rfl]
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRestrictLDF_eval_spActiveParam]
    rw [subSpPoint_canonicalTupleCommonFlat_fixedQuery]
    simp [xsPred]

/-- The positive-arity shared `SubSpThree` SP family has one consistency test
for every equation and local sample. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) :
    (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).localTests e ω =
      let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
      [subSpActiveConsistencyForm
        (canonicalTupleCommonFlat
          (fun j : Fin ((k - 1) + 1) => xs e (Fin.cast hks j))) ω] := by
  rfl

/-- Uniform local-test count for the positive-arity shared `SubSpThree` SP
family. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests_length_le
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) :
    ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).localTests e ω).length ≤
      1 := by
  rw [concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests]
  simp

/-- Uniform local-test support bound for the positive-arity shared
`SubSpThree` SP family. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTest_support_card
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1))
    (L : LinearForm F
      (LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F)))
    (hL : L ∈
      (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).localTests e ω) :
    L.support.card ≤ 2 := by
  rw [concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests] at hL
  simp only [List.mem_singleton] at hL
  subst L
  exact subSpActiveConsistencyForm_support_card_le
    (canonicalTupleCommonFlat
      (fun j : Fin ((k - 1) + 1) =>
        xs e (Fin.cast (Nat.succ_pred_eq_of_pos hk) j))) ω

/-- Evaluator readout for the positive-arity shared `SubSpThree` SP family. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) (i : Fin k) :
    (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).evaluators e ω i =
      let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
      LinearForm.varForm
        (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i))) := by
  rfl

/-- Uniform evaluator support bound for the positive-arity shared `SubSpThree`
SP family. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator_support_card
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) (i : Fin k) :
    ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).evaluators e ω i).support.card =
      1 := by
  rw [concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator]
  change (insert (Sum.inl
    (ω.1, subSpFixedTupleActiveQuery (F := F)
      (Fin.cast (Nat.succ_pred_eq_of_pos hk).symm i)))
      (∅ : Finset
        (LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F)))).card = 1
  exact Finset.card_singleton _

/-- The positive-arity shared `SubSpThree` SP family uses the old-domain point
itself as the auxiliary variable in every fiber. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_domainVarAux
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq) (x : Fin d → F) :
    ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).toData e).domainVarAux x =
      x := by
  rfl

/-- The inner tuple of old-active-domain points used to compose one
positive-arity `SubSpThree` SP local reader.  The first point is the
consistency point checked by the local test, and the remaining `k` points are
the evaluator query points. This is exactly the uniformization step in
DFKRS §4.5 for the concrete §4.2 SP base reader. -/
def concretePositiveAritySubSpFixedTupleSPSharedInnerXs
    {d k : ℕ} (hk : 0 < k) (ω : SubSpThree F d (k - 1)) :
    Fin (k + 1) → Fin ((k - 1) + 3) → F :=
  Fin.cases (subSpThreeParam ω 0)
    (fun i : Fin k =>
      subSpFixedTupleActiveQuery (F := F)
        (Fin.cast (Nat.succ_pred_eq_of_pos hk).symm i))

/-- The old active domain selected by a positive-arity `SubSpThree` SP local
reader. -/
def concretePositiveAritySubSpFixedTupleSPSharedOuterAct
    {Eq : Type} {d k : ℕ} (_hk : 0 < k) (e : Eq)
    (ω : SubSpThree F d (k - 1)) :
    Eq × SubSpRand F d :=
  (e, ω.1)

/-- Every active read touched by a positive-arity `SubSpThree` SP local reader
is one of the points in
`concretePositiveAritySubSpFixedTupleSPSharedInnerXs`: either the consistency
point, or one of the evaluator tuple points. -/
theorem concretePositiveAritySubSpFixedTupleSPShared_outerReadUsed_exists_innerIndex
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) (read : SubSpActiveRead F d (k - 1))
    (hused :
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        hk hsr xs).toData e).outerReadUsed ω read) :
    ∃ i : Fin (k + 1),
      concretePositiveAritySubSpFixedTupleSPSharedInnerXs
          (F := F) hk ω i = read.2 ∧
        read.1 = ω.1 := by
  classical
  unfold ActiveReadTupleData.outerReadUsed at hused
  rcases hused with htest | heval
  · rcases htest with ⟨L, hL, hsupport⟩
    change L ∈
      (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F) hk hsr xs).localTests e ω at hL
    rw [concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests] at hL
    simp only [List.mem_singleton] at hL
    subst L
    have hread : read = (ω.1, subSpThreeParam ω 0) := by
      simpa [subSpActiveConsistencyForm] using hsupport
    refine ⟨0, ?_, ?_⟩
    · simp [concretePositiveAritySubSpFixedTupleSPSharedInnerXs, hread]
    · simp [hread]
  · rcases heval with ⟨i, hsupport⟩
    change Sum.inl read ∈
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F) hk hsr xs).evaluators e ω i).support at hsupport
    rw [concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator] at hsupport
    have hread :
        read =
          (ω.1,
            subSpFixedTupleActiveQuery (F := F)
              (Fin.cast (Nat.succ_pred_eq_of_pos hk).symm i)) := by
      simpa [LinearForm.varForm] using hsupport
    refine ⟨Fin.succ i, ?_, ?_⟩
    · simp [concretePositiveAritySubSpFixedTupleSPSharedInnerXs, hread]
    · simp [hread]

/-- The concrete §4.5 read-index function for the positive-arity
`SubSpThree` SP family. It is defined by the preceding support-classification
lemma, so it only indexes active reads that the sampled outer local reader
touches. -/
noncomputable def concretePositiveAritySubSpFixedTupleSPSharedReadIndex
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1)) :
    {read : SubSpActiveRead F d (k - 1) //
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        hk hsr xs).toData e).outerReadUsed ω read} → Fin (k + 1) :=
  fun read =>
    Classical.choose
      (concretePositiveAritySubSpFixedTupleSPShared_outerReadUsed_exists_innerIndex
        (F := F) hk hsr xs e ω read.1 read.2)

/-- The concrete read index points to the old-active-domain coordinate
of the touched outer active read. -/
theorem concretePositiveAritySubSpFixedTupleSPShared_readIndex_point
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1))
    (read :
      {read : SubSpActiveRead F d (k - 1) //
        ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
          hk hsr xs).toData e).outerReadUsed ω read}) :
    concretePositiveAritySubSpFixedTupleSPSharedInnerXs
        (F := F) hk ω
        (concretePositiveAritySubSpFixedTupleSPSharedReadIndex
          (F := F) hk hsr xs e ω read) =
      (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F) hk hsr xs).readPoint e read.1 := by
  classical
  change
    concretePositiveAritySubSpFixedTupleSPSharedInnerXs
        (F := F) hk ω
        (concretePositiveAritySubSpFixedTupleSPSharedReadIndex
          (F := F) hk hsr xs e ω read) =
      read.1.2
  exact
    (Classical.choose_spec
      (concretePositiveAritySubSpFixedTupleSPShared_outerReadUsed_exists_innerIndex
        (F := F) hk hsr xs e ω read.1 read.2)).1

/-- The active domain of every touched outer active read is the local reader's
selected old active domain. -/
theorem concretePositiveAritySubSpFixedTupleSPShared_readIndex_act
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : SubSpThree F d (k - 1))
    (read : SubSpActiveRead F d (k - 1))
    (hused :
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        hk hsr xs).toData e).outerReadUsed ω read) :
    (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F) hk hsr xs).readAct e read =
      concretePositiveAritySubSpFixedTupleSPSharedOuterAct
        (F := F) hk e ω := by
  classical
  change (e, read.1) = (e, ω.1)
  rw [
    (Classical.choose_spec
      (concretePositiveAritySubSpFixedTupleSPShared_outerReadUsed_exists_innerIndex
        (F := F) hk hsr xs e ω read hused)).2]

/-- Active soundness transfers from the `m + 1` `SubSpThree` fixed-tuple
reader to the positive-arity presentation `k`, with `m = k - 1`.

This is the only arity bookkeeping needed for product-check tuples: a bad
output at `i : Fin k` is the same bad output at the transported index
`Fin.cast ((k - 1) + 1 = k).symm i`. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_predSound
    {Eq : Type} {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) {ρ ε : ℝ}
    (hsound :
      ∀ e : Eq,
        ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr
          (fun e : Eq =>
            let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
            fun j : Fin ((k - 1) + 1) => xs e (Fin.cast hks j))).toData e).ActiveSound
          ρ ε) :
    ∀ e : Eq,
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).toData e).ActiveSound
        ρ ε := by
  classical
  intro e A hA
  let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
  let xsPred : Eq → Fin ((k - 1) + 1) → Fin d → F :=
    fun e j => xs e (Fin.cast hks j)
  let Rold :=
    concreteSubSpFixedTupleSPSharedActiveReadFamily (F := F) hsr xsPred
  let Rnew :=
    concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
      (F := F) hk hsr xs
  have hAold : (Rold.toData e).ActiveAssignment A := by
    simpa [Rold, xsPred, Rnew,
      concreteSubSpFixedTupleSPSharedActiveReadFamily,
      concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily,
      SharedActiveReadTupleFamily.toData,
      ActiveReadTupleData.ActiveAssignment] using hA
  have hold := hsound e A hAold
  refine (Probability.eventProb_mono (fun ω hω => ?_)).trans hold
  rcases hω with ⟨hacc, hbad⟩
  refine ⟨?_, ?_⟩
  · change ((Rnew.toData e).toActiveReader).accepts ω A
    exact hacc
  · intro f hf
    have hfnew :
        (spDomain F d s r hsr).IsPermissible ρ
          ((Rnew.toData e).toActiveReader.domainAssignment A) f := by
      change (spDomain F d s r hsr).IsPermissible ρ
        ((Rold.toData e).toActiveReader.domainAssignment A) f at hf
      exact hf
    rcases hbad f hfnew with ⟨i, hi⟩
    refine ⟨Fin.cast hks.symm i, ?_⟩
    simpa [Rold, xsPred, Rnew, ConcreteTupleReader.evaluator,
      concreteSubSpFixedTupleSPSharedActiveReadFamily,
      concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily,
      SharedActiveReadTupleFamily.toData,
      ActiveReadTupleData.toActiveReader] using hi

/-- The statement of DFKRS Lemma 4.2 for the shared subspace-indexed fixed-tuple SP reader,
in the restricted-reader form used by the CR constructor: there are constants `C > 0` and
`c ≥ 2` such that, for every ambient dimension `n + 1` with `n ≥ 2`, every tuple family `xs`
and every `ρ ∈ (0, 1]` with `C · rs97ErrorScalePlus (n + 1) r c < ρ`, `1/|F| ≤ ρ^{1/3}` and
`r/|F| ≤ ρ²/4`, each fiber reader is active-sound at `(ρ, C ρ^{1/3} + claim413PlaneSlack F)`.
-/
def concreteSubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (C c : ℝ) : Prop :=
  0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {Eq : Type} {m s r : ℕ} (hsr : s ≤ r)
      (xs : Eq → Fin (m + 1) → Fin (n + 1) → F)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      ∀ e : Eq,
        ((concreteSubSpFixedTupleSPSharedActiveReadFamily hsr xs).toData e).ActiveSound
          ρ (C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F)

/-- The corresponding bound for some choice of soundness constants. -/
def concreteSubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ, concreteSubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants F C c

/-- A concrete pair of constants for the positive-arity shared fixed-tuple SP
Lemma 4.2 statement.  Naming the constants lets the main theorem's
large-field regime be stated against the Lemma 4.2 constants themselves,
not an unrelated existential pair. -/
def concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (C c : ℝ) : Prop :=
  0 < C ∧ 2 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {Eq : Type} {k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
      (xs : Eq → Fin k → Fin (n + 1) → F)
      (ρ : ℝ), 0 < ρ → ρ ≤ 1 → 0 < (Fintype.card F : ℝ) →
      C * RazSafra.rs97ErrorScalePlus (F := F) (n + 1) r c < ρ →
      1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3) →
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4 →
      ∀ e : Eq,
        ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).toData e).ActiveSound
          ρ (C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F)

/-- The statement of DFKRS Lemma 4.2 for shared subspace-indexed fixed tuples of an
arbitrary nonempty arity `k`, matching the product-check tuples: the statement
`concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants`
holds for some constants `C`, `c`. -/
def concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundness
    (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C c : ℝ,
    concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
      F C c

/-- The subspace-indexed fixed-tuple SP active-reader for an arbitrary nonempty
tuple arity `k`, in the one-reader `ActiveReadTupleData` form used by the
§4.5 composition constructor.  This is the pointwise counterpart of
`concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily`: local samples are
`SubSpThree` presentations of the sampled active subspace, and active tables are
keyed by the subspace itself rather than by a canonical chart presentation. -/
def concretePositiveAritySubSpFixedTupleSPActiveReadData
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) :
    ActiveReadTupleData
      (spDomain F d s r hsr) (spDomain F ((k - 1) + 3) s r hsr)
      (SubSpThree F d (k - 1)) k
      (SubSpRand F d) (SubSpActiveRead F d (k - 1)) (Fin d → F) where
  xs := xs
  readAct := fun q => q.1
  readPoint := fun q => q.2
  readPoint_mem := by
    intro q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun ω =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    [subSpActiveConsistencyForm
      (canonicalTupleCommonFlat
        (fun j : Fin ((k - 1) + 1) => xs (Fin.cast hks j))) ω]
  evaluators := fun ω i =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    LinearForm.varForm
      (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i)))
  activeEncoding := fun f V =>
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    spRestrictLDF
      (canonicalTupleCommonFlat
        (fun j : Fin ((k - 1) + 1) => xs (Fin.cast hks j))) V f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f ω L hL
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    let xsPred : Fin ((k - 1) + 1) → Fin d → F :=
      fun j => xs (Fin.cast hks j)
    simp only [List.mem_singleton] at hL
    subst L
    rw [subSpActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRestrictLDF_eval_subSpThreeParam
      (canonicalTupleCommonFlat xsPred) ω (show LDF F d _ from f) 0
  encoding_evaluator := by
    intro f ω i
    let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
    let xsPred : Fin ((k - 1) + 1) → Fin d → F :=
      fun j => xs (Fin.cast hks j)
    rw [LinearForm.varForm_eval]
    change (spRestrictLDF (canonicalTupleCommonFlat xsPred) ω.1 f).eval
        (subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i)) =
      f.eval (xs i)
    rw [show subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i) =
        spActiveParam (subSpFixedTupleParam (F := F) (Fin.cast hks.symm i)) from rfl]
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRestrictLDF_eval_spActiveParam]
    rw [subSpPoint_canonicalTupleCommonFlat_fixedQuery]
    simp [xsPred]

/-- The pointwise positive-arity `SubSpThree` SP active-reader has one
consistency equation for every local sample. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1)) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).localTests ω =
      let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
      [subSpActiveConsistencyForm
        (canonicalTupleCommonFlat
          (fun j : Fin ((k - 1) + 1) => xs (Fin.cast hks j))) ω] := by
  rfl

/-- Uniform local-test count for the pointwise positive-arity `SubSpThree`
SP active-reader. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests_length_le
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1)) :
    ((concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).localTests ω).length ≤
      1 := by
  rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests]
  simp

/-- Uniform local-test support bound for the pointwise positive-arity
`SubSpThree` SP active-reader. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_localTest_support_card
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1))
    (L : LinearForm F
      (LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F)))
    (hL : L ∈
      (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).localTests ω) :
    L.support.card ≤ 2 := by
  rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests] at hL
  simp only [List.mem_singleton] at hL
  subst L
  exact subSpActiveConsistencyForm_support_card_le
    (canonicalTupleCommonFlat
      (fun j : Fin ((k - 1) + 1) =>
        xs (Fin.cast (Nat.succ_pred_eq_of_pos hk) j))) ω

/-- Any active read mentioned by the pointwise positive-arity `SubSpThree`
local consistency equation is on the sampled subspace. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_mem_localTest_support_active
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1))
    {L : LinearForm F
      (LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F))}
    (hL : L ∈
      (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).localTests ω)
    {read : SubSpActiveRead F d (k - 1)}
    (hread : Sum.inl read ∈ L.support) :
    read.1 = ω.1 := by
  rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests] at hL
  simp only [List.mem_singleton] at hL
  subst L
  have hread_eq : read = (ω.1, subSpThreeParam ω 0) := by
    simpa [subSpActiveConsistencyForm] using hread
  exact congrArg Prod.fst hread_eq

/-- Evaluator readout for the pointwise positive-arity `SubSpThree`
SP active-reader. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1)) (i : Fin k) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).evaluators ω i =
      let hks : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos hk
      LinearForm.varForm
        (Sum.inl (ω.1, subSpFixedTupleActiveQuery (F := F) (Fin.cast hks.symm i))) := by
  rfl

/-- The pointwise positive-arity `SubSpThree` evaluator mentions exactly the
active read on the sampled subspace and the corresponding fixed-tuple query. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_mem_evaluator_support
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1)) (i : Fin k)
    {v : LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F)}
    (hv :
      v ∈ ((concretePositiveAritySubSpFixedTupleSPActiveReadData
        hk hsr xs).evaluators ω i).support) :
    v =
      Sum.inl (ω.1,
        subSpFixedTupleActiveQuery (F := F)
          (Fin.cast (Nat.succ_pred_eq_of_pos hk).symm i)) := by
  rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator] at hv
  simpa [LinearForm.varForm] using hv

/-- Uniform evaluator support bound for the pointwise positive-arity
`SubSpThree` SP active-reader. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator_support_card
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (ω : SubSpThree F d (k - 1)) (i : Fin k) :
    ((concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).evaluators ω i).support.card =
      1 := by
  rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator]
  change (insert (Sum.inl
    (ω.1, subSpFixedTupleActiveQuery (F := F)
      (Fin.cast (Nat.succ_pred_eq_of_pos hk).symm i)))
      (∅ : Finset
        (LinearActiveReadVar (SubSpActiveRead F d (k - 1)) (Fin d → F)))).card = 1
  exact Finset.card_singleton _

/-- The pointwise positive-arity `SubSpThree` SP active-reader uses the
old-domain point itself as its auxiliary variable. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_domainVarAux
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) (x : Fin d → F) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).domainVarAux x =
      x := by
  rfl

/-- Pointwise positive-arity `SubSpThree` SP soundness follows from the
shared-family Lemma 4.2 statement by instantiating the equation index with one
fiber.  This keeps the active-table indexing by sampled
subspace and adds no extra sampler or soundness hypothesis. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_activeSound_of_shared
    {d k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) {ρ ε : ℝ}
    (hshared :
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (Eq := PUnit) hk hsr (fun _ : PUnit => xs)).toData PUnit.unit).ActiveSound
        ρ ε) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).ActiveSound
      ρ ε := by
  classical
  intro A hA
  let Rpoint := concretePositiveAritySubSpFixedTupleSPActiveReadData
    (F := F) hk hsr xs
  let Rshared :=
    (concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
      (F := F) (Eq := PUnit) hk hsr (fun _ : PUnit => xs)).toData PUnit.unit
  have hAshared : Rshared.ActiveAssignment A := by
    rcases hA with ⟨active, aux, hA⟩
    refine ⟨fun q : PUnit × SubSpRand F d => active q.2, aux, ?_⟩
    intro v
    have hv := hA v
    cases v with
    | inl q =>
        simpa [Rpoint, Rshared,
          concretePositiveAritySubSpFixedTupleSPActiveReadData,
          concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily,
          SharedActiveReadTupleFamily.toData, activeReadEncoding] using hv
    | inr x =>
        simpa [Rpoint, Rshared,
          concretePositiveAritySubSpFixedTupleSPActiveReadData,
          concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily,
          SharedActiveReadTupleFamily.toData, activeReadEncoding] using hv
  have hbound := hshared A hAshared
  refine (Probability.eventProb_mono (fun ω hω => ?_)).trans hbound
  change Rshared.toActiveReader.isErroneous ω ρ A
  exact hω

/-- The same positive-arity Lemma 4.2 statement with the ambient dimension stated
directly as `3 ≤ d`, rather than as `d = n + 1` with `2 ≤ n`.  This is the
form used by the CR constructor, where the ambient dimension is a given `d`. -/
theorem concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_dim_ge_three
    {C c : ℝ}
    (hconstants :
      concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    {d : ℕ} (hd : 3 ≤ d)
    {Eq : Type} {k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) d r c < ρ)
    (hrawLoss : 1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3))
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4) :
    ∀ e : Eq,
      ((concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily hk hsr xs).toData e).ActiveSound
        ρ (C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) := by
  rcases hconstants with ⟨_, _, hbase⟩
  cases d with
  | zero =>
      omega
  | succ n =>
      have hn : 2 ≤ n := by
        omega
      exact hbase n hn hk hsr xs ρ hρ_pos hρ_le hF
        hthreshold hrawLoss hfield

/-- Pointwise positive-arity `SubSpThree` SP soundness in the ambient-dimension
form needed by the §4.5 CR composition.  The constants are exactly the
Lemma 4.2 constants used by the shared product-check base reader. -/
theorem concretePositiveAritySubSpFixedTupleSPActiveReadData_activeSound_of_dim_ge_three
    {C c : ℝ}
    (hconstants :
      concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    {d : ℕ} (hd : 3 ≤ d)
    {k s r : ℕ} (hk : 0 < k) (hsr : s ≤ r)
    (xs : Fin k → Fin d → F)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hF : 0 < (Fintype.card F : ℝ))
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) d r c < ρ)
    (hrawLoss : 1 / (Fintype.card F : ℝ) ≤ ρ ^ ((1 : ℝ) / 3))
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ ^ (2 : ℕ) / 4) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData hk hsr xs).ActiveSound
      ρ (C * ρ ^ ((1 : ℝ) / 3) + Claims.claim413PlaneSlack F) := by
  have hshared :=
    concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_dim_ge_three
      (F := F) hconstants hd hk hsr (fun _ : PUnit => xs) ρ
      hρ_pos hρ_le hF hthreshold hrawLoss hfield PUnit.unit
  exact concretePositiveAritySubSpFixedTupleSPActiveReadData_activeSound_of_shared
    hk hsr xs hshared

/-- The canonical fixed-tuple SP reader, packaged as a concrete restricted
active-reader with active domain `F^(k+2)` and degree parameters `s,r`. -/
def concreteCanonicalFixedTupleSPActiveReadData {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Fin k → Fin d → F) :
    ActiveReadTupleData
      (spDomain F d s r hsr) (spDomain F (k + 2) s r hsr)
      (CanonicalFixedTupleSPRand F d) k
      (SPRand F d k) (SPRandActiveRead F d k) (Fin d → F) where
  xs := xs
  readAct := fun q => q.1
  readPoint := fun q => q.2
  readPoint_mem := by
    intro q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun ω => [spRandActiveConsistencyForm (ω.toSPRand xs)]
  evaluators := fun ω i =>
    LinearForm.varForm (Sum.inl (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i))
  activeEncoding := fun f R => spRandRestrictLDF R f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    rw [spRandActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRandRestrictLDF_zero (ω.toSPRand xs) (show LDF F d _ from f)
  encoding_evaluator := by
    intro f ω i
    rw [LinearForm.varForm_eval]
    change (spRandRestrictLDF (ω.toSPRand xs) f).eval
        ((ω.toSPRand xs).activeQueries i) = f.eval (xs i)
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRandRestrictLDF_eval]
    change f.eval ((ω.toSPRand xs).activePoint i) = f.eval (xs i)
    rw [CanonicalFixedTupleSPRand.activePoint (F := F) xs ω i]

theorem concreteCanonicalFixedTupleSPActiveReadData_localTests
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) :
    (concreteCanonicalFixedTupleSPActiveReadData hsr xs).localTests ω =
      [spRandActiveConsistencyForm (ω.toSPRand xs)] := by
  rfl

theorem concreteCanonicalFixedTupleSPActiveReadData_evaluator
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    (concreteCanonicalFixedTupleSPActiveReadData hsr xs).evaluators ω i =
      LinearForm.varForm (Sum.inl (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i)) := by
  rfl

theorem concreteCanonicalFixedTupleSPActiveReadData_localTest_support_card
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (L : LinearForm F (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F)))
    (hL : L ∈ (concreteCanonicalFixedTupleSPActiveReadData hsr xs).localTests ω) :
    L.support.card ≤ 2 := by
  change L ∈ [spRandActiveConsistencyForm (ω.toSPRand xs)] at hL
  have hL' : L = spRandActiveConsistencyForm (ω.toSPRand xs) := List.mem_singleton.mp hL
  rw [hL']
  exact spRandActiveConsistencyForm_support_card_le (ω.toSPRand xs)

theorem concreteCanonicalFixedTupleSPActiveReadData_evaluator_support_card
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).evaluators ω i).support.card = 1 := by
  rw [concreteCanonicalFixedTupleSPActiveReadData_evaluator]
  change ({Sum.inl (ω.toSPRand xs, (ω.toSPRand xs).activeQueries i)} :
    Finset (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F))).card = 1
  exact Finset.card_singleton _

/-- One active-first canonical fixed-tuple SP local reader touches at most
`2 * (k + 1)` variables. -/
theorem concreteCanonicalFixedTupleSPActiveReadData_localReaderSupport_card_le
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) :
    (((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).localReaderSupport
      ω).card ≤ (1 + k) * 2 := by
  exact ConcreteTupleReader.localReaderSupport_card_le
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader) ω
    (by
      change ([spRandActiveConsistencyForm (ω.toSPRand xs)]).length ≤ 1
      simp)
    (fun L hL =>
      concreteCanonicalFixedTupleSPActiveReadData_localTest_support_card hsr xs ω L hL)
    (fun i => by
      change ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).evaluators
        ω i).support.card ≤ 2
      rw [concreteCanonicalFixedTupleSPActiveReadData_evaluator_support_card hsr xs ω i]
      simp)

/-! ### Soundness transfer from the base-left concrete SP reader orientation -/

omit [Fintype F] in
/-- Convert an active-first assignment to the variable orientation of the SP concrete
reader of `PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader`, where auxiliary/base variables
are on the left and active reads are on the right. -/
def activeFirstToSPConcreteAssignment {d k : ℕ}
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    FixedTupleSPConcreteVar F d k → F
  | Sum.inl x => A (Sum.inr x)
  | Sum.inr q => A (Sum.inl q)

omit [Fintype F] [DecidableEq F] in
theorem spRandActiveConsistencyForm_eval_activeFirstToSPConcreteAssignment
    {d k : ℕ} (R : SPRand F d k)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    (spRandActiveConsistencyForm R).eval A =
      (spRandConsistencyForm R).eval (activeFirstToSPConcreteAssignment A) := by
  rw [spRandActiveConsistencyForm_eval, spRandConsistencyForm_eval]
  rfl

theorem concreteCanonicalFixedTupleSPActiveReadData_accepts_iff_oldReader
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).accepts ω A ↔
      (concreteCanonicalFixedTupleSPReader hsr xs).accepts ω
        (activeFirstToSPConcreteAssignment A) := by
  constructor
  · intro hacc L hL
    change L ∈ [spRandConsistencyForm (ω.toSPRand xs)] at hL
    have hL' : L = spRandConsistencyForm (ω.toSPRand xs) := List.mem_singleton.mp hL
    subst L
    have hnew :
        (spRandActiveConsistencyForm (ω.toSPRand xs)).eval A = 0 := by
      exact hacc (spRandActiveConsistencyForm (ω.toSPRand xs)) (by
        change spRandActiveConsistencyForm (ω.toSPRand xs) ∈
          [spRandActiveConsistencyForm (ω.toSPRand xs)]
        simp)
    exact (spRandActiveConsistencyForm_eval_activeFirstToSPConcreteAssignment
      (ω.toSPRand xs) A).symm.trans hnew
  · intro hacc L hL
    change L ∈ [spRandActiveConsistencyForm (ω.toSPRand xs)] at hL
    have hL' : L = spRandActiveConsistencyForm (ω.toSPRand xs) := List.mem_singleton.mp hL
    subst L
    have hold :
        (spRandConsistencyForm (ω.toSPRand xs)).eval
          (activeFirstToSPConcreteAssignment A) = 0 := by
      exact hacc (spRandConsistencyForm (ω.toSPRand xs)) (by
        change spRandConsistencyForm (ω.toSPRand xs) ∈
          [spRandConsistencyForm (ω.toSPRand xs)]
        simp)
    exact (spRandActiveConsistencyForm_eval_activeFirstToSPConcreteAssignment
      (ω.toSPRand xs) A).trans hold

theorem concreteCanonicalFixedTupleSPActiveReadData_evaluator_eq_oldReader
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F)
    (i : Fin k) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).evaluator ω A i =
      (concreteCanonicalFixedTupleSPReader hsr xs).evaluator ω
        (activeFirstToSPConcreteAssignment A) i := by
  simp [ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader,
    concreteCanonicalFixedTupleSPActiveReadData, concreteCanonicalFixedTupleSPReader,
    activeFirstToSPConcreteAssignment]

theorem concreteCanonicalFixedTupleSPActiveReadData_domainAssignment_eq_oldReader
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A =
      (concreteCanonicalFixedTupleSPReader hsr xs).domainAssignment
        (activeFirstToSPConcreteAssignment A) := by
  rfl

theorem concreteCanonicalFixedTupleSPActiveReadData_isErroneous_imp_oldReader
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (ω : CanonicalFixedTupleSPRand F d) (ρ : ℝ)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).isErroneous
        ω ρ A →
      (concreteCanonicalFixedTupleSPReader hsr xs).isErroneous ω ρ
        (activeFirstToSPConcreteAssignment A) := by
  rintro ⟨hacc, hbad⟩
  refine ⟨?_, ?_⟩
  · exact (concreteCanonicalFixedTupleSPActiveReadData_accepts_iff_oldReader
      hsr xs ω A).mp hacc
  · intro f hf
    have hf' :
        (spDomain F d s r hsr).IsPermissible ρ
          (((concreteCanonicalFixedTupleSPActiveReadData hsr xs).toActiveReader).domainAssignment A)
          f := by
      rw [concreteCanonicalFixedTupleSPActiveReadData_domainAssignment_eq_oldReader hsr xs A]
      exact hf
    rcases hbad f hf' with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← concreteCanonicalFixedTupleSPActiveReadData_evaluator_eq_oldReader hsr xs ω A i]
    exact hi

theorem concreteCanonicalFixedTupleSPActiveReadData_old_activeAssignment
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (A : LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F) → F)
    (G : SPRand F d k → LDF F (k + 2) r) (aux : (Fin d → F) → F)
    (hA : ∀ v,
      A v =
        activeReadEncoding
          (concreteCanonicalFixedTupleSPActiveReadData hsr xs).readAct
          (concreteCanonicalFixedTupleSPActiveReadData hsr xs).readPoint G aux v) :
    ∀ (R : SPRand F d k) (u : Fin (k + 2) → F),
      activeFirstToSPConcreteAssignment A (Sum.inr (R, u)) = (G R).eval u := by
  intro R u
  rw [activeFirstToSPConcreteAssignment, hA]
  rfl

/-- The canonical fixed-tuple SP reader satisfies the arbitrary-active
restricted soundness condition whenever the paper's `spRandChartErr` event has
the corresponding probability bound for every feasible active chart family.

This is the concrete Lemma 4.2 statement used by the CR/LDF-reader constructor:
the base-left/active-right reader theorem of
`PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader` is reused through an orientation
equivalence. -/
theorem concreteCanonicalFixedTupleSPActiveReadData_activeSound_of_spRandChartErr_bound
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F) {ρ ε : ℝ}
    (hchart : ∀ G : SPRand F d k → LDF F (k + 2) r,
      ∀ a : (Fin d → F) → F,
        Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
          spRandChartErr a G ρ (ω.toSPRand xs)) ≤ ε) :
    (concreteCanonicalFixedTupleSPActiveReadData hsr xs).ActiveSound ρ ε := by
  intro A hactive
  rcases hactive with ⟨G, aux, hA⟩
  have hold :
      Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
        (concreteCanonicalFixedTupleSPReader hsr xs).isErroneous ω ρ
          (activeFirstToSPConcreteAssignment A)) ≤ ε := by
    exact concreteCanonicalFixedTupleSPReader_activeSound_of_spRandChartErr_bound
      hsr xs G (hchart G) (activeFirstToSPConcreteAssignment A)
      (concreteCanonicalFixedTupleSPActiveReadData_old_activeAssignment hsr xs A G aux hA)
  exact (Probability.eventProb_mono (fun ω hω =>
    concreteCanonicalFixedTupleSPActiveReadData_isErroneous_imp_oldReader
      hsr xs ω ρ A hω)).trans hold

/-! ### Shared fixed-tuple SP active-reader family -/

/-- The canonical fixed-tuple SP active-reader, shared over a family of target
tuples.  The equation index chooses the target tuple `xs e`; active domains are
still keyed by the sampled `SPRand` chart, as in the paper's restricted
reader syntax. -/
def concreteCanonicalFixedTupleSPSharedActiveReadFamily {Eq : Type}
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Eq → Fin k → Fin d → F) :
    SharedActiveReadTupleFamily
      (spDomain F d s r hsr) (spDomain F (k + 2) s r hsr)
      Eq (CanonicalFixedTupleSPRand F d) k
      (SPRand F d k) (SPRandActiveRead F d k) (Fin d → F) where
  xs := xs
  readAct := fun _ q => q.1
  readPoint := fun _ q => q.2
  readPoint_mem := by
    intro _ q
    rw [spDomain_param]
    exact Finset.mem_univ q.2
  domainVarAux := id
  localTests := fun e ω => [spRandActiveConsistencyForm (ω.toSPRand (xs e))]
  evaluators := fun e ω i =>
    LinearForm.varForm (Sum.inl (ω.toSPRand (xs e), (ω.toSPRand (xs e)).activeQueries i))
  activeEncoding := fun f R => spRandRestrictLDF R f
  auxEncoding := fun f x => f.eval x
  encoding_domain := by
    intro f x
    rfl
  encoding_accepts := by
    intro f e ω L hL
    simp only [List.mem_singleton] at hL
    subst L
    rw [spRandActiveConsistencyForm_eval]
    simp [activeReadEncoding]
    apply sub_eq_zero.mpr
    exact spRandRestrictLDF_zero (ω.toSPRand (xs e)) (show LDF F d _ from f)
  encoding_evaluator := by
    intro f e ω i
    rw [LinearForm.varForm_eval]
    change (spRandRestrictLDF (ω.toSPRand (xs e)) f).eval
        ((ω.toSPRand (xs e)).activeQueries i) = f.eval (xs e i)
    change LDF F d (spDomain F d s r hsr).lowerDeg at f
    rw [spRandRestrictLDF_eval]
    change f.eval ((ω.toSPRand (xs e)).activePoint i) = f.eval (xs e i)
    rw [CanonicalFixedTupleSPRand.activePoint (F := F) (xs e) ω i]

theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_toData
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq) :
    (concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).toData e =
      concreteCanonicalFixedTupleSPActiveReadData hsr (xs e) := by
  rfl

/-- The shared canonical fixed-tuple SP active-reader has one consistency test
for every equation and local sample. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_localTests
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : CanonicalFixedTupleSPRand F d) :
    (concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω =
      [spRandActiveConsistencyForm (ω.toSPRand (xs e))] := by
  rfl

/-- Uniform local-test count for the shared canonical fixed-tuple SP
active-reader family. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_localTests_length_le
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : CanonicalFixedTupleSPRand F d) :
    ((concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω).length ≤
      1 := by
  rw [concreteCanonicalFixedTupleSPSharedActiveReadFamily_localTests]
  simp

/-- Uniform local-test support bound for the shared canonical fixed-tuple SP
active-reader family. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_localTest_support_card
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : CanonicalFixedTupleSPRand F d)
    (L : LinearForm F (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F)))
    (hL : L ∈ (concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).localTests e ω) :
    L.support.card ≤ 2 := by
  rw [concreteCanonicalFixedTupleSPSharedActiveReadFamily_localTests] at hL
  have hL' : L = spRandActiveConsistencyForm (ω.toSPRand (xs e)) :=
    List.mem_singleton.mp hL
  rw [hL']
  exact spRandActiveConsistencyForm_support_card_le (ω.toSPRand (xs e))

/-- Evaluator readout for the shared canonical fixed-tuple SP active-reader
family. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_evaluator
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    (concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).evaluators e ω i =
      LinearForm.varForm
        (Sum.inl (ω.toSPRand (xs e), (ω.toSPRand (xs e)).activeQueries i)) := by
  rfl

/-- Uniform evaluator support bound for the shared canonical fixed-tuple SP
active-reader family. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_evaluator_support_card
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq)
    (ω : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).evaluators e ω i).support.card =
      1 := by
  rw [concreteCanonicalFixedTupleSPSharedActiveReadFamily_evaluator]
  change ({Sum.inl (ω.toSPRand (xs e), (ω.toSPRand (xs e)).activeQueries i)} :
    Finset (LinearActiveReadVar (SPRandActiveRead F d k) (Fin d → F))).card = 1
  exact Finset.card_singleton _

/-- Pointwise active soundness for the shared canonical SP family from the same
`spRandChartErr` bound used by each fiber reader. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_activeSound_of_spRandChartErr_bound
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) {ρ ε : ℝ}
    (hchart : ∀ e : Eq, ∀ G : SPRand F d k → LDF F (k + 2) r,
      ∀ a : (Fin d → F) → F,
        Probability.eventProb (fun ω : CanonicalFixedTupleSPRand F d =>
          spRandChartErr a G ρ (ω.toSPRand (xs e))) ≤ ε) :
    ∀ e : Eq,
      ((concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).toData e).ActiveSound
        ρ ε := by
  intro e
  rw [concreteCanonicalFixedTupleSPSharedActiveReadFamily_toData hsr xs e]
  exact concreteCanonicalFixedTupleSPActiveReadData_activeSound_of_spRandChartErr_bound
    hsr (xs e) (hchart e)

/-- The canonical SP active reader uses the old-domain point itself as the
auxiliary variable representing that old-domain table entry. -/
theorem concreteCanonicalFixedTupleSPActiveReadData_domainVarAux
    {d k s r : ℕ} (hsr : s ≤ r) (xs : Fin k → Fin d → F)
    (x : Fin d → F) :
    (concreteCanonicalFixedTupleSPActiveReadData hsr xs).domainVarAux x = x := by
  rfl

/-- The shared canonical SP family has the same point-as-domain-variable
representation in every fiber. -/
theorem concreteCanonicalFixedTupleSPSharedActiveReadFamily_domainVarAux
    {Eq : Type} {d k s r : ℕ} (hsr : s ≤ r)
    (xs : Eq → Fin k → Fin d → F) (e : Eq) (x : Fin d → F) :
    ((concreteCanonicalFixedTupleSPSharedActiveReadFamily hsr xs).toData e).domainVarAux x =
      x := by
  rfl

/-! ### Shared old-domain assignments for composition -/

/-- The inner assignment induced by the shared-old-domain
composition.  Old base-domain variables of the inner SP reader are shared by
the old active domain `G = outerAct ω`, not by the sampled outer local reader
`ω`.

This is the assignment-level shape needed in Lemma 4.21: all local readers
whose old active domain is `G` see the same assignment to `G`. -/
def sharedOldDomainInnerAssignment
    {d : ℕ} {RandOut ReadIn AuxOut ActOut : Type}
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × ReadIn)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    LinearActiveReadVar ReadIn (Fin d → F) → F
  | Sum.inl r => A (Sum.inl (ω, r))
  | Sum.inr x => A (Sum.inr (Sum.inr (outerAct ω, x)))

/-- The syntax-level substitution corresponding to
`sharedOldDomainInnerAssignment`: inner active reads are tagged by the sampled
outer local reader, while old-domain variables are tagged only by the old
active domain `G = outerAct ω`. This is the §4.5/§4.21 shared-domain
composition shape, not the generic disjoint-copy composition. -/
def sharedOldDomainInnerSubst
    {d : ℕ} {RandOut ReadIn AuxOut ActOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (outerAct : RandOut → ActOut) (ω : RandOut) :
    LinearActiveReadVar ReadIn (Fin d → F) →
      LinearForm F
        (LinearActiveReadVar (RandOut × ReadIn)
          (AuxOut ⊕ (ActOut × (Fin d → F))))
  | Sum.inl r => LinearForm.varForm (F := F) (Sum.inl (ω, r))
  | Sum.inr x => LinearForm.varForm (F := F)
      (Sum.inr (Sum.inr (outerAct ω, x)))

omit [Fintype F] in
/-- The shared-old-domain substitution evaluates to the corresponding induced
inner assignment. -/
theorem sharedOldDomainInnerSubst_eval
    {d : ℕ} {RandOut ReadIn AuxOut ActOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × ReadIn)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (v : LinearActiveReadVar ReadIn (Fin d → F)) :
    (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).eval A =
      sharedOldDomainInnerAssignment outerAct ω A v := by
  cases v <;> simp [sharedOldDomainInnerSubst, sharedOldDomainInnerAssignment]

/-- Good-assignment encoding for the shared-old-domain
composition with canonical SP inner readers.  Inner SP active reads are indexed
by the sampled outer reader, but old active-domain table variables are indexed
by the old active domain itself. -/
def composeActiveSPSharedEncoding
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (f : LDF F D.dim D.lowerDeg) :
    LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
  activeReadEncoding (ADom := spDomain F (t + 2) s r hsr) (q := s)
    (fun q : RandOut × SPRandActiveRead F d t => (q.1, q.2.1))
    (fun q : RandOut × SPRandActiveRead F d t => q.2.2)
    (fun q : RandOut × SPRand F d t =>
      spRandRestrictLDF q.2 (R.activeEncoding f (outerAct q.1)))
    (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
      match v with
      | Sum.inl u => R.auxEncoding f u
      | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)

/-- Under the shared composed good assignment, the variables of one canonical
inner SP reader evaluate exactly as that inner reader's own good encoding of
the old active-domain LDF. -/
theorem sharedOldDomainInnerSubst_eval_encoding
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xs : Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (v : LinearActiveReadVar (SPRandActiveRead F d t) (Fin d → F)) :
    (sharedOldDomainInnerSubst
        (AuxOut := AuxOut) outerAct ω v).eval
      (composeActiveSPSharedEncoding hsr R outerAct f) =
      activeReadEncoding
        (concreteCanonicalFixedTupleSPActiveReadData hsr xs).readAct
        (concreteCanonicalFixedTupleSPActiveReadData hsr xs).readPoint
        ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).activeEncoding
          (R.activeEncoding f (outerAct ω)))
        ((concreteCanonicalFixedTupleSPActiveReadData hsr xs).auxEncoding
          (R.activeEncoding f (outerAct ω))) v := by
  cases v <;> simp [sharedOldDomainInnerSubst, composeActiveSPSharedEncoding,
    activeReadEncoding, concreteCanonicalFixedTupleSPActiveReadData]

/-- The §4.5 local substitution for composing an outer restricted reader with
the canonical SP reader generated from the touched old active variables, using
the shared old-domain representation variables. -/
noncomputable def composeActiveSPSharedSubst
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) :
    LinearActiveReadVar ReadOut AuxOut →
      LinearForm F
        (LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
          (AuxOut ⊕ (ActOut × (Fin d → F))))
  | Sum.inl read =>
      by
        classical
        exact
          if h : R.outerReadUsed ω read then
            ((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).evaluators
              η (readIndex ω ⟨read, h⟩)).subst
                (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
          else
            LinearForm.constForm 0
  | Sum.inr aux =>
      LinearForm.varForm (F := F) (Sum.inr (Sum.inl aux))

/-- Evaluation of a substituted outer active read under the shared SP
composition encoding agrees with the outer reader's good active encoding. -/
theorem composeActiveSPSharedSubst_eval_active
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : CanonicalFixedTupleSPRand F d) (read : ReadOut)
    (hused : R.outerReadUsed ω read) :
    (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η
        (Sum.inl read)).eval
      (composeActiveSPSharedEncoding hsr R outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) (Sum.inl read) := by
  simp only [composeActiveSPSharedSubst]
  rw [dite_eq_left hused, LinearForm.subst_eval]
  have hassign :
      (fun v =>
        (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).eval
          (composeActiveSPSharedEncoding hsr R outerAct f)) =
        activeReadEncoding
          (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).readAct
          (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).readPoint
          ((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).activeEncoding
            (R.activeEncoding f (outerAct ω)))
          ((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).auxEncoding
            (R.activeEncoding f (outerAct ω))) := by
    funext v
    exact sharedOldDomainInnerSubst_eval_encoding hsr R (xsInner ω)
      outerAct f ω v
  rw [hassign]
  have hinner :=
    (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).encoding_evaluator
      (R.activeEncoding f (outerAct ω)) η (readIndex ω ⟨read, hused⟩)
  rw [hinner]
  change (R.activeEncoding f (outerAct ω)).eval
      (xsInner ω (readIndex ω ⟨read, hused⟩)) =
    activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
      (R.auxEncoding f) (Sum.inl read)
  rw [hreadPoint ω read hused, ← hreadAct ω read hused]
  rfl

/-- Evaluation of a substituted outer auxiliary variable under the shared SP
composition encoding is unchanged. -/
theorem composeActiveSPSharedSubst_eval_aux
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : CanonicalFixedTupleSPRand F d) (aux : AuxOut) :
    (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η
        (Sum.inr aux)).eval
      (composeActiveSPSharedEncoding hsr R outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) (Sum.inr aux) := by
  simp [composeActiveSPSharedSubst, composeActiveSPSharedEncoding, activeReadEncoding]

/-- The shared SP substitution is correct on every variable in an outer
local-test support. -/
theorem composeActiveSPSharedSubst_eval_of_localTest_support
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : CanonicalFixedTupleSPRand F d)
    {L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)}
    (hL : L ∈ R.localTests ω)
    {v : LinearActiveReadVar ReadOut AuxOut} (hv : v ∈ L.support) :
    (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η v).eval
      (composeActiveSPSharedEncoding hsr R outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) v := by
  cases v with
  | inl read =>
      exact composeActiveSPSharedSubst_eval_active hsr R xsInner outerAct
        readIndex hreadAct hreadPoint f ω η read (Or.inl ⟨L, hL, hv⟩)
  | inr aux =>
      exact composeActiveSPSharedSubst_eval_aux hsr R xsInner outerAct
        readIndex f ω η aux

/-- The shared SP substitution is correct on every variable in an outer
evaluator support. -/
theorem composeActiveSPSharedSubst_eval_of_evaluator_support
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : CanonicalFixedTupleSPRand F d) (i : Fin k)
    {v : LinearActiveReadVar ReadOut AuxOut}
    (hv : v ∈ (R.evaluators ω i).support) :
    (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η v).eval
      (composeActiveSPSharedEncoding hsr R outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) v := by
  cases v with
  | inl read =>
      exact composeActiveSPSharedSubst_eval_active hsr R xsInner outerAct
        readIndex hreadAct hreadPoint f ω η read (Or.inr ⟨i, hv⟩)
  | inr aux =>
      exact composeActiveSPSharedSubst_eval_aux hsr R xsInner outerAct
        readIndex f ω η aux

/-- **DFKRS §4.5 shared-old-domain SP composition syntax.** This is the
concrete composition used in the CR constructor when the inner reader is the
canonical fixed-tuple SP reader for the old active variables touched by the
sampled outer local reader. Unlike the generic `composeActive`, old-domain
variables of the inner SP readers are shared by the old active domain
`G = outerAct ω`, matching Lemma 4.21's `A(G, g)` counting argument. -/
noncomputable def composeActiveSPShared
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read) :
    ActiveReadTupleData D (spDomain F (t + 2) s r hsr)
      (RandOut × CanonicalFixedTupleSPRand F d) k
      (RandOut × SPRand F d t) (RandOut × SPRandActiveRead F d t)
      (AuxOut ⊕ (ActOut × (Fin d → F))) where
  xs := R.xs
  readAct := fun q => (q.1, q.2.1)
  readPoint := fun q => q.2.2
  readPoint_mem := by
    intro q
    rw [spDomain_param]
    exact Finset.mem_univ q.2.2
  domainVarAux := fun x => Sum.inl (R.domainVarAux x)
  localTests := fun ωη =>
    ((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ωη.1)).localTests
        ωη.2).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1)) ++
      (R.localTests ωη.1).map
        (fun L => L.subst
          (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
            ωη.1 ωη.2))
  evaluators := fun ωη i =>
    (R.evaluators ωη.1 i).subst
      (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
        ωη.1 ωη.2)
  activeEncoding := fun f q =>
    spRandRestrictLDF q.2 (R.activeEncoding f (outerAct q.1))
  auxEncoding := fun f v =>
    match v with
    | Sum.inl u => R.auxEncoding f u
    | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ωη L hL
    rw [List.mem_append] at hL
    rcases hL with hinner | houter
    · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.subst_eval]
      have hassign :
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1 v).eval
              (composeActiveSPSharedEncoding hsr R outerAct f)) =
          activeReadEncoding
            (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ωη.1)).readAct
            (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ωη.1)).readPoint
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ωη.1)).activeEncoding
                (R.activeEncoding f (outerAct ωη.1)))
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ωη.1)).auxEncoding
                (R.activeEncoding f (outerAct ωη.1))) := by
        funext v
        exact sharedOldDomainInnerSubst_eval_encoding hsr R (xsInner ωη.1)
          outerAct f ωη.1 v
      change L₀.eval
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1 v).eval
              (composeActiveSPSharedEncoding hsr R outerAct f)) = 0
      rw [hassign]
      exact (concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner ωη.1)).encoding_accepts
          (R.activeEncoding f (outerAct ωη.1)) ωη.2 L₀ hL₀
    · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.subst_eval]
      change L₀.eval
          (fun v =>
            (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
              ωη.1 ωη.2 v).eval
                (composeActiveSPSharedEncoding hsr R outerAct f)) = 0
      have hcongr :
          L₀.eval
              (fun v =>
                (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
                  ωη.1 ωη.2 v).eval
                    (composeActiveSPSharedEncoding hsr R outerAct f)) =
            L₀.eval
              (activeReadEncoding R.readAct R.readPoint
                (R.activeEncoding f) (R.auxEncoding f)) := by
        apply LinearForm.eval_congr_on_support
        intro v hv
        exact composeActiveSPSharedSubst_eval_of_localTest_support hsr R xsInner
          outerAct readIndex hreadAct hreadPoint f ωη.1 ωη.2 hL₀ hv
      rw [hcongr]
      exact R.encoding_accepts f ωη.1 L₀ hL₀
  encoding_evaluator := by
    intro f ωη i
    rw [LinearForm.subst_eval]
    change (R.evaluators ωη.1 i).eval
        (fun v =>
          (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
            ωη.1 ωη.2 v).eval
              (composeActiveSPSharedEncoding hsr R outerAct f)) =
      f.eval (R.xs i)
    have hcongr :
        (R.evaluators ωη.1 i).eval
            (fun v =>
              (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
                ωη.1 ωη.2 v).eval
                  (composeActiveSPSharedEncoding hsr R outerAct f)) =
          (R.evaluators ωη.1 i).eval
            (activeReadEncoding R.readAct R.readPoint
              (R.activeEncoding f) (R.auxEncoding f)) := by
      apply LinearForm.eval_congr_on_support
      intro v hv
      exact composeActiveSPSharedSubst_eval_of_evaluator_support hsr R xsInner
        outerAct readIndex hreadAct hreadPoint f ωη.1 ωη.2 i hv
    rw [hcongr]
    exact R.encoding_evaluator f ωη.1 i

omit [Fintype F] in
/-- The shared-old-domain inner substitution used in §4.5 replaces each inner
SP variable by a single shared composed variable.  This is the support
bookkeeping behind the paper's constant-query preservation in the
shared-domain composition. -/
theorem sharedOldDomainInnerSubst_support_card_le_one
    {d : ℕ} {RandOut ReadIn AuxOut ActOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (v : LinearActiveReadVar ReadIn (Fin d → F)) :
    (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).support.card ≤
      1 := by
  cases v <;> simp [sharedOldDomainInnerSubst, LinearForm.varForm]

omit [Fintype F] in
/-- If an active read occurs in the shared-old-domain substitution of one
inner variable, then that inner variable was active and the composed read is
tagged by the sampled outer local reader. -/
theorem sharedOldDomainInnerSubst_mem_support_active
    {d : ℕ} {RandOut ReadIn AuxOut ActOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadIn] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (v : LinearActiveReadVar ReadIn (Fin d → F)) {q : RandOut × ReadIn}
    (hq :
      Sum.inl q ∈
        (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).support) :
    ∃ read : ReadIn, v = Sum.inl read ∧ q = (ω, read) := by
  cases v with
  | inl read =>
      refine ⟨read, rfl, ?_⟩
      simpa [sharedOldDomainInnerSubst, LinearForm.varForm] using hq
  | inr x =>
      simp [sharedOldDomainInnerSubst, LinearForm.varForm] at hq

/-- Every single variable substitution used by the concrete shared-old-domain
SP composition has support bounded by the inner evaluator support bound.  For
active reads this is the sampled canonical SP evaluator; for old auxiliary
variables it is one variable. -/
theorem composeActiveSPSharedSubst_support_card_le
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) {substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerEval : ∀ i : Fin t,
      ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner ω)).evaluators η i).support.card ≤ substBound)
    (v : LinearActiveReadVar ReadOut AuxOut) :
    (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
      ω η v).support.card ≤ substBound := by
  cases v with
  | inl read =>
      by_cases hused : R.outerReadUsed ω read
      · simp only [composeActiveSPSharedSubst, hused, dite_eq_left]
        have hsubst :
            (((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).evaluators η (readIndex ω ⟨read, hused⟩)).subst
                (sharedOldDomainInnerSubst (AuxOut := AuxOut)
                  outerAct ω)).support.card ≤
              ((concreteCanonicalFixedTupleSPActiveReadData hsr
                (xsInner ω)).evaluators η
                  (readIndex ω ⟨read, hused⟩)).support.card * 1 := by
          exact
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).evaluators η
                (readIndex ω ⟨read, hused⟩)).subst_support_card_le
              (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
              (fun v _hv =>
                sharedOldDomainInnerSubst_support_card_le_one
                  (AuxOut := AuxOut) outerAct ω v)
        rw [Nat.mul_one] at hsubst
        exact hsubst.trans (hinnerEval (readIndex ω ⟨read, hused⟩))
      · simp [composeActiveSPSharedSubst, hused, LinearForm.constForm]
  | inr aux =>
      exact (by
        simpa [composeActiveSPSharedSubst, LinearForm.varForm] using
          hsubst_pos)

/-- The concrete shared-old-domain SP composition local-test list is the
inner SP tests followed by the substituted outer tests, so its length is
additive. -/
theorem composeActiveSPShared_localTests_length
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) :
    ((composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests (ω, η)).length =
      ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner ω)).localTests η).length + (R.localTests ω).length := by
  simp [composeActiveSPShared]

/-- Support bookkeeping for one concrete shared-old-domain §4.5 local test.
Inner SP tests keep their support up to the one-variable shared substitution,
while substituted outer tests grow by at most the inner evaluator support
factor. -/
theorem composeActiveSPShared_localTest_support_card_le
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {innerTestBound outerTestBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerTest : ∀ (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
      (L : LinearForm F (LinearActiveReadVar
        (SPRandActiveRead F d t) (Fin d → F))),
        L ∈ (concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).localTests η → L.support.card ≤ innerTestBound)
    (houterTest : ∀ (ω : RandOut)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests ω → L.support.card ≤ outerTestBound)
    (hinnerEval : ∀ (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
      (i : Fin t),
        ((concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).evaluators η i).support.card ≤ substBound)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d}
    {L : LinearForm F
      (LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSPShared hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests (ω, η)) :
    L.support.card ≤ max innerTestBound (outerTestBound * substBound) := by
  change L ∈
    (((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner ω)).localTests η).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
      (R.localTests ω).map
        (fun L => L.subst
          (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
            ω η))) at hL
  rw [List.mem_append] at hL
  rcases hL with hinner | houter
  · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
    have hsubst :
        (L₀.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)).support.card ≤
            L₀.support.card * 1 := by
      exact L₀.subst_support_card_le
        (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
        (fun v _hv =>
          sharedOldDomainInnerSubst_support_card_le_one
            (AuxOut := AuxOut) outerAct ω v)
    rw [Nat.mul_one] at hsubst
    exact hsubst.trans
      ((hinnerTest ω η L₀ hL₀).trans (Nat.le_max_left _ _))
  · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
    have hsubst :
        (L₀.subst
          (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
            ω η)).support.card ≤ L₀.support.card * substBound := by
      exact L₀.subst_support_card_le
        (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η)
        (fun v _hv =>
          composeActiveSPSharedSubst_support_card_le hsr R xsInner outerAct
            readIndex ω η hsubst_pos (hinnerEval ω η) v)
    exact hsubst.trans
      ((Nat.mul_le_mul_right substBound (houterTest ω L₀ hL₀)).trans
        (Nat.le_max_right _ _))

/-- Support bookkeeping for concrete shared-old-domain §4.5 evaluators:
substituting old active reads by canonical SP evaluators grows support by at
most the inner evaluator support factor. -/
theorem composeActiveSPShared_evaluator_support_card_le
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerEvalBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (houterEval : ∀ (ω : RandOut) (i : Fin k),
      (R.evaluators ω i).support.card ≤ outerEvalBound)
    (hinnerEval : ∀ (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
      (i : Fin t),
        ((concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).evaluators η i).support.card ≤ substBound)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators (ω, η) i).support.card ≤
      outerEvalBound * substBound := by
  change ((R.evaluators ω i).subst
      (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
        ω η)).support.card ≤ outerEvalBound * substBound
  have hsubst :
      ((R.evaluators ω i).subst
          (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
            ω η)).support.card ≤
        (R.evaluators ω i).support.card * substBound := by
    exact (R.evaluators ω i).subst_support_card_le
      (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η)
      (fun v _hv =>
        composeActiveSPSharedSubst_support_card_le hsr R xsInner outerAct
          readIndex ω η hsubst_pos (hinnerEval ω η) v)
  exact hsubst.trans (Nat.mul_le_mul_right substBound (houterEval ω i))

/-- Canonical fixed-tuple SP specialization of the shared-domain composition
local-test count: one inner SP consistency equation plus the old outer tests. -/
theorem composeActiveSPShared_localTests_length_le
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerTestCountBound : ℕ}
    (houterTests : ∀ ω : RandOut,
      (R.localTests ω).length ≤ outerTestCountBound)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) :
    ((composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests (ω, η)).length ≤
      1 + outerTestCountBound := by
  rw [composeActiveSPShared_localTests_length hsr R xsInner outerAct
    readIndex hreadAct hreadPoint ω η]
  exact Nat.add_le_add
    (by
      rw [concreteCanonicalFixedTupleSPActiveReadData_localTests hsr
        (xsInner ω) η]
      simp)
    (houterTests ω)

/-- Canonical fixed-tuple SP specialization of the shared-domain composition
local-test support bound: the inner SP test has support at most `2`, and
substituted outer tests keep the old bound because canonical SP evaluators read
one active variable. -/
theorem composeActiveSPShared_localTest_support_card_le_canonical
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerTestBound : ℕ}
    (houterTest : ∀ (ω : RandOut)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests ω → L.support.card ≤ outerTestBound)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d}
    {L : LinearForm F
      (LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSPShared hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests (ω, η)) :
    L.support.card ≤ max 2 outerTestBound := by
  have h :=
    composeActiveSPShared_localTest_support_card_le
      (innerTestBound := 2) (outerTestBound := outerTestBound)
      (substBound := 1) hsr R xsInner outerAct readIndex hreadAct
      hreadPoint (by norm_num)
      (fun ω η L hL =>
        concreteCanonicalFixedTupleSPActiveReadData_localTest_support_card
          hsr (xsInner ω) η L hL)
      houterTest
      (fun ω η i => by
        rw [concreteCanonicalFixedTupleSPActiveReadData_evaluator_support_card
          hsr (xsInner ω) η i])
      hL
  simpa using h

/-- Canonical fixed-tuple SP specialization of the shared-domain composition
evaluator support bound: because every canonical SP evaluator reads one active
variable, substituting old active reads preserves the outer evaluator support
bound. -/
theorem composeActiveSPShared_evaluator_support_card_le_canonical
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerEvalBound : ℕ}
    (houterEval : ∀ (ω : RandOut) (i : Fin k),
      (R.evaluators ω i).support.card ≤ outerEvalBound)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators (ω, η) i).support.card ≤ outerEvalBound := by
  have h :=
    composeActiveSPShared_evaluator_support_card_le
      (outerEvalBound := outerEvalBound) (substBound := 1)
      hsr R xsInner outerAct readIndex hreadAct hreadPoint
      (by norm_num) houterEval
      (fun ω η i => by
        rw [concreteCanonicalFixedTupleSPActiveReadData_evaluator_support_card
          hsr (xsInner ω) η i])
      ω η i
  simpa using h

/-! ### Subspace-indexed shared-domain §4.5 composition -/

/-- Good-assignment encoding for the shared-old-domain
composition with `SubSpThree` inner readers.  This is the same §4.5
representation layout as `composeActiveSPSharedEncoding`, but the inner active
tables are keyed by the sampled subspace `U ∈ SubSpRand`, exactly as in the
paper's SP reader and in the Lemma 4.2 statement. -/
def composeActiveSubSpSharedEncoding
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (f : LDF F D.dim D.lowerDeg) :
    LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
  activeReadEncoding (ADom := spDomain F ((t - 1) + 3) s r hsr) (q := s)
    (fun q : RandOut × SubSpActiveRead F d (t - 1) => (q.1, q.2.1))
    (fun q : RandOut × SubSpActiveRead F d (t - 1) => q.2.2)
    (fun q : RandOut × SubSpRand F d =>
      (concretePositiveAritySubSpFixedTupleSPActiveReadData
        ht hsr (xsInner q.1)).activeEncoding
          (R.activeEncoding f (outerAct q.1)) q.2)
    (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
      match v with
      | Sum.inl u => R.auxEncoding f u
      | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)

/-- Under the shared composed good assignment, the variables of one
`SubSpThree` inner reader evaluate exactly as that inner reader's
own good encoding of the old active-domain LDF. -/
theorem sharedOldDomainInnerSubst_eval_subSpEncoding
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (v : LinearActiveReadVar (SubSpActiveRead F d (t - 1)) (Fin d → F)) :
    (sharedOldDomainInnerSubst
        (AuxOut := AuxOut) outerAct ω v).eval
      (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f) =
      activeReadEncoding
        (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).readAct
        (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).readPoint
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).activeEncoding
            (R.activeEncoding f (outerAct ω)))
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).auxEncoding
            (R.activeEncoding f (outerAct ω))) v := by
  cases v <;> simp [sharedOldDomainInnerSubst,
    composeActiveSubSpSharedEncoding, activeReadEncoding,
    concretePositiveAritySubSpFixedTupleSPActiveReadData]

/-- The §4.5 local substitution for composing an outer restricted reader with
the `SubSpThree` fixed-tuple reader generated from the touched old
active variables. -/
noncomputable def composeActiveSubSpSharedSubst
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) :
    LinearActiveReadVar ReadOut AuxOut →
      LinearForm F
        (LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
          (AuxOut ⊕ (ActOut × (Fin d → F))))
  | Sum.inl read =>
      by
        classical
        exact
          if h : R.outerReadUsed ω read then
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData
              ht hsr (xsInner ω)).evaluators η (readIndex ω ⟨read, h⟩)).subst
                (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
          else
            LinearForm.constForm 0
  | Sum.inr aux =>
      LinearForm.varForm (F := F) (Sum.inr (Sum.inl aux))

/-- Any active read introduced by substituting one old variable in the
SubSp shared-old-domain composition belongs to the current outer
sample and the current sampled subspace. This is the local read-support
classification used to iterate the §4.5 CR composition with one shared active
domain per composed local reader. -/
theorem composeActiveSubSpSharedSubst_mem_support_active
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : SubSpThree F d (t - 1))
    (v : LinearActiveReadVar ReadOut AuxOut)
    {q : RandOut × SubSpActiveRead F d (t - 1)}
    (hq :
      Sum.inl q ∈
        (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
          ω η v).support) :
    q.1 = ω ∧ q.2.1 = η.1 := by
  cases v with
  | inl read =>
      by_cases hused : R.outerReadUsed ω read
      · simp only [composeActiveSubSpSharedSubst, hused, dite_eq_left] at hq
        rcases LinearForm.mem_support_subst
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).evaluators η (readIndex ω ⟨read, hused⟩))
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) hq with
          ⟨innerVar, hinnerVar, hqinner⟩
        rcases sharedOldDomainInnerSubst_mem_support_active
            (AuxOut := AuxOut) outerAct ω innerVar hqinner with
          ⟨innerRead, hinnerVar_eq, hq_eq⟩
        have hinnerRead :
            innerRead =
              (η.1,
                subSpFixedTupleActiveQuery (F := F)
                  (Fin.cast (Nat.succ_pred_eq_of_pos ht).symm
                    (readIndex ω ⟨read, hused⟩))) := by
          have hsupport :
              Sum.inl innerRead ∈
                ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
                  (xsInner ω)).evaluators η
                    (readIndex ω ⟨read, hused⟩)).support := by
            rwa [hinnerVar_eq] at hinnerVar
          simpa using
            (concretePositiveAritySubSpFixedTupleSPActiveReadData_mem_evaluator_support
              ht hsr (xsInner ω) η (readIndex ω ⟨read, hused⟩) hsupport)
        constructor
        · simp [hq_eq]
        · simp [hq_eq, hinnerRead]
      · simp [composeActiveSubSpSharedSubst, hused, LinearForm.constForm] at hq
  | inr aux =>
      simp [composeActiveSubSpSharedSubst, LinearForm.varForm] at hq

/-- Evaluation of a substituted outer active read under the SubSp-sampled
shared composition encoding agrees with the outer reader's good active
encoding. -/
theorem composeActiveSubSpSharedSubst_eval_active
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : SubSpThree F d (t - 1)) (read : ReadOut)
    (hused : R.outerReadUsed ω read) :
    (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η
        (Sum.inl read)).eval
      (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) (Sum.inl read) := by
  simp only [composeActiveSubSpSharedSubst]
  rw [dite_eq_left hused, LinearForm.subst_eval]
  have hassign :
      (fun v =>
        (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).eval
          (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) =
        activeReadEncoding
          (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).readAct
          (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).readPoint
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).activeEncoding
              (R.activeEncoding f (outerAct ω)))
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).auxEncoding
              (R.activeEncoding f (outerAct ω))) := by
    funext v
    exact sharedOldDomainInnerSubst_eval_subSpEncoding ht hsr R xsInner
      outerAct f ω v
  rw [hassign]
  have hinner :=
    (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
      (xsInner ω)).encoding_evaluator
        (R.activeEncoding f (outerAct ω)) η (readIndex ω ⟨read, hused⟩)
  rw [hinner]
  change (R.activeEncoding f (outerAct ω)).eval
      (xsInner ω (readIndex ω ⟨read, hused⟩)) =
    activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
      (R.auxEncoding f) (Sum.inl read)
  rw [hreadPoint ω read hused, ← hreadAct ω read hused]
  rfl

/-- Evaluation of a substituted outer auxiliary variable under the SubSp-sampled
shared composition encoding is unchanged. -/
theorem composeActiveSubSpSharedSubst_eval_aux
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : SubSpThree F d (t - 1)) (aux : AuxOut) :
    (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η
        (Sum.inr aux)).eval
      (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) (Sum.inr aux) := by
  simp [composeActiveSubSpSharedSubst, composeActiveSubSpSharedEncoding,
    activeReadEncoding]

/-- The SubSp-sampled shared substitution is correct on every variable in an
outer local-test support. -/
theorem composeActiveSubSpSharedSubst_eval_of_localTest_support
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : SubSpThree F d (t - 1))
    {L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)}
    (hL : L ∈ R.localTests ω)
    {v : LinearActiveReadVar ReadOut AuxOut} (hv : v ∈ L.support) :
    (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η v).eval
      (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) v := by
  cases v with
  | inl read =>
      exact composeActiveSubSpSharedSubst_eval_active ht hsr R xsInner outerAct
        readIndex hreadAct hreadPoint f ω η read (Or.inl ⟨L, hL, hv⟩)
  | inr aux =>
      exact composeActiveSubSpSharedSubst_eval_aux ht hsr R xsInner outerAct
        readIndex f ω η aux

/-- The SubSp-sampled shared substitution is correct on every variable in an
outer evaluator support. -/
theorem composeActiveSubSpSharedSubst_eval_of_evaluator_support
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (f : LDF F D.dim D.lowerDeg) (ω : RandOut)
    (η : SubSpThree F d (t - 1)) (i : Fin k)
    {v : LinearActiveReadVar ReadOut AuxOut}
    (hv : v ∈ (R.evaluators ω i).support) :
    (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η v).eval
      (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f) =
      activeReadEncoding R.readAct R.readPoint (R.activeEncoding f)
        (R.auxEncoding f) v := by
  cases v with
  | inl read =>
      exact composeActiveSubSpSharedSubst_eval_active ht hsr R xsInner outerAct
        readIndex hreadAct hreadPoint f ω η read (Or.inr ⟨i, hv⟩)
  | inr aux =>
      exact composeActiveSubSpSharedSubst_eval_aux ht hsr R xsInner outerAct
        readIndex f ω η aux

/-- **DFKRS §4.5 SubSp shared-old-domain composition syntax.**
This is the composition used by the CR constructor with the base Lemma 4.2 reader
indexed by sampled subspaces rather than by canonical chart
presentations. -/
noncomputable def composeActiveSubSpShared
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read) :
    ActiveReadTupleData D (spDomain F ((t - 1) + 3) s r hsr)
      (RandOut × SubSpThree F d (t - 1)) k
      (RandOut × SubSpRand F d) (RandOut × SubSpActiveRead F d (t - 1))
      (AuxOut ⊕ (ActOut × (Fin d → F))) where
  xs := R.xs
  readAct := fun q => (q.1, q.2.1)
  readPoint := fun q => q.2.2
  readPoint_mem := by
    intro q
    rw [spDomain_param]
    exact Finset.mem_univ q.2.2
  domainVarAux := fun x => Sum.inl (R.domainVarAux x)
  localTests := fun ωη =>
    ((concretePositiveAritySubSpFixedTupleSPActiveReadData
        ht hsr (xsInner ωη.1)).localTests ωη.2).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1)) ++
      (R.localTests ωη.1).map
        (fun L => L.subst
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ωη.1 ωη.2))
  evaluators := fun ωη i =>
    (R.evaluators ωη.1 i).subst
      (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
        ωη.1 ωη.2)
  activeEncoding := fun f q =>
    (concretePositiveAritySubSpFixedTupleSPActiveReadData
      ht hsr (xsInner q.1)).activeEncoding
        (R.activeEncoding f (outerAct q.1)) q.2
  auxEncoding := fun f v =>
    match v with
    | Sum.inl u => R.auxEncoding f u
    | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ωη L hL
    rw [List.mem_append] at hL
    rcases hL with hinner | houter
    · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.subst_eval]
      have hassign :
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1 v).eval
              (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) =
          activeReadEncoding
            (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ωη.1)).readAct
            (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ωη.1)).readPoint
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ωη.1)).activeEncoding
                (R.activeEncoding f (outerAct ωη.1)))
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ωη.1)).auxEncoding
                (R.activeEncoding f (outerAct ωη.1))) := by
        funext v
        exact sharedOldDomainInnerSubst_eval_subSpEncoding ht hsr R xsInner
          outerAct f ωη.1 v
      change L₀.eval
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ωη.1 v).eval
              (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) = 0
      rw [hassign]
      exact (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ωη.1)).encoding_accepts
          (R.activeEncoding f (outerAct ωη.1)) ωη.2 L₀ hL₀
    · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
      rw [LinearForm.subst_eval]
      change L₀.eval
          (fun v =>
            (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
              ωη.1 ωη.2 v).eval
                (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) = 0
      have hcongr :
          L₀.eval
              (fun v =>
                (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
                  ωη.1 ωη.2 v).eval
                    (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) =
            L₀.eval
              (activeReadEncoding R.readAct R.readPoint
                (R.activeEncoding f) (R.auxEncoding f)) := by
        apply LinearForm.eval_congr_on_support
        intro v hv
        exact composeActiveSubSpSharedSubst_eval_of_localTest_support
          ht hsr R xsInner outerAct readIndex hreadAct hreadPoint f
          ωη.1 ωη.2 hL₀ hv
      rw [hcongr]
      exact R.encoding_accepts f ωη.1 L₀ hL₀
  encoding_evaluator := by
    intro f ωη i
    rw [LinearForm.subst_eval]
    change (R.evaluators ωη.1 i).eval
        (fun v =>
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ωη.1 ωη.2 v).eval
              (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) =
      f.eval (R.xs i)
    have hcongr :
        (R.evaluators ωη.1 i).eval
            (fun v =>
              (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
                ωη.1 ωη.2 v).eval
                  (composeActiveSubSpSharedEncoding ht hsr R xsInner outerAct f)) =
          (R.evaluators ωη.1 i).eval
            (activeReadEncoding R.readAct R.readPoint
              (R.activeEncoding f) (R.auxEncoding f)) := by
      apply LinearForm.eval_congr_on_support
      intro v hv
      exact composeActiveSubSpSharedSubst_eval_of_evaluator_support
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint f
        ωη.1 ωη.2 i hv
    rw [hcongr]
    exact R.encoding_evaluator f ωη.1 i

/-- Every active read used by one SubSp shared-old-domain
composed local reader is attached to the sampled outer local reader and to the
sampled inner subspace. This is the concrete single-active-domain invariant
needed for iterating DFKRS §4.5 without an extra hypothesis on the reader. -/
theorem composeActiveSubSpShared_outerReadUsed_active
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {q : RandOut × SubSpActiveRead F d (t - 1)}
    (hused :
      (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).outerReadUsed (ω, η) q) :
    q.1 = ω ∧ q.2.1 = η.1 := by
  unfold ActiveReadTupleData.outerReadUsed at hused
  rcases hused with htest | heval
  · rcases htest with ⟨L, hL, hq⟩
    change L ∈
      (((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).localTests η).map
          (fun L => L.subst
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
        (R.localTests ω).map
          (fun L => L.subst
            (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct
              readIndex ω η))) at hL
    rw [List.mem_append] at hL
    rcases hL with hinner | houter
    · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
      rcases LinearForm.mem_support_subst L₀
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) hq with
        ⟨innerVar, hinnerVar, hqinner⟩
      rcases sharedOldDomainInnerSubst_mem_support_active
          (AuxOut := AuxOut) outerAct ω innerVar hqinner with
        ⟨innerRead, hinnerVar_eq, hq_eq⟩
      have hinnerRead : innerRead.1 = η.1 := by
        have hsupport : Sum.inl innerRead ∈ L₀.support := by
          rwa [hinnerVar_eq] at hinnerVar
        exact
          concretePositiveAritySubSpFixedTupleSPActiveReadData_mem_localTest_support_active
            ht hsr (xsInner ω) η hL₀ hsupport
      constructor
      · simp [hq_eq]
      · simp [hq_eq, hinnerRead]
    · rcases List.mem_map.mp houter with ⟨L₀, _, rfl⟩
      rcases LinearForm.mem_support_subst L₀
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ω η) hq with
        ⟨outerVar, _, hqouter⟩
      exact composeActiveSubSpSharedSubst_mem_support_active ht hsr R xsInner
        outerAct readIndex ω η outerVar hqouter
  · rcases heval with ⟨i, hq⟩
    change Sum.inl q ∈
      ((R.evaluators ω i).subst
        (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
          ω η)).support at hq
    rcases LinearForm.mem_support_subst (R.evaluators ω i)
        (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
          ω η) hq with
      ⟨outerVar, _, hqouter⟩
    exact composeActiveSubSpSharedSubst_mem_support_active ht hsr R xsInner
      outerAct readIndex ω η outerVar hqouter

/-- Every single variable substitution used by the SubSp
shared-old-domain composition has support bounded by the inner evaluator
support bound. -/
theorem composeActiveSubSpSharedSubst_support_card_le
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) {substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerEval : ∀ i : Fin t,
      ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).evaluators η i).support.card ≤ substBound)
    (v : LinearActiveReadVar ReadOut AuxOut) :
    (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
      ω η v).support.card ≤ substBound := by
  cases v with
  | inl read =>
      by_cases hused : R.outerReadUsed ω read
      · simp only [composeActiveSubSpSharedSubst, hused, dite_eq_left]
        have hsubst :
            (((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).evaluators η (readIndex ω ⟨read, hused⟩)).subst
                (sharedOldDomainInnerSubst (AuxOut := AuxOut)
                  outerAct ω)).support.card ≤
              ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
                (xsInner ω)).evaluators η
                  (readIndex ω ⟨read, hused⟩)).support.card * 1 := by
          exact
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).evaluators η
                (readIndex ω ⟨read, hused⟩)).subst_support_card_le
              (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
              (fun v _hv =>
                sharedOldDomainInnerSubst_support_card_le_one
                  (AuxOut := AuxOut) outerAct ω v)
        rw [Nat.mul_one] at hsubst
        exact hsubst.trans (hinnerEval (readIndex ω ⟨read, hused⟩))
      · simp [composeActiveSubSpSharedSubst, hused, LinearForm.constForm]
  | inr aux =>
      exact (by
        simpa [composeActiveSubSpSharedSubst, LinearForm.varForm] using
          hsubst_pos)

/-- The SubSp shared-old-domain composition local-test list is the
inner SP tests followed by the substituted outer tests, so its length is
additive. -/
theorem composeActiveSubSpShared_localTests_length
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) :
    ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests (ω, η)).length =
      ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).localTests η).length + (R.localTests ω).length := by
  simp [composeActiveSubSpShared]

/-- Support bookkeeping for one SubSp §4.5 local test. -/
theorem composeActiveSubSpShared_localTest_support_card_le
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {innerTestBound outerTestBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (hinnerTest : ∀ (ω : RandOut) (η : SubSpThree F d (t - 1))
      (L : LinearForm F (LinearActiveReadVar
        (SubSpActiveRead F d (t - 1)) (Fin d → F))),
        L ∈ (concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner ω)).localTests η → L.support.card ≤ innerTestBound)
    (houterTest : ∀ (ω : RandOut)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests ω → L.support.card ≤ outerTestBound)
    (hinnerEval : ∀ (ω : RandOut) (η : SubSpThree F d (t - 1))
      (i : Fin t),
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner ω)).evaluators η i).support.card ≤ substBound)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {L : LinearForm F
      (LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests (ω, η)) :
    L.support.card ≤ max innerTestBound (outerTestBound * substBound) := by
  change L ∈
    (((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).localTests η).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
      (R.localTests ω).map
        (fun L => L.subst
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ω η))) at hL
  rw [List.mem_append] at hL
  rcases hL with hinner | houter
  · rcases List.mem_map.mp hinner with ⟨L₀, hL₀, rfl⟩
    have hsubst :
        (L₀.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)).support.card ≤
            L₀.support.card * 1 := by
      exact L₀.subst_support_card_le
        (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)
        (fun v _hv =>
          sharedOldDomainInnerSubst_support_card_le_one
            (AuxOut := AuxOut) outerAct ω v)
    rw [Nat.mul_one] at hsubst
    exact hsubst.trans
      ((hinnerTest ω η L₀ hL₀).trans (Nat.le_max_left _ _))
  · rcases List.mem_map.mp houter with ⟨L₀, hL₀, rfl⟩
    have hsubst :
        (L₀.subst
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ω η)).support.card ≤ L₀.support.card * substBound := by
      exact L₀.subst_support_card_le
        (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η)
        (fun v _hv =>
          composeActiveSubSpSharedSubst_support_card_le ht hsr R xsInner
            outerAct readIndex ω η hsubst_pos (hinnerEval ω η) v)
    exact hsubst.trans
      ((Nat.mul_le_mul_right substBound (houterTest ω L₀ hL₀)).trans
        (Nat.le_max_right _ _))

/-- Support bookkeeping for SubSp §4.5 evaluators. -/
theorem composeActiveSubSpShared_evaluator_support_card_le
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerEvalBound substBound : ℕ}
    (hsubst_pos : 1 ≤ substBound)
    (houterEval : ∀ (ω : RandOut) (i : Fin k),
      (R.evaluators ω i).support.card ≤ outerEvalBound)
    (hinnerEval : ∀ (ω : RandOut) (η : SubSpThree F d (t - 1))
      (i : Fin t),
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner ω)).evaluators η i).support.card ≤ substBound)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) (i : Fin k) :
    ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators (ω, η) i).support.card ≤
      outerEvalBound * substBound := by
  change ((R.evaluators ω i).subst
      (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
        ω η)).support.card ≤ outerEvalBound * substBound
  have hsubst :
      ((R.evaluators ω i).subst
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ω η)).support.card ≤
        (R.evaluators ω i).support.card * substBound := by
    exact (R.evaluators ω i).subst_support_card_le
      (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex ω η)
      (fun v _hv =>
        composeActiveSubSpSharedSubst_support_card_le ht hsr R xsInner outerAct
          readIndex ω η hsubst_pos (hinnerEval ω η) v)
  exact hsubst.trans (Nat.mul_le_mul_right substBound (houterEval ω i))

/-- SubSp specialization of the shared-domain composition
local-test count: one inner SP consistency equation plus the old outer tests. -/
theorem composeActiveSubSpShared_localTests_length_le
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerTestCountBound : ℕ}
    (houterTests : ∀ ω : RandOut,
      (R.localTests ω).length ≤ outerTestCountBound)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) :
    ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests (ω, η)).length ≤
      1 + outerTestCountBound := by
  rw [composeActiveSubSpShared_localTests_length ht hsr R xsInner outerAct
    readIndex hreadAct hreadPoint ω η]
  exact Nat.add_le_add
    (concretePositiveAritySubSpFixedTupleSPActiveReadData_localTests_length_le
      ht hsr (xsInner ω) η)
    (houterTests ω)

/-- SubSp specialization of the shared-domain composition
local-test support bound: the inner SP test has support at most `2`, and
substituted outer tests keep the old bound because the SubSp SP evaluators read
one active variable. -/
theorem composeActiveSubSpShared_localTest_support_card_le_concrete
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerTestBound : ℕ}
    (houterTest : ∀ (ω : RandOut)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests ω → L.support.card ≤ outerTestBound)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {L : LinearForm F
      (LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests (ω, η)) :
    L.support.card ≤ max 2 outerTestBound := by
  have h :=
    composeActiveSubSpShared_localTest_support_card_le
      (innerTestBound := 2) (outerTestBound := outerTestBound)
      (substBound := 1) ht hsr R xsInner outerAct readIndex hreadAct
      hreadPoint (by norm_num)
      (fun ω η L hL =>
        concretePositiveAritySubSpFixedTupleSPActiveReadData_localTest_support_card
          ht hsr (xsInner ω) η L hL)
      houterTest
      (fun ω η i => by
        rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator_support_card
          ht hsr (xsInner ω) η i])
      hL
  simpa [Nat.mul_one] using h

/-- SubSp specialization of the shared-domain composition
evaluator support bound. -/
theorem composeActiveSubSpShared_evaluator_support_card_le_concrete
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {outerEvalBound : ℕ}
    (houterEval : ∀ (ω : RandOut) (i : Fin k),
      (R.evaluators ω i).support.card ≤ outerEvalBound)
    (ω : RandOut) (η : SubSpThree F d (t - 1)) (i : Fin k) :
    ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators (ω, η) i).support.card ≤ outerEvalBound := by
  have h :=
    composeActiveSubSpShared_evaluator_support_card_le
      (outerEvalBound := outerEvalBound) (substBound := 1)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
      (by norm_num) houterEval
      (fun ω η i => by
        rw [concretePositiveAritySubSpFixedTupleSPActiveReadData_evaluator_support_card
          ht hsr (xsInner ω) η i])
      ω η i
  simpa [Nat.mul_one] using h

/-! ### Subspace-indexed §4.5 peripheral soundness -/

/-- Active-feasible assignments to the SubSp shared-old-domain
composed reader restrict to active-feasible assignments for each sampled
`SubSpThree` inner reader. This is the assignment-level peripheral invariant
used in the paper's Lemma 4.21 composition proof. -/
theorem composeActiveSubSpSharedInnerAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
      (xsInner ω)).ActiveAssignment
        (sharedOldDomainInnerAssignment outerAct ω A) := by
  rcases hA with ⟨active, aux, hval⟩
  refine ⟨fun S => active (ω, S), fun x => aux (Sum.inr (outerAct ω, x)), ?_⟩
  intro v
  cases v with
  | inl q =>
      simpa [sharedOldDomainInnerAssignment, activeReadEncoding,
        composeActiveSubSpShared, concretePositiveAritySubSpFixedTupleSPActiveReadData]
        using hval (Sum.inl (ω, q))
  | inr x =>
      simpa [sharedOldDomainInnerAssignment, activeReadEncoding,
        composeActiveSubSpShared, concretePositiveAritySubSpFixedTupleSPActiveReadData]
        using hval (Sum.inr (Sum.inr (outerAct ω, x)))

/-- Inner active soundness bounds one SubSp peripheral-error fiber of the
shared-old-domain composition. This is the first probabilistic
half of Lemma 4.21 for the concrete SubSp reader. -/
theorem composeActiveSubSpShared_peripheral_fiber_eventProb_le_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut,
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).ActiveSound ρ₀ εp)
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    Probability.eventProb
        (fun η : SubSpThree F d (t - 1) =>
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).toActiveReader).isErroneous η ρ₀
              (sharedOldDomainInnerAssignment outerAct ω A)) ≤
      εp := by
  exact hinnerSound ω
    (sharedOldDomainInnerAssignment outerAct ω A)
    (composeActiveSubSpSharedInnerAssignment_activeAssignment ht hsr R
      xsInner outerAct readIndex hreadAct hreadPoint hA ω)

/-- Product-form SubSp peripheral bound for the shared-old-domain
composition. If every sampled SubSp inner reader has restricted soundness at
`(ρ₀, εp)`, the total peripheral mass in the composed product sampler is at
most `εp`. -/
theorem composeActiveSubSpShared_peripheral_eventProb_le_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Nonempty RandOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut,
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).ActiveSound ρ₀ εp)
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A) :
    Probability.eventProb
        (fun sample : RandOut × SubSpThree F d (t - 1) =>
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
              (sharedOldDomainInnerAssignment outerAct sample.1 A)) ≤
      εp := by
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : RandOut × SubSpThree F d (t - 1) =>
      ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
          (sharedOldDomainInnerAssignment outerAct sample.1 A))
    (fun ω =>
      composeActiveSubSpShared_peripheral_fiber_eventProb_le_of_innerActiveSound
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint hinnerSound hA ω)

/-- The paper's §4.5 reassignment `A(G,g)` for the SubSp
shared-old-domain composition. Active reads from the old active domain `G` are
interpreted by `g`; old outer auxiliary variables keep their composed
assignment values; other active domains are filled with zero. -/
noncomputable def composeActiveSubSpSharedOuterTargetAssignmentForAct
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F := by
  classical
  exact fun
    | Sum.inl read => if R.readAct read = G then g.eval (R.readPoint read) else 0
    | Sum.inr aux => A (Sum.inr (Sum.inl aux))

/-- The sampled-local-reader specialization of the shared SubSp reassignment
`A(G,g)`, with `G = outerAct ω`. -/
noncomputable def composeActiveSubSpSharedOuterTargetAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A g

@[simp]
theorem composeActiveSubSpSharedOuterTargetAssignmentForAct_apply_inl
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (read : ReadOut) :
    composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g (Sum.inl read) =
      if R.readAct read = G then g.eval (R.readPoint read) else 0 := by
  classical
  simp [composeActiveSubSpSharedOuterTargetAssignmentForAct]

@[simp]
theorem composeActiveSubSpSharedOuterTargetAssignmentForAct_apply_inr
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g (Sum.inr aux) =
      A (Sum.inr (Sum.inl aux)) := by
  rfl

/-- The fixed-domain shared SubSp reassignment `A(G,g)` is active-feasible for
the outer restricted reader. -/
theorem composeActiveSubSpSharedOuterTargetAssignmentForAct_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g) := by
  classical
  refine ⟨fun Gother => if Gother = G then g else LDF.zero _ _, fun aux =>
    A (Sum.inr (Sum.inl aux)), ?_⟩
  intro v
  cases v with
  | inl read =>
      by_cases h : R.readAct read = G
      · simp [composeActiveSubSpSharedOuterTargetAssignmentForAct,
          activeReadEncoding, h]
      · simp [composeActiveSubSpSharedOuterTargetAssignmentForAct,
          activeReadEncoding, h]
        symm
        exact LDF.zero_eval d r _
  | inr aux =>
      simp [composeActiveSubSpSharedOuterTargetAssignmentForAct,
        activeReadEncoding]

/-- The sampled shared SubSp reassignment `A(outerAct ω,g)` is active-feasible
for the outer restricted reader. -/
theorem composeActiveSubSpSharedOuterTargetAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  exact composeActiveSubSpSharedOuterTargetAssignmentForAct_activeAssignment
    hsr R (outerAct ω) A g

/-- The assignment on outer representation variables induced by one
SubSp shared-old-domain composed local reader. Outer active reads
are interpreted by the sampled SubSp inner evaluator; old outer auxiliaries are
read directly. -/
def composeActiveSubSpSharedOuterAssignment
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : SubSpThree F d (t - 1))
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  fun v => (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
    ω η v).eval A

/-- On an active read touched by the sampled outer local reader, the raw
SubSp-substituted assignment and the shared SubSp target reassignment agree
whenever the inner evaluator tuple is represented by `g`. -/
theorem composeActiveSubSpSharedOuterAssignment_eq_target_of_outerReadUsed
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).toActiveReader)
            η (sharedOldDomainInnerAssignment outerAct ω A) i =
          g.eval ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).xs i))
    (read : ReadOut) (hused : R.outerReadUsed ω read) :
    composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct readIndex
        ω η A (Sum.inl read) =
      composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g
        (Sum.inl read) := by
  classical
  have hidx := hmatch (readIndex ω ⟨read, hused⟩)
  simp [composeActiveSubSpSharedOuterAssignment, composeActiveSubSpSharedSubst,
    hused, LinearForm.subst_eval, sharedOldDomainInnerSubst,
    sharedOldDomainInnerAssignment, composeActiveSubSpSharedOuterTargetAssignment,
    composeActiveSubSpSharedOuterTargetAssignmentForAct, hreadAct ω read hused,
    hreadPoint ω read hused, ConcreteTupleReader.evaluator,
    ActiveReadTupleData.toActiveReader,
    concretePositiveAritySubSpFixedTupleSPActiveReadData] at hidx ⊢
  exact hidx

/-- The raw SubSp-substituted assignment and the shared SubSp target
reassignment agree on old outer auxiliary variables. -/
theorem composeActiveSubSpSharedOuterAssignment_eq_target_aux
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : SubSpThree F d (t - 1))
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct readIndex
        ω η A (Sum.inr aux) =
      composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g
        (Sum.inr aux) := by
  simp [composeActiveSubSpSharedOuterAssignment, composeActiveSubSpSharedSubst,
    composeActiveSubSpSharedOuterTargetAssignment,
    composeActiveSubSpSharedOuterTargetAssignmentForAct]

/-- If the SubSp shared composed local reader accepts, then the
sampled inner `SubSpThree` reader accepts under the shared-old-domain induced
assignment. This is the peripheral projection for the Lemma 4.2
sampler. -/
theorem composeActiveSubSpShared_inner_accepts_of_accepts
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A) :
    ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
      (xsInner ω)).toActiveReader).accepts η
        (sharedOldDomainInnerAssignment outerAct ω A) := by
  intro L hL
  have hL' :
      L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) ∈
        (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).localTests (ω, η) := by
    change L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) ∈
      (((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).localTests η).map
          (fun L => L.subst
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
        (R.localTests ω).map
          (fun L => L.subst
            (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct
              readIndex ω η)))
    rw [List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc
    (L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) hL'
  replace hzero :=
    (LinearForm.subst_eval L
      (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) A).symm.trans hzero
  have hcongr :
      L.eval
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).eval A) =
        L.eval (sharedOldDomainInnerAssignment outerAct ω A) := by
    apply LinearForm.eval_congr_on_support
    intro v _hv
    exact sharedOldDomainInnerSubst_eval (AuxOut := AuxOut) outerAct ω A v
  exact hcongr.symm.trans hzero

/-- If the SubSp shared composed local reader accepts, then the
outer reader accepts under the assignment obtained by substituting touched
active reads with inner `SubSpThree` evaluator values. -/
theorem composeActiveSubSpShared_outer_accepts_of_accepts
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A) :
    R.toActiveReader.accepts ω
      (composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct
        readIndex ω η A) := by
  intro L hL
  have hL' :
      L.subst
          (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
            ω η) ∈
        (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).localTests (ω, η) := by
    change L.subst
        (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
          ω η) ∈
      (((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).localTests η).map
          (fun L => L.subst
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
        (R.localTests ω).map
          (fun L => L.subst
            (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct
              readIndex ω η)))
    rw [List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc
    (L.subst
      (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
        ω η)) hL'
  replace hzero :=
    (LinearForm.subst_eval L
      (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct readIndex
        ω η) A).symm.trans hzero
  exact hzero

/-- The SubSp shared composed evaluator is the outer evaluator
evaluated under the induced outer assignment. -/
theorem composeActiveSubSpShared_evaluator_eq_outer
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : SubSpThree F d (t - 1))
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (i : Fin k) :
    ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).evaluator (ω, η) A i =
      R.toActiveReader.evaluator ω
        (composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct
          readIndex ω η A) i := by
  simp [ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader,
    composeActiveSubSpShared, LinearForm.subst_eval]
  change (R.evaluators ω i).eval
      (fun v => (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct
        readIndex ω η v).eval A) =
    (R.evaluators ω i).eval
      (fun v => (composeActiveSubSpSharedSubst ht hsr R xsInner outerAct
        readIndex ω η v).eval A)
  rfl

/-- The SubSp shared composed domain assignment agrees with the
outer domain assignment under the induced outer assignment. -/
theorem composeActiveSubSpShared_domainAssignment_eq_outer
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : SubSpThree F d (t - 1))
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
      ConcreteTupleReader.domainAssignment R.toActiveReader
        (composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct
          readIndex ω η A) =
      ConcreteTupleReader.domainAssignment
        ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader) A := by
  funext x
  simp [ConcreteTupleReader.domainAssignment, ActiveReadTupleData.toActiveReader,
    composeActiveSubSpSharedOuterAssignment, composeActiveSubSpSharedSubst,
    LinearActiveReadVar.aux, composeActiveSubSpShared]

/-- Core semantic projection for the SubSp shared-old-domain
composition: if the composed local reader is erroneous, then the outer local
reader is erroneous under the assignment obtained by substituting active reads
with the sampled inner `SubSpThree` evaluator values. -/
theorem composeActiveSubSpShared_outer_isErroneous_of_composed_isErroneous
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)} {ρ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct
        readIndex ω η A) := by
  rcases herr with ⟨hacc, hbad⟩
  refine ⟨composeActiveSubSpShared_outer_accepts_of_accepts ht hsr R xsInner
    outerAct readIndex hreadAct hreadPoint hacc, ?_⟩
  intro f hf
  have hf_composed :
      D.IsPermissible ρ
        (ConcreteTupleReader.domainAssignment
          ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
            hreadAct hreadPoint).toActiveReader) A) f := by
    rw [← composeActiveSubSpShared_domainAssignment_eq_outer ht hsr R xsInner
      outerAct readIndex hreadAct hreadPoint ω η A]
    exact hf
  rcases hbad f hf_composed with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  intro houter
  apply hi
  rw [composeActiveSubSpShared_evaluator_eq_outer ht hsr R xsInner outerAct
    readIndex hreadAct hreadPoint]
  exact houter

/-- Non-peripheral witness extraction for the SubSp
shared-old-domain composition. If the composed reader accepts and the sampled
inner SubSp reader is not erroneous, then some permissible old-active-domain
LDF matches all inner evaluator outputs. -/
theorem composeActiveSubSpShared_exists_inner_permissible_matching_of_not_isErroneous
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)} {ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A)
    (hnot :
      ¬ ConcreteTupleReader.isErroneous
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).toActiveReader)
          η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)) :
    ∃ g : LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      (spDomain F d s r hsr).IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
        ∀ i : Fin t,
          ConcreteTupleReader.evaluator
              ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
                (xsInner ω)).toActiveReader)
              η (sharedOldDomainInnerAssignment outerAct ω A) i =
            g.eval ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).xs i) := by
  have hinnerAcc :
      ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).toActiveReader).accepts η
          (sharedOldDomainInnerAssignment outerAct ω A) :=
    composeActiveSubSpShared_inner_accepts_of_accepts ht hsr R xsInner outerAct
      readIndex hreadAct hreadPoint hacc
  by_contra hnone
  apply hnot
  refine ⟨hinnerAcc, ?_⟩
  intro g hg
  by_contra hnomismatch
  apply hnone
  refine ⟨g, hg, ?_⟩
  intro i
  by_contra hne
  exact hnomismatch ⟨i, hne⟩

/-- Core-error transport for the SubSp shared-old-domain
composition. If the composed local reader is `ρ`-erroneous and the inner
evaluator tuple is represented by `g`, then the outer local reader is
`ρ`-erroneous under the paper reassignment `A(G,g)`. -/
theorem composeActiveSubSpShared_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)} {ρ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).toActiveReader)
            η (sharedOldDomainInnerAssignment outerAct ω A) i =
          g.eval ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).xs i)) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  let raw := composeActiveSubSpSharedOuterAssignment ht hsr R xsInner outerAct
    readIndex ω η A
  let target := composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g
  have hrawErr :
      R.toActiveReader.isErroneous ω ρ raw :=
    composeActiveSubSpShared_outer_isErroneous_of_composed_isErroneous ht hsr R
      xsInner outerAct readIndex hreadAct hreadPoint herr
  rcases hrawErr with ⟨hrawAcc, hrawBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval target = L.eval raw := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact (composeActiveSubSpSharedOuterAssignment_eq_target_of_outerReadUsed
          ht hsr R xsInner outerAct readIndex hreadAct hreadPoint g hmatch
          read (Or.inl ⟨L, hL, hv⟩)).symm
    | inr aux =>
        exact (composeActiveSubSpSharedOuterAssignment_eq_target_aux ht hsr R
          xsInner outerAct readIndex ω η A g aux).symm
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω target i =
          R.toActiveReader.evaluator ω raw i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact (composeActiveSubSpSharedOuterAssignment_eq_target_of_outerReadUsed
          ht hsr R xsInner outerAct readIndex hreadAct hreadPoint g hmatch
          read (Or.inr ⟨i, hv⟩)).symm
    | inr aux =>
        exact (composeActiveSubSpSharedOuterAssignment_eq_target_aux ht hsr R
          xsInner outerAct readIndex ω η A g aux).symm
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader raw =
        ConcreteTupleReader.domainAssignment R.toActiveReader target := by
    funext x
    simp [raw, target, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, composeActiveSubSpSharedOuterAssignment,
      composeActiveSubSpSharedSubst, composeActiveSubSpSharedOuterTargetAssignment,
      LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval target = 0
    exact (htest_eval L hL).trans (hrawAcc L hL)
  · intro f hf
    have hf_raw :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader raw) f := by
      rwa [hdomain]
    rcases hrawBad f hf_raw with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro htarget
    apply hi
    rw [← heval_eval i]
    exact htarget

/-- Local core package for the SubSp shared-old-domain
composition. A composed erroneous local reader whose inner component is not
peripheral supplies a permissible target `g` for the old active domain such
that the paper reassignment `A(G,g)` is active-feasible and makes the
outer local reader erroneous. -/
theorem composeActiveSubSpShared_exists_outer_target_isErroneous_of_core_composed_isErroneous
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)} {ρ ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (hnotInner :
      ¬ ConcreteTupleReader.isErroneous
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).toActiveReader)
          η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)) :
    ∃ g : LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      (spDomain F d s r hsr).IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xsInner ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
        R.ActiveAssignment
          (composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  rcases herr with ⟨hacc, hbad⟩
  rcases composeActiveSubSpShared_exists_inner_permissible_matching_of_not_isErroneous
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint hacc hnotInner with
    ⟨g, hg_perm, hg_match⟩
  refine ⟨g, hg_perm,
    composeActiveSubSpSharedOuterTargetAssignment_activeAssignment hsr R outerAct
      ω A g, ?_⟩
  exact
    composeActiveSubSpShared_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint ⟨hacc, hbad⟩
      g hg_match

/-- Event-level peripheral/core split for the SubSp
shared-old-domain composition. Every erroneous composed sample is either
peripheral, meaning the sampled inner SubSp reader is already `ρ₀`-erroneous,
or core, meaning it supplies a `ρ₀`-permissible LDF `g` that makes the outer
sampled reader erroneous under the paper reassignment `A(G,g)`. -/
theorem composeActiveSubSpShared_isErroneous_imp_peripheral_or_outer_target
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : SubSpThree F d (t - 1)} {ρ ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    ConcreteTupleReader.isErroneous
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).toActiveReader)
        η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A) ∨
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀
            (ConcreteTupleReader.domainAssignment
              ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
                (xsInner ω)).toActiveReader)
              (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  by_cases hinner :
      ConcreteTupleReader.isErroneous
        ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
          (xsInner ω)).toActiveReader)
        η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)
  · exact Or.inl hinner
  · right
    rcases composeActiveSubSpShared_exists_outer_target_isErroneous_of_core_composed_isErroneous
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint herr hinner with
      ⟨g, hgperm, _hactive, herrOuter⟩
    exact ⟨g, hgperm, herrOuter⟩

/-- Fixed-active-domain core union bound for the SubSp
shared-old-domain composition. For a fixed old active domain `G`, if each
sample in `Core` is erroneous under one of the paper assignments `A(G,g)` from
a finite target list, then restricted soundness of the original reader bounds
the mass of `Core` by `#targets * ε`. -/
theorem composeActiveSubSpSharedOuterTargetForAct_eventProb_core_le_card_mul
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g)) :
    Probability.eventProb Core ≤ (targets.card : ℝ) * ε := by
  exact PCP.DFKRS.ActiveReadTupleData.activeSound_eventProb_core_le_card_mul
    R hsound targets
    (fun g => composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g)
    (fun g _hg =>
      composeActiveSubSpSharedOuterTargetAssignmentForAct_activeAssignment
        hsr R G A g)
    Core hCore

/-- Fixed-active-domain core bound for the SubSp shared-old-domain
composition after applying the paper's Claim 4.14 square-gap permissible-list
estimate. This is the `γ(G) ≤ (2/ρ')·ε` step of Lemma 4.21 for one old active
domain `G`. -/
theorem composeActiveSubSpSharedOuterTargetForAct_eventProb_core_le_two_div_mul
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε) (hε_nonneg : 0 ≤ ε)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (a : (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ a g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  let targets := domainPermissibleLDFs (spDomain F d s r hsr) a ρ₀
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g,
      (mem_domainPermissibleLDFs_iff (spDomain F d s r hsr) a ρ₀ g).mpr
        hgperm,
      herr⟩
  have hcore :
      Probability.eventProb Core ≤ (targets.card : ℝ) * ε :=
    composeActiveSubSpSharedOuterTargetForAct_eventProb_core_le_card_mul hsr R
      hsound G A targets Core hCore_targets
  have hcard : (targets.card : ℝ) ≤ 2 / ρ₀ := by
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      (spDomain F d s r hsr) (by rw [spDomain_param]) a hρ₀_pos hsquare
  exact hcore.trans (mul_le_mul_of_nonneg_right hcard hε_nonneg)

/-- The paper's global §4.5 maximizer assignment for the SubSp
shared-old-domain composition. After choosing one LDF for each old active
domain `G`, this assignment installs `chosen G` on that active domain and keeps
the old outer auxiliary values from the composed assignment `A`. -/
noncomputable def composeActiveSubSpSharedOuterChosenAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F
  | Sum.inl read => (chosen (R.readAct read)).eval (R.readPoint read)
  | Sum.inr aux => A (Sum.inr (Sum.inl aux))

@[simp]
theorem composeActiveSubSpSharedOuterChosenAssignment_apply_inl
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (read : ReadOut) :
    composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen
        (Sum.inl read) =
      (chosen (R.readAct read)).eval (R.readPoint read) := by
  rfl

@[simp]
theorem composeActiveSubSpSharedOuterChosenAssignment_apply_inr
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen
        (Sum.inr aux) =
      A (Sum.inr (Sum.inl aux)) := by
  rfl

/-- The global chosen assignment is active-feasible for the outer restricted
reader. -/
theorem composeActiveSubSpSharedOuterChosenAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen) := by
  refine ⟨chosen, fun aux => A (Sum.inr (Sum.inl aux)), ?_⟩
  intro v
  cases v with
  | inl read =>
      simp [composeActiveSubSpSharedOuterChosenAssignment, activeReadEncoding]
  | inr aux =>
      simp [composeActiveSubSpSharedOuterChosenAssignment, activeReadEncoding]

/-- On active reads touched by the sampled outer local reader, the global
chosen assignment agrees with the fiberwise SubSp reassignment for
`G = outerAct ω`. -/
theorem composeActiveSubSpSharedOuterChosenAssignment_eq_target_of_outerReadUsed
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ω : RandOut}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (read : ReadOut) (hused : R.outerReadUsed ω read) :
    composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen
        (Sum.inl read) =
      composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inl read) := by
  classical
  simp [composeActiveSubSpSharedOuterChosenAssignment,
    composeActiveSubSpSharedOuterTargetAssignmentForAct, hreadAct ω read hused]

/-- The global chosen assignment and the fiberwise SubSp reassignment agree on
old outer auxiliary variables. -/
theorem composeActiveSubSpSharedOuterChosenAssignment_eq_target_aux
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen
        (Sum.inr aux) =
      composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inr aux) := by
  simp [composeActiveSubSpSharedOuterChosenAssignment,
    composeActiveSubSpSharedOuterTargetAssignmentForAct]

/-- The chosen α(G) fiber event is a subevent of the erroneous event under the
single global maximizer assignment. -/
theorem composeActiveSubSpShared_outer_chosen_isErroneous_of_target_isErroneous
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ω : RandOut} {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (herr :
      R.toActiveReader.isErroneous ω ρ
        (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
          (outerAct ω) A (chosen (outerAct ω)))) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen) := by
  let target :=
    composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
      (chosen (outerAct ω))
  let global := composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen
  rcases herr with ⟨htargetAcc, htargetBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval global = L.eval target := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact composeActiveSubSpSharedOuterChosenAssignment_eq_target_of_outerReadUsed
          hsr R outerAct hreadAct A chosen read (Or.inl ⟨L, hL, hv⟩)
    | inr aux =>
        exact composeActiveSubSpSharedOuterChosenAssignment_eq_target_aux
          hsr R outerAct ω A chosen aux
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω global i =
          R.toActiveReader.evaluator ω target i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact composeActiveSubSpSharedOuterChosenAssignment_eq_target_of_outerReadUsed
          hsr R outerAct hreadAct A chosen read (Or.inr ⟨i, hv⟩)
    | inr aux =>
        exact composeActiveSubSpSharedOuterChosenAssignment_eq_target_aux
          hsr R outerAct ω A chosen aux
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader target =
        ConcreteTupleReader.domainAssignment R.toActiveReader global := by
    funext x
    simp [target, global, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval global = 0
    exact (htest_eval L hL).trans (htargetAcc L hL)
  · intro f hf
    have hf_target :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader target) f := by
      rwa [hdomain]
    rcases htargetBad f hf_target with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro hglobal
    apply hi
    rw [← heval_eval i]
    exact hglobal

/-- Core-event decomposition over old active domains and permissible targets
for the SubSp shared-old-domain syntax. A core sample with active
domain `outerAct ω` is covered by the unique old active domain and one
permissible target LDF. -/
theorem composeActiveSubSpShared_core_eventProb_le_sigma_target_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
            (outerAct ω) A g)) :
    Probability.eventProb Core ≤
      ∑ item :
        Σ G : ActOut,
          {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  item.1 A item.2.1)) := by
  classical
  let E :
      (Σ G : ActOut,
        {g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg // g ∈ targets G}) →
        RandOut → Prop :=
    fun item ω =>
      outerAct ω = item.1 ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R item.1
            A item.2.1)
  have hmono :
      ∀ ω, Core ω → ∃ item, E item ω := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgmem, herr⟩
    exact ⟨⟨outerAct ω, ⟨g, hgmem⟩⟩, rfl, herr⟩
  calc
    Probability.eventProb Core
        ≤ Probability.eventProb (fun ω => ∃ item, E item ω) :=
          Probability.eventProb_mono hmono
    _ ≤ ∑ item, Probability.eventProb (E item) :=
          Probability.eventProb_exists_le_sum E

/-- Finite maximizers for the SubSp α(G,g) quantities. For each
old active domain `G`, choose a target whose erroneous mass is maximal among
the finite target list; if the list is empty, choose the zero LDF. -/
theorem exists_composeActiveSubSpShared_target_event_maximizers
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      ∀ (G : ActOut)
          (g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := by
  classical
  have hperG :
      ∀ G : ActOut,
        ∃ chosen : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg,
          ∀ g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg,
            g ∈ targets G →
              Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveSubSpSharedOuterTargetAssignmentForAct
                          hsr R G A g)) ≤
                Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveSubSpSharedOuterTargetAssignmentForAct
                          hsr R G A chosen)) := by
    intro G
    by_cases hne : (targets G).Nonempty
    · rcases Finset.exists_max_image (targets G)
          (fun g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg =>
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A g))) hne with
        ⟨chosen, _hchosen_mem, hmax⟩
      exact ⟨chosen, fun g hg => hmax g hg⟩
    · exact ⟨LDF.zero (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        fun g hg => False.elim (hne ⟨g, hg⟩)⟩
  choose chosen hchosen using hperG
  exact ⟨chosen, hchosen⟩

/-- The finite α(G,g)-to-α(G) sum inequality for the SubSp
shared-old-domain syntax. -/
theorem composeActiveSubSpShared_sigma_target_sum_le_chosen_card_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hchosen :
      ∀ (G : ActOut)
          (g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G)))) :
    (∑ item :
        Σ G : ActOut,
          {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  item.1 A item.2.1))) ≤
      ∑ G : ActOut,
        ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G
                    A (chosen G))) := by
  classical
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum ?_
  intro G _hG
  calc
    (∑ g : {g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = G ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A
                  g.1)))
        ≤ ∑ _g : {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := by
          exact Finset.sum_le_sum (fun g _hg => hchosen G g.1 g.2)
    _ = ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A
                    (chosen G))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard :
              Fintype.card {g : LDF F (spDomain F d s r hsr).dim
                  (spDomain F d s r hsr).upperDeg // g ∈ targets G} =
                (targets G).card := by
            exact Fintype.card_coe (targets G)
          rw [hcard]

/-- Core bound after taking the paper's finite α(G) maximizers, in the
SubSp shared-old-domain syntax. -/
theorem exists_composeActiveSubSpShared_core_eventProb_le_chosen_card_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
            (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := by
  classical
  rcases exists_composeActiveSubSpShared_target_event_maximizers hsr R
      outerAct A targets with
    ⟨chosen, hchosen⟩
  refine ⟨chosen, ?_⟩
  exact
    (composeActiveSubSpShared_core_eventProb_le_sigma_target_sum hsr R outerAct
      A targets Core hCore).trans
      (composeActiveSubSpShared_sigma_target_sum_le_chosen_card_sum hsr R
        outerAct A targets chosen hchosen)

/-- The chosen α(G) fiber sum is a single event evaluated at the active domain
of the sampled outer local reader. -/
theorem composeActiveSubSpShared_chosen_fiber_eventProb_sum_eq
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    (∑ G : ActOut,
      Probability.eventProb
        (fun ω =>
          outerAct ω = G ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A
                (chosen G)))) =
      Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A (chosen (outerAct ω)))) := by
  exact DHK.eventProb_fiber_sum_eq outerAct
    (fun G ω =>
      R.toActiveReader.isErroneous ω ρ
        (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R G A
          (chosen G)))

/-- Core bound after the paper's α(G) maximizers and a uniform permissible-list
size estimate. In the intended Lemma 4.21 use, `B = 2 / ρ'`. -/
theorem exists_composeActiveSubSpShared_core_eventProb_le_cardBound_mul_chosen_event
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (B : ℝ)
    (hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ B)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
            (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
  classical
  rcases exists_composeActiveSubSpShared_core_eventProb_le_chosen_card_sum hsr R
      outerAct A targets Core hCore with
    ⟨chosen, hcore⟩
  refine ⟨chosen, ?_⟩
  have hweighted :
      (∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G)))) ≤
        ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := by
    refine Finset.sum_le_sum ?_
    intro G _hG
    exact mul_le_mul_of_nonneg_right (hcard G) (Probability.eventProb_nonneg _)
  calc
    Probability.eventProb Core
        ≤ ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := hcore
    _ ≤ ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := hweighted
    _ = B *
          ∑ G : ActOut,
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                      G A (chosen G))) := by
          rw [Finset.mul_sum]
    _ = B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
          rw [composeActiveSubSpShared_chosen_fiber_eventProb_sum_eq hsr R
            outerAct A chosen]

/-- All-active-domain core bound after Claim 4.14, for the SubSp
shared-old-domain syntax. The domain parameter equality is discharged from
`spDomain_param`. -/
theorem exists_composeActiveSubSpShared_core_eventProb_le_two_div_mul_chosen_event
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ ρ₀ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
  classical
  let targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :=
    fun G => domainPermissibleLDFs (spDomain F d s r hsr) (aOf G) ρ₀
  have hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ 2 / ρ₀ := by
    intro G
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      (spDomain F d s r hsr) (by rw [spDomain_param]) (aOf G) hρ₀_pos
      hsquare
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets (outerAct ω) ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g,
      (mem_domainPermissibleLDFs_iff (spDomain F d s r hsr)
        (aOf (outerAct ω)) ρ₀ g).mpr hgperm,
      herr⟩
  exact
    exists_composeActiveSubSpShared_core_eventProb_le_cardBound_mul_chosen_event
      hsr R outerAct A targets (2 / ρ₀) hcard Core hCore_targets

/-- The chosen α(G)-fiber event is bounded by the original reader's restricted
soundness using the single global maximizer assignment. -/
theorem composeActiveSubSpShared_chosen_eventProb_le_activeSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A (chosen (outerAct ω)))) ≤
      ε := by
  exact
    (Probability.eventProb_mono (fun ω hω =>
      composeActiveSubSpShared_outer_chosen_isErroneous_of_target_isErroneous
        hsr R outerAct hreadAct A chosen hω)).trans
      (hsound (composeActiveSubSpSharedOuterChosenAssignment hsr R A chosen)
        (composeActiveSubSpSharedOuterChosenAssignment_activeAssignment hsr R A
          chosen))

/-- All-active-domain core estimate in Lemma 4.21 form for the SubSp shared-old-domain syntax. -/
theorem composeActiveSubSpShared_core_eventProb_le_two_div_mul_activeSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  rcases exists_composeActiveSubSpShared_core_eventProb_le_two_div_mul_chosen_event
      hsr R outerAct A aOf hρ₀_pos hsquare Core hCore with
    ⟨chosen, hcore⟩
  have hchosen :
      Probability.eventProb
          (fun ω =>
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                (outerAct ω) A (chosen (outerAct ω)))) ≤
        ε :=
    composeActiveSubSpShared_chosen_eventProb_le_activeSound hsr R outerAct
      hreadAct hsound A chosen
  calc
    Probability.eventProb Core
        ≤ (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := hcore
    _ ≤ (2 / ρ₀) * ε := by
          exact mul_le_mul_of_nonneg_left hchosen
            (div_nonneg (by norm_num) hρ₀_pos.le)

/-! ### Shared-family SubSp §4.5 composition -/

/-- Equation-indexed SubSp §4.5 composition.  This is the
shared-family version of `composeActiveSubSpShared`: each equation fiber is
composed with the `SubSpThree` reader generated from the old active variables
touched by that outer local reader. -/
noncomputable def composeActiveSubSpSharedFamily
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read) :
    SharedActiveReadTupleFamily D (spDomain F ((t - 1) + 3) s r hsr) Eq
      (Local × SubSpThree F d (t - 1)) k
      (Eq × Local × SubSpRand F d)
      (Local × SubSpActiveRead F d (t - 1))
      (AuxOut ⊕ (ActOut × (Fin d → F))) where
  xs := R.xs
  readAct := fun e q => (e, q.1, q.2.1)
  readPoint := fun _ q => q.2.2
  readPoint_mem := by
    intro _ q
    rw [spDomain_param]
    exact Finset.mem_univ q.2.2
  domainVarAux := fun x => Sum.inl (R.domainVarAux x)
  localTests := fun e ωη =>
    ((concretePositiveAritySubSpFixedTupleSPActiveReadData
        ht hsr (xsInner e ωη.1)).localTests ωη.2).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) (outerAct e) ωη.1)) ++
      ((R.toData e).localTests ωη.1).map
        (fun L => L.subst
          (composeActiveSubSpSharedSubst ht hsr (R.toData e) (xsInner e)
            (outerAct e) (readIndex e) ωη.1 ωη.2))
  evaluators := fun e ωη i =>
    ((R.toData e).evaluators ωη.1 i).subst
      (composeActiveSubSpSharedSubst ht hsr (R.toData e) (xsInner e)
        (outerAct e) (readIndex e) ωη.1 ωη.2)
  activeEncoding := fun f q =>
    (concretePositiveAritySubSpFixedTupleSPActiveReadData
      ht hsr (xsInner q.1 q.2.1)).activeEncoding
        (R.activeEncoding f (outerAct q.1 q.2.1)) q.2.2
  auxEncoding := fun f v =>
    match v with
    | Sum.inl u => R.auxEncoding f u
    | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f e ωη L hL
    let C :=
      composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)
    let Ashared :
        LinearActiveReadVar (Local × SubSpActiveRead F d (t - 1))
          (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
      activeReadEncoding (ADom := spDomain F ((t - 1) + 3) s r hsr)
        (fun q : Local × SubSpActiveRead F d (t - 1) => (e, q.1, q.2.1))
        (fun q : Local × SubSpActiveRead F d (t - 1) => q.2.2)
        (fun q : Eq × Local × SubSpRand F d =>
          (concretePositiveAritySubSpFixedTupleSPActiveReadData
            ht hsr (xsInner q.1 q.2.1)).activeEncoding
              (R.activeEncoding f (outerAct q.1 q.2.1)) q.2.2)
        (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
          match v with
          | Sum.inl u => R.auxEncoding f u
          | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)
    have hassign :
        Ashared =
          activeReadEncoding (ADom := spDomain F ((t - 1) + 3) s r hsr)
            C.readAct C.readPoint (C.activeEncoding f) (C.auxEncoding f) := by
      funext v
      cases v with
      | inl q =>
          simp [Ashared, C, composeActiveSubSpShared,
            SharedActiveReadTupleFamily.toData, activeReadEncoding]
      | inr val =>
          cases val <;>
            simp [Ashared, C, composeActiveSubSpShared,
              SharedActiveReadTupleFamily.toData, activeReadEncoding]
    change L.eval Ashared = 0
    rw [hassign]
    exact C.encoding_accepts f ωη L hL
  encoding_evaluator := by
    intro f e ωη i
    let C :=
      composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)
    let Ashared :
        LinearActiveReadVar (Local × SubSpActiveRead F d (t - 1))
          (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
      activeReadEncoding (ADom := spDomain F ((t - 1) + 3) s r hsr)
        (fun q : Local × SubSpActiveRead F d (t - 1) => (e, q.1, q.2.1))
        (fun q : Local × SubSpActiveRead F d (t - 1) => q.2.2)
        (fun q : Eq × Local × SubSpRand F d =>
          (concretePositiveAritySubSpFixedTupleSPActiveReadData
            ht hsr (xsInner q.1 q.2.1)).activeEncoding
              (R.activeEncoding f (outerAct q.1 q.2.1)) q.2.2)
        (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
          match v with
          | Sum.inl u => R.auxEncoding f u
          | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)
    have hassign :
        Ashared =
          activeReadEncoding (ADom := spDomain F ((t - 1) + 3) s r hsr)
            C.readAct C.readPoint (C.activeEncoding f) (C.auxEncoding f) := by
      funext v
      cases v with
      | inl q =>
          simp [Ashared, C, composeActiveSubSpShared,
            SharedActiveReadTupleFamily.toData, activeReadEncoding]
      | inr val =>
          cases val <;>
            simp [Ashared, C, composeActiveSubSpShared,
              SharedActiveReadTupleFamily.toData, activeReadEncoding]
    change (((R.toData e).evaluators ωη.1 i).subst
        (composeActiveSubSpSharedSubst ht hsr (R.toData e) (xsInner e)
          (outerAct e) (readIndex e) ωη.1 ωη.2)).eval Ashared =
      f.eval (R.xs e i)
    rw [hassign]
    exact C.encoding_evaluator f ωη i

/-- The local-test list of the shared-family SubSp composition is exactly the
one-equation composed local-test list in each equation fiber. -/
theorem composeActiveSubSpSharedFamily_localTests
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × SubSpThree F d (t - 1)) :
    (composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).localTests e ωη =
      (composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)).localTests ωη := by
  rfl

/-- The evaluator forms of the shared-family SubSp composition are exactly the
one-equation composed evaluator forms in each equation fiber. -/
theorem composeActiveSubSpSharedFamily_evaluator
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × SubSpThree F d (t - 1)) (i : Fin k) :
    (composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).evaluators e ωη i =
      (composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)).evaluators ωη i := by
  rfl

/-- Shared-family form of the concrete single-active-domain invariant: every
active read used by one composed local reader belongs to the current local
sample and sampled SubSp active domain. -/
theorem composeActiveSubSpSharedFamily_outerReadUsed_active
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {e : Eq} {ω : Local} {η : SubSpThree F d (t - 1)}
    {q : Local × SubSpActiveRead F d (t - 1)}
    (hused :
      ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toData e).outerReadUsed (ω, η) q) :
    q.1 = ω ∧ q.2.1 = η.1 := by
  have husedOne :
      (composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)).outerReadUsed (ω, η) q := by
    unfold ActiveReadTupleData.outerReadUsed at hused ⊢
    simpa [composeActiveSubSpSharedFamily, composeActiveSubSpShared,
      SharedActiveReadTupleFamily.toData] using hused
  exact composeActiveSubSpShared_outerReadUsed_active ht hsr (R.toData e)
    (xsInner e) (outerAct e) (readIndex e) (hreadAct e) (hreadPoint e) husedOne

/-- Read-act form of `composeActiveSubSpSharedFamily_outerReadUsed_active`.
This is the concrete `hreadAct` argument for the next §4.5 CR composition
round, with active domains indexed by `(equation, outer sample, sampled
subspace)`. -/
theorem composeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {e : Eq} {ω : Local} {η : SubSpThree F d (t - 1)}
    (q : Local × SubSpActiveRead F d (t - 1))
    (hused :
      ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toData e).outerReadUsed (ω, η) q) :
    (composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).readAct e q = (e, ω, η.1) := by
  rcases composeActiveSubSpSharedFamily_outerReadUsed_active ht hsr R xsInner
      outerAct readIndex hreadAct hreadPoint hused with
    ⟨hqω, hqη⟩
  simp [composeActiveSubSpSharedFamily, hqω, hqη]

/-- Active-feasible assignments for an equation fiber of the shared-family
SubSp composition restrict to active-feasible assignments for the corresponding
one-equation composed reader by fixing the equation tag in active-domain names. -/
theorem composeActiveSubSpSharedFamily_activeAssignment_to_composed
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq)
    {A : LinearActiveReadVar (Local × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toData e).ActiveAssignment A) :
    (composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
      (readIndex e) (hreadAct e) (hreadPoint e)).ActiveAssignment A := by
  rcases hA with ⟨active, aux, hA⟩
  refine ⟨fun q : Local × SubSpRand F d => active (e, q.1, q.2), aux, ?_⟩
  intro v
  have hv := hA v
  cases v with
  | inl q =>
      exact hv
  | inr u =>
      exact hv

/-- Fixed-equation product-form peripheral bound for the shared-family SubSp composition.
This is the family-level form of the peripheral half of Lemma 4.21 used by the CR/LDF
reader constructor. -/
theorem composeActiveSubSpSharedFamily_peripheral_eventProb_le_of_innerActiveSound
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [Fintype Local] [Nonempty Local]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ (e : Eq) (ω : Local),
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner e ω)).ActiveSound ρ₀ εp)
    (e : Eq)
    {A : LinearActiveReadVar (Local × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toData e).ActiveAssignment A) :
    Probability.eventProb
        (fun sample : Local × SubSpThree F d (t - 1) =>
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner e sample.1)).toActiveReader).isErroneous sample.2 ρ₀
              (sharedOldDomainInnerAssignment (outerAct e) sample.1 A)) ≤
      εp := by
  exact
    composeActiveSubSpShared_peripheral_eventProb_le_of_innerActiveSound
      ht hsr (R.toData e) (xsInner e) (outerAct e) (readIndex e)
      (hreadAct e) (hreadPoint e) (fun ω => hinnerSound e ω)
      (composeActiveSubSpSharedFamily_activeAssignment_to_composed ht hsr R
        xsInner outerAct readIndex hreadAct hreadPoint e hA)

/-- Local-test count for the shared-family SubSp §4.5 composition. -/
theorem composeActiveSubSpSharedFamily_localTests_length_le
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerTestCountBound : ℕ}
    (houterTests : ∀ (e : Eq) (ω : Local),
      (R.localTests e ω).length ≤ outerTestCountBound)
    (e : Eq) (ω : Local) (η : SubSpThree F d (t - 1)) :
    ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests e (ω, η)).length ≤
      1 + outerTestCountBound := by
  rw [composeActiveSubSpSharedFamily_localTests ht hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η)]
  exact composeActiveSubSpShared_localTests_length_le ht hsr (R.toData e)
    (xsInner e) (outerAct e) (readIndex e) (hreadAct e) (hreadPoint e)
    (houterTests e) ω η

/-- Local-test support bound for the shared-family SubSp §4.5 composition. -/
theorem composeActiveSubSpSharedFamily_localTest_support_card_le_concrete
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerTestBound : ℕ}
    (houterTest : ∀ (e : Eq) (ω : Local)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerTestBound)
    {e : Eq} {ω : Local} {η : SubSpThree F d (t - 1)}
    {L : LinearForm F
      (LinearActiveReadVar (Local × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests e (ω, η)) :
    L.support.card ≤ max 2 outerTestBound := by
  rw [composeActiveSubSpSharedFamily_localTests ht hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η)] at hL
  exact composeActiveSubSpShared_localTest_support_card_le_concrete ht hsr
    (R.toData e) (xsInner e) (outerAct e) (readIndex e) (hreadAct e)
    (hreadPoint e) (houterTest e) hL

/-- Evaluator support bound for the shared-family SubSp §4.5 composition. -/
theorem composeActiveSubSpSharedFamily_evaluator_support_card_le_concrete
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerEvalBound : ℕ}
    (houterEval : ∀ (e : Eq) (ω : Local) (i : Fin k),
      (R.evaluators e ω i).support.card ≤ outerEvalBound)
    (e : Eq) (ω : Local) (η : SubSpThree F d (t - 1)) (i : Fin k) :
    ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators e (ω, η) i).support.card ≤ outerEvalBound := by
  rw [composeActiveSubSpSharedFamily_evaluator ht hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η) i]
  exact composeActiveSubSpShared_evaluator_support_card_le_concrete ht hsr
    (R.toData e) (xsInner e) (outerAct e) (readIndex e) (hreadAct e)
    (hreadPoint e) (houterEval e) ω η i

/-! ### Shared-family §4.5 SP composition -/

/-- **DFKRS §4.5 shared-family SP composition syntax.**  This is the
equation-indexed version of `composeActiveSPShared` used by the CR constructor:
each equation fiber composes its current restricted reader with the canonical
SP reader on the old active variables touched by that local test.

The new active-domain names carry the equation index.  This is the paper's
shared-reader convention: the read syntax is common across the family, while
the sampled active domain for equation `e` is interpreted as
`(e, outer local sample, inner SP chart)`. -/
noncomputable def composeActiveSPSharedFamily
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read) :
    SharedActiveReadTupleFamily D (spDomain F (t + 2) s r hsr) Eq
      (Local × CanonicalFixedTupleSPRand F d) k
      (Eq × Local × SPRand F d t)
      (Local × SPRandActiveRead F d t)
      (AuxOut ⊕ (ActOut × (Fin d → F))) where
  xs := R.xs
  readAct := fun e q => (e, q.1, q.2.1)
  readPoint := fun _ q => q.2.2
  readPoint_mem := by
    intro _ q
    rw [spDomain_param]
    exact Finset.mem_univ q.2.2
  domainVarAux := fun x => Sum.inl (R.domainVarAux x)
  localTests := fun e ωη =>
    ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner e ωη.1)).localTests ωη.2).map
        (fun L => L.subst
          (sharedOldDomainInnerSubst (AuxOut := AuxOut) (outerAct e) ωη.1)) ++
      ((R.toData e).localTests ωη.1).map
        (fun L => L.subst
          (composeActiveSPSharedSubst hsr (R.toData e) (xsInner e)
            (outerAct e) (readIndex e) ωη.1 ωη.2))
  evaluators := fun e ωη i =>
    ((R.toData e).evaluators ωη.1 i).subst
      (composeActiveSPSharedSubst hsr (R.toData e) (xsInner e)
        (outerAct e) (readIndex e) ωη.1 ωη.2)
  activeEncoding := fun f q =>
    spRandRestrictLDF q.2.2 (R.activeEncoding f (outerAct q.1 q.2.1))
  auxEncoding := fun f v =>
    match v with
    | Sum.inl u => R.auxEncoding f u
    | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f e ωη L hL
    let C :=
      composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)
    let Ashared :
        LinearActiveReadVar (Local × SPRandActiveRead F d t)
          (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
      activeReadEncoding (ADom := spDomain F (t + 2) s r hsr)
        (fun q : Local × SPRandActiveRead F d t => (e, q.1, q.2.1))
        (fun q : Local × SPRandActiveRead F d t => q.2.2)
        (fun q : Eq × Local × SPRand F d t =>
          spRandRestrictLDF q.2.2 (R.activeEncoding f (outerAct q.1 q.2.1)))
        (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
          match v with
          | Sum.inl u => R.auxEncoding f u
          | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)
    have hassign :
        Ashared =
          activeReadEncoding (ADom := spDomain F (t + 2) s r hsr)
            C.readAct C.readPoint (C.activeEncoding f) (C.auxEncoding f) := by
      funext v
      cases v with
      | inl q =>
          simp [Ashared, C, composeActiveSPShared,
            SharedActiveReadTupleFamily.toData, activeReadEncoding]
      | inr val =>
          cases val <;>
            simp [Ashared, C, composeActiveSPShared,
              SharedActiveReadTupleFamily.toData, activeReadEncoding]
    change L.eval Ashared = 0
    rw [hassign]
    exact C.encoding_accepts f ωη L hL
  encoding_evaluator := by
    intro f e ωη i
    let C :=
      composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)
    let Ashared :
        LinearActiveReadVar (Local × SPRandActiveRead F d t)
          (AuxOut ⊕ (ActOut × (Fin d → F))) → F :=
      activeReadEncoding (ADom := spDomain F (t + 2) s r hsr)
        (fun q : Local × SPRandActiveRead F d t => (e, q.1, q.2.1))
        (fun q : Local × SPRandActiveRead F d t => q.2.2)
        (fun q : Eq × Local × SPRand F d t =>
          spRandRestrictLDF q.2.2 (R.activeEncoding f (outerAct q.1 q.2.1)))
        (fun v : AuxOut ⊕ (ActOut × (Fin d → F)) =>
          match v with
          | Sum.inl u => R.auxEncoding f u
          | Sum.inr gx => (R.activeEncoding f gx.1).eval gx.2)
    have hassign :
        Ashared =
          activeReadEncoding (ADom := spDomain F (t + 2) s r hsr)
            C.readAct C.readPoint (C.activeEncoding f) (C.auxEncoding f) := by
      funext v
      cases v with
      | inl q =>
          simp [Ashared, C, composeActiveSPShared,
            SharedActiveReadTupleFamily.toData, activeReadEncoding]
      | inr val =>
          cases val <;>
            simp [Ashared, C, composeActiveSPShared,
              SharedActiveReadTupleFamily.toData, activeReadEncoding]
    change (((R.toData e).evaluators ωη.1 i).subst
        (composeActiveSPSharedSubst hsr (R.toData e) (xsInner e)
          (outerAct e) (readIndex e) ωη.1 ωη.2)).eval Ashared =
      f.eval (R.xs e i)
    rw [hassign]
    exact C.encoding_evaluator f ωη i

/-- The local-test list of the shared-family composition is exactly the
one-equation §4.5 composed local-test list in each equation fiber. -/
theorem composeActiveSPSharedFamily_localTests
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × CanonicalFixedTupleSPRand F d) :
    (composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).localTests e ωη =
      (composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)).localTests ωη := by
  rfl

/-- The evaluator forms of the shared-family composition are exactly the
one-equation §4.5 composed evaluator forms in each equation fiber. -/
theorem composeActiveSPSharedFamily_evaluator
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × CanonicalFixedTupleSPRand F d) (i : Fin k) :
    (composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).evaluators e ωη i =
      (composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
        (readIndex e) (hreadAct e) (hreadPoint e)).evaluators ωη i := by
  rfl

/-- Active-feasible assignments for an equation fiber of the shared-family
composition restrict to active-feasible assignments for the corresponding
one-equation §4.5 composed reader by fixing the equation tag in active-domain
names. -/
theorem composeActiveSPSharedFamily_activeAssignment_to_composed
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq)
    {A : LinearActiveReadVar (Local × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      ((composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).toData e).ActiveAssignment A) :
    (composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
      (readIndex e) (hreadAct e) (hreadPoint e)).ActiveAssignment A := by
  rcases hA with ⟨active, aux, hA⟩
  refine ⟨fun q : Local × SPRand F d t => active (e, q.1, q.2), aux, ?_⟩
  intro v
  have hv := hA v
  cases v with
  | inl q =>
      exact hv
  | inr u =>
      exact hv

/-- Local-test count for the shared-family §4.5 composition: one canonical SP
test plus the outer reader's tests in each equation fiber. -/
theorem composeActiveSPSharedFamily_localTests_length_le
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerTestCountBound : ℕ}
    (houterTests : ∀ (e : Eq) (ω : Local),
      (R.localTests e ω).length ≤ outerTestCountBound)
    (e : Eq) (ω : Local) (η : CanonicalFixedTupleSPRand F d) :
    ((composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).localTests e (ω, η)).length ≤
      1 + outerTestCountBound := by
  rw [composeActiveSPSharedFamily_localTests hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η)]
  exact composeActiveSPShared_localTests_length_le hsr (R.toData e)
    (xsInner e) (outerAct e) (readIndex e) (hreadAct e) (hreadPoint e)
    (houterTests e) ω η

/-- Local-test support bound for the shared-family §4.5 composition. -/
theorem composeActiveSPSharedFamily_localTest_support_card_le_canonical
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerTestBound : ℕ}
    (houterTest : ∀ (e : Eq) (ω : Local)
      (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerTestBound)
    {e : Eq} {ω : Local} {η : CanonicalFixedTupleSPRand F d}
    {L : LinearForm F
      (LinearActiveReadVar (Local × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))))}
    (hL : L ∈ (composeActiveSPSharedFamily hsr R xsInner outerAct readIndex
      hreadAct hreadPoint).localTests e (ω, η)) :
    L.support.card ≤ max 2 outerTestBound := by
  rw [composeActiveSPSharedFamily_localTests hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η)] at hL
  exact composeActiveSPShared_localTest_support_card_le_canonical hsr
    (R.toData e) (xsInner e) (outerAct e) (readIndex e) (hreadAct e)
    (hreadPoint e) (houterTest e) hL

/-- Evaluator support bound for the shared-family §4.5 composition. -/
theorem composeActiveSPSharedFamily_evaluator_support_card_le_canonical
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {outerEvalBound : ℕ}
    (houterEval : ∀ (e : Eq) (ω : Local) (i : Fin k),
      (R.evaluators e ω i).support.card ≤ outerEvalBound)
    (e : Eq) (ω : Local) (η : CanonicalFixedTupleSPRand F d) (i : Fin k) :
    ((composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).evaluators e (ω, η) i).support.card ≤ outerEvalBound := by
  rw [composeActiveSPSharedFamily_evaluator hsr R xsInner outerAct
    readIndex hreadAct hreadPoint e (ω, η) i]
  exact composeActiveSPShared_evaluator_support_card_le_canonical hsr
    (R.toData e) (xsInner e) (outerAct e) (readIndex e) (hreadAct e)
    (hreadPoint e) (houterEval e) ω η i

/-- The assignment on outer representation variables induced by one concrete
shared-old-domain SP composed local reader. Outer active reads are interpreted
by the sampled inner SP evaluator; old outer auxiliaries are read directly. -/
def composeActiveSPSharedOuterAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  fun v => (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
    ω η v).eval A

/-- If the concrete shared SP composed local reader accepts, then the sampled
inner canonical SP reader accepts under the shared-old-domain induced
assignment. This is the peripheral projection for the shared-old-domain syntax. -/
theorem composeActiveSPShared_inner_accepts_of_accepts
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A) :
    ((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).toActiveReader).accepts
      η (sharedOldDomainInnerAssignment outerAct ω A) := by
  intro L hL
  have hL' :
      L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) ∈
        (composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).localTests (ω, η) := by
    change L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) ∈
      (((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).localTests
          η).map
          (fun L => L.subst
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
        (R.localTests ω).map
          (fun L => L.subst
            (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η)))
    rw [List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc
    (L.subst (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) hL'
  replace hzero :=
    (LinearForm.subst_eval L
      (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω) A).symm.trans hzero
  have hcongr :
      L.eval
          (fun v =>
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω v).eval A) =
        L.eval (sharedOldDomainInnerAssignment outerAct ω A) := by
    apply LinearForm.eval_congr_on_support
    intro v hv
    exact sharedOldDomainInnerSubst_eval (AuxOut := AuxOut) outerAct ω A v
  exact hcongr.symm.trans hzero

/-- If the concrete shared SP composed local reader accepts, then the outer
reader accepts under the assignment obtained by substituting touched active
reads with inner SP evaluator values. -/
theorem composeActiveSPShared_outer_accepts_of_accepts
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A) :
    R.toActiveReader.accepts ω
      (composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
        ω η A) := by
  intro L hL
  have hL' :
      L.subst (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η) ∈
        (composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).localTests (ω, η) := by
    change L.subst (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
        ω η) ∈
      (((concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).localTests
          η).map
          (fun L => L.subst
            (sharedOldDomainInnerSubst (AuxOut := AuxOut) outerAct ω)) ++
        (R.localTests ω).map
          (fun L => L.subst
            (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η)))
    rw [List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨L, hL, rfl⟩)
  have hzero := hacc
    (L.subst (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η)) hL'
  replace hzero :=
    (LinearForm.subst_eval L
      (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex ω η) A).symm.trans hzero
  exact hzero

/-- The concrete shared SP composed evaluator is the outer evaluator evaluated
under the induced outer assignment. -/
theorem composeActiveSPShared_evaluator_eq_outer
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (i : Fin k) :
    ((composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).evaluator (ω, η) A i =
      R.toActiveReader.evaluator ω
        (composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
          ω η A) i := by
  simp [ConcreteTupleReader.evaluator, ActiveReadTupleData.toActiveReader,
    composeActiveSPShared, LinearForm.subst_eval]
  change (R.evaluators ω i).eval
      (fun v => (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
        ω η v).eval A) =
    (R.evaluators ω i).eval
      (fun v => (composeActiveSPSharedSubst hsr R xsInner outerAct readIndex
        ω η v).eval A)
  rfl

/-- The concrete shared SP composed domain assignment agrees with the outer
domain assignment under the induced outer assignment. -/
theorem composeActiveSPShared_domainAssignment_eq_outer
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
      ConcreteTupleReader.domainAssignment R.toActiveReader
        (composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
          ω η A) =
      ConcreteTupleReader.domainAssignment
        ((composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader) A := by
  funext x
  simp [ConcreteTupleReader.domainAssignment, ActiveReadTupleData.toActiveReader,
    composeActiveSPSharedOuterAssignment, composeActiveSPSharedSubst,
    LinearActiveReadVar.aux, composeActiveSPShared]

/-- Core semantic projection for the concrete shared-old-domain SP
composition: if the composed local reader is erroneous, then the outer local
reader is erroneous under the assignment obtained by substituting active reads
with the sampled inner SP evaluator values. -/
theorem composeActiveSPShared_outer_isErroneous_of_composed_isErroneous
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d} {ρ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
        ω η A) := by
  rcases herr with ⟨hacc, hbad⟩
  refine ⟨composeActiveSPShared_outer_accepts_of_accepts hsr R xsInner
    outerAct readIndex hreadAct hreadPoint hacc, ?_⟩
  intro f hf
  have hf_composed :
      D.IsPermissible ρ
        (ConcreteTupleReader.domainAssignment
          ((composeActiveSPShared hsr R xsInner outerAct readIndex
            hreadAct hreadPoint).toActiveReader) A) f := by
    rw [← composeActiveSPShared_domainAssignment_eq_outer hsr R xsInner
      outerAct readIndex hreadAct hreadPoint ω η A]
    exact hf
  rcases hbad f hf_composed with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  intro houter
  apply hi
  rw [composeActiveSPShared_evaluator_eq_outer hsr R xsInner outerAct
    readIndex hreadAct hreadPoint]
  exact houter

/-- Non-peripheral witness extraction for the concrete shared-old-domain SP
composition. If the composed reader accepts and the sampled inner SP reader is
not erroneous, then some permissible LDF on the sampled SP active domain
matches all inner evaluator outputs. -/
theorem composeActiveSPShared_exists_inner_permissible_matching_of_not_isErroneous
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d} {ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hacc :
      ((composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toActiveReader).accepts (ω, η) A)
    (hnot :
      ¬ ConcreteTupleReader.isErroneous
          ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).toActiveReader)
          η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)) :
    ∃ g : LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      (spDomain F d s r hsr).IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
        ∀ i : Fin t,
          ConcreteTupleReader.evaluator
              ((concreteCanonicalFixedTupleSPActiveReadData hsr
                (xsInner ω)).toActiveReader)
              η (sharedOldDomainInnerAssignment outerAct ω A) i =
            g.eval ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).xs i) := by
  have hinnerAcc :
      ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner ω)).toActiveReader).accepts η
          (sharedOldDomainInnerAssignment outerAct ω A) :=
    composeActiveSPShared_inner_accepts_of_accepts hsr R xsInner outerAct
      readIndex hreadAct hreadPoint hacc
  by_contra hnone
  apply hnot
  refine ⟨hinnerAcc, ?_⟩
  intro g hg
  by_contra hnomismatch
  apply hnone
  refine ⟨g, hg, ?_⟩
  intro i
  by_contra hne
  exact hnomismatch ⟨i, hne⟩

/-- Active-feasible assignments to the concrete shared-old-domain SP composed
reader restrict to active-feasible assignments for the sampled canonical SP
inner reader. This is the construction-side peripheral invariant for the
shared-domain syntax. -/
theorem composeActiveSPSharedInnerAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).ActiveAssignment
      (sharedOldDomainInnerAssignment outerAct ω A) := by
  rcases hA with ⟨active, aux, hval⟩
  refine ⟨fun S => active (ω, S), fun x => aux (Sum.inr (outerAct ω, x)), ?_⟩
  intro v
  cases v with
  | inl q =>
      simpa [sharedOldDomainInnerAssignment, activeReadEncoding,
        composeActiveSPShared, concreteCanonicalFixedTupleSPActiveReadData]
        using hval (Sum.inl (ω, q))
  | inr x =>
      simpa [sharedOldDomainInnerAssignment, activeReadEncoding,
        composeActiveSPShared, concreteCanonicalFixedTupleSPActiveReadData]
        using hval (Sum.inr (Sum.inr (outerAct ω, x)))

/-- Inner active soundness bounds the peripheral-error fiber for the concrete
shared-old-domain SP composition.  This is the peripheral side of Lemma 4.21
for the syntax where old-domain variables are shared by the
outer active domain. -/
theorem composeActiveSPShared_peripheral_fiber_eventProb_le_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut,
      (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).ActiveSound
        ρ₀ εp)
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A)
    (ω : RandOut) :
    Probability.eventProb
        (fun η : CanonicalFixedTupleSPRand F d =>
          ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).toActiveReader).isErroneous η ρ₀
              (sharedOldDomainInnerAssignment outerAct ω A)) ≤
      εp := by
  exact hinnerSound ω
    (sharedOldDomainInnerAssignment outerAct ω A)
    (composeActiveSPSharedInnerAssignment_activeAssignment hsr R xsInner
      outerAct readIndex hreadAct hreadPoint hA ω)

/-- Product-form peripheral bound for the concrete shared-old-domain SP
composition. If every sampled canonical SP inner reader has restricted
soundness at `(ρ₀, εp)`, then the total peripheral mass in the composed
product sampler is at most `εp`. -/
theorem composeActiveSPShared_peripheral_eventProb_le_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Nonempty RandOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ₀ εp : ℝ}
    (hinnerSound : ∀ ω : RandOut,
      (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).ActiveSound
        ρ₀ εp)
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (hA :
      (composeActiveSPShared hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).ActiveAssignment A) :
    Probability.eventProb
        (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
          ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
              (sharedOldDomainInnerAssignment outerAct sample.1 A)) ≤
      εp := by
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
      ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
          (sharedOldDomainInnerAssignment outerAct sample.1 A))
    (fun ω =>
      composeActiveSPShared_peripheral_fiber_eventProb_le_of_innerActiveSound
        hsr R xsInner outerAct readIndex hreadAct hreadPoint hinnerSound hA ω)

/-- The paper's §4.5 reassignment `A(G,g)` for the concrete shared-old-domain
SP composition. Active reads from the old active domain `G` are interpreted by
`g`; old outer auxiliary variables keep their composed assignment values; other
active domains are filled with zero. -/
noncomputable def composeActiveSPSharedOuterTargetAssignmentForAct
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F := by
  classical
  exact fun
    | Sum.inl read => if R.readAct read = G then g.eval (R.readPoint read) else 0
    | Sum.inr aux => A (Sum.inr (Sum.inl aux))

/-- The sampled-local-reader specialization of the shared SP reassignment
`A(G,g)`, with `G = outerAct ω`. -/
noncomputable def composeActiveSPSharedOuterTargetAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F :=
  composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A g

@[simp]
theorem composeActiveSPSharedOuterTargetAssignmentForAct_apply_inl
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (read : ReadOut) :
    composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g (Sum.inl read) =
      if R.readAct read = G then g.eval (R.readPoint read) else 0 := by
  classical
  simp [composeActiveSPSharedOuterTargetAssignmentForAct]

@[simp]
theorem composeActiveSPSharedOuterTargetAssignmentForAct_apply_inr
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g (Sum.inr aux) =
      A (Sum.inr (Sum.inl aux)) := by
  rfl

/-- The fixed-domain shared SP reassignment `A(G,g)` is active-feasible for
the outer restricted reader. -/
theorem composeActiveSPSharedOuterTargetAssignmentForAct_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g) := by
  classical
  refine ⟨fun G' => if G' = G then g else LDF.zero _ _, fun aux =>
    A (Sum.inr (Sum.inl aux)), ?_⟩
  intro v
  cases v with
  | inl read =>
      by_cases h : R.readAct read = G
      · simp [composeActiveSPSharedOuterTargetAssignmentForAct, activeReadEncoding, h]
      · simp [composeActiveSPSharedOuterTargetAssignmentForAct, activeReadEncoding, h]
        symm
        exact LDF.zero_eval d r _
  | inr aux =>
      simp [composeActiveSPSharedOuterTargetAssignmentForAct, activeReadEncoding]

/-- The sampled shared SP reassignment `A(outerAct ω,g)` is active-feasible for
the outer restricted reader. -/
theorem composeActiveSPSharedOuterTargetAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  exact composeActiveSPSharedOuterTargetAssignmentForAct_activeAssignment
    hsr R (outerAct ω) A g

/-- On an active read touched by the sampled outer local reader, the raw
substituted assignment and the shared SP target reassignment agree whenever the
inner evaluator tuple is represented by `g`. -/
theorem composeActiveSPSharedOuterAssignment_eq_target_of_outerReadUsed
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).toActiveReader)
            η (sharedOldDomainInnerAssignment outerAct ω A) i =
          g.eval ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).xs i))
    (read : ReadOut) (hused : R.outerReadUsed ω read) :
    composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
        ω η A (Sum.inl read) =
      composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g
        (Sum.inl read) := by
  classical
  have hidx := hmatch (readIndex ω ⟨read, hused⟩)
  simp [composeActiveSPSharedOuterAssignment, composeActiveSPSharedSubst, hused,
    LinearForm.subst_eval, sharedOldDomainInnerSubst,
    sharedOldDomainInnerAssignment, composeActiveSPSharedOuterTargetAssignment,
    composeActiveSPSharedOuterTargetAssignmentForAct, hreadAct ω read hused,
    hreadPoint ω read hused, ConcreteTupleReader.evaluator,
    ActiveReadTupleData.toActiveReader, concreteCanonicalFixedTupleSPActiveReadData] at hidx ⊢
  exact hidx

/-- The raw substituted assignment and the shared SP target reassignment agree
on old outer auxiliary variables. -/
theorem composeActiveSPSharedOuterAssignment_eq_target_aux
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (ω : RandOut) (η : CanonicalFixedTupleSPRand F d)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
        ω η A (Sum.inr aux) =
      composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g
        (Sum.inr aux) := by
  simp [composeActiveSPSharedOuterAssignment, composeActiveSPSharedSubst,
    composeActiveSPSharedOuterTargetAssignment,
    composeActiveSPSharedOuterTargetAssignmentForAct]

/-- Core-error transport for the concrete shared-old-domain SP composition.
If the composed local reader is `ρ`-erroneous and the inner evaluator tuple is
represented by `g`, then the outer local reader is `ρ`-erroneous under the
paper reassignment `A(G,g)`. -/
theorem composeActiveSPShared_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d} {ρ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (g : LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hmatch :
      ∀ i : Fin t,
        ConcreteTupleReader.evaluator
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).toActiveReader)
            η (sharedOldDomainInnerAssignment outerAct ω A) i =
          g.eval ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).xs i)) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  let raw := composeActiveSPSharedOuterAssignment hsr R xsInner outerAct readIndex
    ω η A
  let target := composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g
  have hrawErr :
      R.toActiveReader.isErroneous ω ρ raw :=
    composeActiveSPShared_outer_isErroneous_of_composed_isErroneous hsr R
      xsInner outerAct readIndex hreadAct hreadPoint herr
  rcases hrawErr with ⟨hrawAcc, hrawBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval target = L.eval raw := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact (composeActiveSPSharedOuterAssignment_eq_target_of_outerReadUsed
          hsr R xsInner outerAct readIndex hreadAct hreadPoint g hmatch read
          (Or.inl ⟨L, hL, hv⟩)).symm
    | inr aux =>
        exact (composeActiveSPSharedOuterAssignment_eq_target_aux hsr R xsInner
          outerAct readIndex ω η A g aux).symm
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω target i =
          R.toActiveReader.evaluator ω raw i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact (composeActiveSPSharedOuterAssignment_eq_target_of_outerReadUsed
          hsr R xsInner outerAct readIndex hreadAct hreadPoint g hmatch read
          (Or.inr ⟨i, hv⟩)).symm
    | inr aux =>
        exact (composeActiveSPSharedOuterAssignment_eq_target_aux hsr R xsInner
          outerAct readIndex ω η A g aux).symm
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader raw =
        ConcreteTupleReader.domainAssignment R.toActiveReader target := by
    funext x
    simp [raw, target, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, composeActiveSPSharedOuterAssignment,
      composeActiveSPSharedSubst, composeActiveSPSharedOuterTargetAssignment,
      LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval target = 0
    exact (htest_eval L hL).trans (hrawAcc L hL)
  · intro f hf
    have hf_raw :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader raw) f := by
      rwa [hdomain]
    rcases hrawBad f hf_raw with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro htarget
    apply hi
    rw [← heval_eval i]
    exact htarget

/-- Local core package for the concrete shared-old-domain SP composition. A
composed erroneous local reader whose inner component is not peripheral
supplies a permissible target `g` for the old active domain such that the
paper reassignment `A(G,g)` is active-feasible and makes the outer
local reader erroneous. -/
theorem composeActiveSPShared_exists_outer_target_isErroneous_of_core_composed_isErroneous
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d} {ρ ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A)
    (hnotInner :
      ¬ ConcreteTupleReader.isErroneous
          ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).toActiveReader)
          η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)) :
    ∃ g : LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      (spDomain F d s r hsr).IsPermissible ρ₀
          (ConcreteTupleReader.domainAssignment
            ((concreteCanonicalFixedTupleSPActiveReadData hsr
              (xsInner ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
        R.ActiveAssignment
          (composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  rcases herr with ⟨hacc, hbad⟩
  rcases composeActiveSPShared_exists_inner_permissible_matching_of_not_isErroneous
      hsr R xsInner outerAct readIndex hreadAct hreadPoint hacc hnotInner with
    ⟨g, hg_perm, hg_match⟩
  refine ⟨g, hg_perm,
    composeActiveSPSharedOuterTargetAssignment_activeAssignment hsr R outerAct
      ω A g, ?_⟩
  exact
    composeActiveSPShared_outer_target_isErroneous_of_composed_isErroneous_of_inner_matching
      hsr R xsInner outerAct readIndex hreadAct hreadPoint ⟨hacc, hbad⟩
      g hg_match

/-- Event-level peripheral/core split for the concrete shared-old-domain SP
composition. Every erroneous composed sample is either peripheral, meaning the
sampled inner reader is already `ρ₀`-erroneous, or core, meaning it supplies a
`ρ₀`-permissible LDF `g` that makes the outer sampled reader erroneous under
the paper reassignment `A(G,g)`. -/
theorem composeActiveSPShared_isErroneous_imp_peripheral_or_outer_target
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex :
      ∀ ω : RandOut, {rr : ReadOut // R.outerReadUsed ω rr} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ω : RandOut} {η : CanonicalFixedTupleSPRand F d} {ρ ρ₀ : ℝ}
    {A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F}
    (herr :
      ConcreteTupleReader.isErroneous
        ((composeActiveSPShared hsr R xsInner outerAct readIndex
          hreadAct hreadPoint).toActiveReader)
        (ω, η) ρ A) :
    ConcreteTupleReader.isErroneous
        ((concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).toActiveReader)
        η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A) ∨
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀
            (ConcreteTupleReader.domainAssignment
              ((concreteCanonicalFixedTupleSPActiveReadData hsr
                (xsInner ω)).toActiveReader)
              (sharedOldDomainInnerAssignment outerAct ω A)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignment hsr R outerAct ω A g) := by
  by_cases hinner :
      ConcreteTupleReader.isErroneous
        ((concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).toActiveReader)
        η ρ₀ (sharedOldDomainInnerAssignment outerAct ω A)
  · exact Or.inl hinner
  · right
    rcases composeActiveSPShared_exists_outer_target_isErroneous_of_core_composed_isErroneous
        hsr R xsInner outerAct readIndex hreadAct hreadPoint herr hinner with
      ⟨g, hgperm, _hactive, herrOuter⟩
    exact ⟨g, hgperm, herrOuter⟩

/-- Fixed-active-domain core union bound for the concrete shared-old-domain SP
composition. For a fixed old active domain `G`, if each sample in `Core` is
erroneous under one of the paper assignments `A(G,g)` from a finite target
list, then restricted soundness of the original reader bounds the mass of
`Core` by `#targets * ε`. -/
theorem composeActiveSPSharedOuterTargetForAct_eventProb_core_le_card_mul
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g)) :
    Probability.eventProb Core ≤ (targets.card : ℝ) * ε := by
  exact PCP.DFKRS.ActiveReadTupleData.activeSound_eventProb_core_le_card_mul
    R hsound targets
    (fun g => composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g)
    (fun g _hg =>
      composeActiveSPSharedOuterTargetAssignmentForAct_activeAssignment
        hsr R G A g)
    Core hCore

/-- Fixed-active-domain core bound for the concrete shared-old-domain SP
composition after applying the paper's Claim 4.14 square-gap
permissible-list estimate.  This is the shared-syntax
`γ(G) ≤ (2/ρ')·ε` step of Lemma 4.21 for one active domain `G`. -/
theorem composeActiveSPSharedOuterTargetForAct_eventProb_core_le_two_div_mul
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε) (hε_nonneg : 0 ≤ ε)
    (G : ActOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (a : (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ a g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  let targets := domainPermissibleLDFs (spDomain F d s r hsr) a ρ₀
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g,
      (mem_domainPermissibleLDFs_iff (spDomain F d s r hsr) a ρ₀ g).mpr
        hgperm,
      herr⟩
  have hcore :
      Probability.eventProb Core ≤ (targets.card : ℝ) * ε :=
    composeActiveSPSharedOuterTargetForAct_eventProb_core_le_card_mul hsr R
      hsound G A targets Core hCore_targets
  have hcard : (targets.card : ℝ) ≤ 2 / ρ₀ := by
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      (spDomain F d s r hsr) (by rw [spDomain_param]) a hρ₀_pos hsquare
  exact hcore.trans (mul_le_mul_of_nonneg_right hcard hε_nonneg)

/-- The paper's global §4.5 maximizer assignment for the concrete
shared-old-domain SP composition. After choosing one LDF for each old active
domain `G`, this assignment installs `chosen G` on that active domain and keeps
the old outer auxiliary values from the composed assignment `A`. -/
noncomputable def composeActiveSPSharedOuterChosenAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    LinearActiveReadVar ReadOut AuxOut → F
  | Sum.inl read => (chosen (R.readAct read)).eval (R.readPoint read)
  | Sum.inr aux => A (Sum.inr (Sum.inl aux))

@[simp]
theorem composeActiveSPSharedOuterChosenAssignment_apply_inl
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (read : ReadOut) :
    composeActiveSPSharedOuterChosenAssignment hsr R A chosen (Sum.inl read) =
      (chosen (R.readAct read)).eval (R.readPoint read) := by
  rfl

@[simp]
theorem composeActiveSPSharedOuterChosenAssignment_apply_inr
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSPSharedOuterChosenAssignment hsr R A chosen (Sum.inr aux) =
      A (Sum.inr (Sum.inl aux)) := by
  rfl

/-- The global chosen assignment is active-feasible for the outer restricted
reader. -/
theorem composeActiveSPSharedOuterChosenAssignment_activeAssignment
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    R.ActiveAssignment
      (composeActiveSPSharedOuterChosenAssignment hsr R A chosen) := by
  refine ⟨chosen, fun aux => A (Sum.inr (Sum.inl aux)), ?_⟩
  intro v
  cases v with
  | inl read =>
      simp [composeActiveSPSharedOuterChosenAssignment, activeReadEncoding]
  | inr aux =>
      simp [composeActiveSPSharedOuterChosenAssignment, activeReadEncoding]

/-- On active reads touched by the sampled outer local reader, the global
chosen assignment agrees with the fiberwise reassignment for
`G = outerAct ω`. -/
theorem composeActiveSPSharedOuterChosenAssignment_eq_target_of_outerReadUsed
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ω : RandOut}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (read : ReadOut) (hused : R.outerReadUsed ω read) :
    composeActiveSPSharedOuterChosenAssignment hsr R A chosen (Sum.inl read) =
      composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inl read) := by
  classical
  simp [composeActiveSPSharedOuterChosenAssignment,
    composeActiveSPSharedOuterTargetAssignmentForAct, hreadAct ω read hused]

/-- The global chosen assignment and the fiberwise reassignment agree on old
outer auxiliary variables. -/
theorem composeActiveSPSharedOuterChosenAssignment_eq_target_aux
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut) (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) (aux : AuxOut) :
    composeActiveSPSharedOuterChosenAssignment hsr R A chosen (Sum.inr aux) =
      composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
        (chosen (outerAct ω)) (Sum.inr aux) := by
  simp [composeActiveSPSharedOuterChosenAssignment,
    composeActiveSPSharedOuterTargetAssignmentForAct]

/-- The chosen α(G) fiber event is a subevent of the erroneous event under the
single global maximizer assignment. -/
theorem composeActiveSPShared_outer_chosen_isErroneous_of_target_isErroneous
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ω : RandOut} {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (herr :
      R.toActiveReader.isErroneous ω ρ
        (composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
          (chosen (outerAct ω)))) :
    R.toActiveReader.isErroneous ω ρ
      (composeActiveSPSharedOuterChosenAssignment hsr R A chosen) := by
  let target :=
    composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω) A
      (chosen (outerAct ω))
  let global := composeActiveSPSharedOuterChosenAssignment hsr R A chosen
  rcases herr with ⟨htargetAcc, htargetBad⟩
  have htest_eval :
      ∀ L ∈ R.localTests ω, L.eval global = L.eval target := by
    intro L hL
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact composeActiveSPSharedOuterChosenAssignment_eq_target_of_outerReadUsed
          hsr R outerAct hreadAct A chosen read (Or.inl ⟨L, hL, hv⟩)
    | inr aux =>
        exact composeActiveSPSharedOuterChosenAssignment_eq_target_aux
          hsr R outerAct ω A chosen aux
  have heval_eval :
      ∀ i : Fin k,
        R.toActiveReader.evaluator ω global i =
          R.toActiveReader.evaluator ω target i := by
    intro i
    apply LinearForm.eval_congr_on_support
    intro v hv
    cases v with
    | inl read =>
        exact composeActiveSPSharedOuterChosenAssignment_eq_target_of_outerReadUsed
          hsr R outerAct hreadAct A chosen read (Or.inr ⟨i, hv⟩)
    | inr aux =>
        exact composeActiveSPSharedOuterChosenAssignment_eq_target_aux
          hsr R outerAct ω A chosen aux
  have hdomain :
      ConcreteTupleReader.domainAssignment R.toActiveReader target =
        ConcreteTupleReader.domainAssignment R.toActiveReader global := by
    funext x
    simp [target, global, ConcreteTupleReader.domainAssignment,
      ActiveReadTupleData.toActiveReader, LinearActiveReadVar.aux]
  refine ⟨?_, ?_⟩
  · intro L hL
    change L.eval global = 0
    exact (htest_eval L hL).trans (htargetAcc L hL)
  · intro f hf
    have hf_target :
        D.IsPermissible ρ
          (ConcreteTupleReader.domainAssignment R.toActiveReader target) f := by
      rwa [hdomain]
    rcases htargetBad f hf_target with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro hglobal
    apply hi
    rw [← heval_eval i]
    exact hglobal

/-- Core-event decomposition over old active domains and permissible targets
for the concrete shared-old-domain SP syntax.  A core sample with active
domain `outerAct ω` is covered by the unique old active domain and one
permissible target LDF. -/
theorem composeActiveSPShared_core_eventProb_le_sigma_target_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω)
            A g)) :
    Probability.eventProb Core ≤
      ∑ item :
        Σ G : ActOut,
          {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R item.1
                  A item.2.1)) := by
  classical
  let E :
      (Σ G : ActOut,
        {g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg // g ∈ targets G}) →
        RandOut → Prop :=
    fun item ω =>
      outerAct ω = item.1 ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignmentForAct hsr R item.1
            A item.2.1)
  have hmono :
      ∀ ω, Core ω → ∃ item, E item ω := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgmem, herr⟩
    exact ⟨⟨outerAct ω, ⟨g, hgmem⟩⟩, rfl, herr⟩
  calc
    Probability.eventProb Core
        ≤ Probability.eventProb (fun ω => ∃ item, E item ω) :=
          Probability.eventProb_mono hmono
    _ ≤ ∑ item, Probability.eventProb (E item) :=
          Probability.eventProb_exists_le_sum E

/-- Finite maximizers for the shared-syntax α(G,g) quantities. For each old
active domain `G`, choose a target whose erroneous mass is maximal among the
finite target list; if the list is empty, choose the zero LDF. -/
theorem exists_composeActiveSPShared_target_event_maximizers
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      ∀ (G : ActOut)
          (g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := by
  classical
  have hperG :
      ∀ G : ActOut,
        ∃ chosen : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg,
          ∀ g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg,
            g ∈ targets G →
              Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                          G A g)) ≤
                Probability.eventProb
                  (fun ω =>
                    outerAct ω = G ∧
                      R.toActiveReader.isErroneous ω ρ
                        (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                          G A chosen)) := by
    intro G
    by_cases hne : (targets G).Nonempty
    · rcases Finset.exists_max_image (targets G)
          (fun g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg =>
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A g))) hne with
        ⟨chosen, _hchosen_mem, hmax⟩
      exact ⟨chosen, fun g hg => hmax g hg⟩
    · exact ⟨LDF.zero (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        fun g hg => False.elim (hne ⟨g, hg⟩)⟩
  choose chosen hchosen using hperG
  exact ⟨chosen, hchosen⟩

/-- The finite α(G,g)-to-α(G) sum inequality for the concrete shared-old-domain
SP syntax. -/
theorem composeActiveSPShared_sigma_target_sum_le_chosen_card_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg)
    (hchosen :
      ∀ (G : ActOut)
          (g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg),
        g ∈ targets G →
          Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A g)) ≤
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G)))) :
    (∑ item :
        Σ G : ActOut,
          {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = item.1 ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R item.1
                  A item.2.1))) ≤
      ∑ G : ActOut,
        ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
                    (chosen G))) := by
  classical
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum ?_
  intro G _hG
  calc
    (∑ g : {g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg // g ∈ targets G},
        Probability.eventProb
          (fun ω =>
            outerAct ω = G ∧
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
                  g.1)))
        ≤ ∑ _g : {g : LDF F (spDomain F d s r hsr).dim
              (spDomain F d s r hsr).upperDeg // g ∈ targets G},
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
                      (chosen G))) := by
          exact Finset.sum_le_sum (fun g _hg => hchosen G g.1 g.2)
    _ = ((targets G).card : ℝ) *
          Probability.eventProb
            (fun ω =>
              outerAct ω = G ∧
                R.toActiveReader.isErroneous ω ρ
                  (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
                    (chosen G))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard :
              Fintype.card {g : LDF F (spDomain F d s r hsr).dim
                  (spDomain F d s r hsr).upperDeg // g ∈ targets G} =
                (targets G).card := by
            exact Fintype.card_coe (targets G)
          rw [hcard]

/-- Core bound after taking the paper's finite α(G) maximizers, in the shared
SP syntax. -/
theorem exists_composeActiveSPShared_core_eventProb_le_chosen_card_sum
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω)
            A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := by
  classical
  rcases exists_composeActiveSPShared_target_event_maximizers hsr R outerAct A
      targets with
    ⟨chosen, hchosen⟩
  refine ⟨chosen, ?_⟩
  exact
    (composeActiveSPShared_core_eventProb_le_sigma_target_sum hsr R outerAct A
      targets Core hCore).trans
      (composeActiveSPShared_sigma_target_sum_le_chosen_card_sum hsr R outerAct
        A targets chosen hchosen)

/-- The chosen α(G) fiber sum is a single event evaluated at the active domain
of the sampled outer local reader. -/
theorem composeActiveSPShared_chosen_fiber_eventProb_sum_eq
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    (∑ G : ActOut,
      Probability.eventProb
        (fun ω =>
          outerAct ω = G ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
                (chosen G)))) =
      Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A (chosen (outerAct ω)))) := by
  exact DHK.eventProb_fiber_sum_eq outerAct
    (fun G ω =>
      R.toActiveReader.isErroneous ω ρ
        (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G A
          (chosen G)))

/-- Core bound after the paper's α(G) maximizers and a uniform permissible-list
size estimate.  In the intended Lemma 4.21 use, `B = 2 / ρ'`. -/
theorem exists_composeActiveSPShared_core_eventProb_le_cardBound_mul_chosen_event
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg))
    (B : ℝ)
    (hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ B)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g, g ∈ targets (outerAct ω) ∧
        R.toActiveReader.isErroneous ω ρ
          (composeActiveSPSharedOuterTargetAssignmentForAct hsr R (outerAct ω)
            A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
  classical
  rcases exists_composeActiveSPShared_core_eventProb_le_chosen_card_sum hsr R
      outerAct A targets Core hCore with
    ⟨chosen, hcore⟩
  refine ⟨chosen, ?_⟩
  have hweighted :
      (∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G)))) ≤
        ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := by
    refine Finset.sum_le_sum ?_
    intro G _hG
    exact mul_le_mul_of_nonneg_right (hcard G) (Probability.eventProb_nonneg _)
  calc
    Probability.eventProb Core
        ≤ ∑ G : ActOut,
          ((targets G).card : ℝ) *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := hcore
    _ ≤ ∑ G : ActOut,
          B *
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := hweighted
    _ = B *
          ∑ G : ActOut,
            Probability.eventProb
              (fun ω =>
                outerAct ω = G ∧
                  R.toActiveReader.isErroneous ω ρ
                    (composeActiveSPSharedOuterTargetAssignmentForAct hsr R G
                      A (chosen G))) := by
          rw [Finset.mul_sum]
    _ = B *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
          rw [composeActiveSPShared_chosen_fiber_eventProb_sum_eq hsr R
            outerAct A chosen]

/-- All-active-domain core bound after Claim 4.14, for the concrete shared SP
syntax.  The domain parameter equality is discharged from `spDomain_param`. -/
theorem exists_composeActiveSPShared_core_eventProb_le_two_div_mul_chosen_event
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq ReadOut] [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    {ρ ρ₀ : ℝ}
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g)) :
    ∃ chosen : ActOut → LDF F (spDomain F d s r hsr).dim
        (spDomain F d s r hsr).upperDeg,
      Probability.eventProb Core ≤
        (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := by
  classical
  let targets : ActOut → Finset (LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :=
    fun G => domainPermissibleLDFs (spDomain F d s r hsr) (aOf G) ρ₀
  have hcard : ∀ G : ActOut, ((targets G).card : ℝ) ≤ 2 / ρ₀ := by
    intro G
    exact domainPermissibleLDFs_card_le_two_div_of_square_gap_of_param_eq_univ
      (spDomain F d s r hsr) (by rw [spDomain_param]) (aOf G) hρ₀_pos
      hsquare
  have hCore_targets :
      ∀ ω, Core ω →
        ∃ g, g ∈ targets (outerAct ω) ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g) := by
    intro ω hω
    rcases hCore ω hω with ⟨g, hgperm, herr⟩
    exact ⟨g,
      (mem_domainPermissibleLDFs_iff (spDomain F d s r hsr)
        (aOf (outerAct ω)) ρ₀ g).mpr hgperm,
      herr⟩
  exact exists_composeActiveSPShared_core_eventProb_le_cardBound_mul_chosen_event
    hsr R outerAct A targets (2 / ρ₀) hcard Core hCore_targets

/-- The chosen α(G)-fiber event is bounded by the original reader's restricted
soundness using the single global maximizer assignment. -/
theorem composeActiveSPShared_chosen_eventProb_le_activeSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (chosen : ActOut → LDF F (spDomain F d s r hsr).dim
      (spDomain F d s r hsr).upperDeg) :
    Probability.eventProb
        (fun ω =>
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A (chosen (outerAct ω)))) ≤
      ε := by
  exact
    (Probability.eventProb_mono (fun ω hω =>
      composeActiveSPShared_outer_chosen_isErroneous_of_target_isErroneous
        hsr R outerAct hreadAct A chosen hω)).trans
      (hsound (composeActiveSPSharedOuterChosenAssignment hsr R A chosen)
        (composeActiveSPSharedOuterChosenAssignment_activeAssignment hsr R A
          chosen))

/-- All-active-domain core estimate in Lemma 4.21 form for the shared
old-domain SP syntax. -/
theorem composeActiveSPShared_core_eventProb_le_two_div_mul_activeSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (outerAct : RandOut → ActOut)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    {ρ ρ₀ ε : ℝ} (hsound : R.ActiveSound ρ ε)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2)
    (Core : RandOut → Prop)
    (hCore : ∀ ω, Core ω →
      ∃ g : LDF F (spDomain F d s r hsr).dim
          (spDomain F d s r hsr).upperDeg,
        (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
          R.toActiveReader.isErroneous ω ρ
            (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
              (outerAct ω) A g)) :
    Probability.eventProb Core ≤ (2 / ρ₀) * ε := by
  classical
  rcases exists_composeActiveSPShared_core_eventProb_le_two_div_mul_chosen_event
      hsr R outerAct A aOf hρ₀_pos hsquare Core hCore with
    ⟨chosen, hcore⟩
  have hchosen :
      Probability.eventProb
          (fun ω =>
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                (outerAct ω) A (chosen (outerAct ω)))) ≤
        ε :=
    composeActiveSPShared_chosen_eventProb_le_activeSound hsr R outerAct
      hreadAct hsound A chosen
  calc
    Probability.eventProb Core
        ≤ (2 / ρ₀) *
          Probability.eventProb
            (fun ω =>
              R.toActiveReader.isErroneous ω ρ
                (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                  (outerAct ω) A (chosen (outerAct ω)))) := hcore
    _ ≤ (2 / ρ₀) * ε := by
          exact mul_le_mul_of_nonneg_left hchosen
            (div_nonneg (by norm_num) hρ₀_pos.le)

/-- In the shared-old-domain composition, the base-domain assignment seen by
an inner SP-style reader depends only on the old active domain `G`, not on the
particular outer local reader.  The hypothesis `hdomainVar` is exactly the
structural fact satisfied by the canonical SP active reader, where old-domain
table variables are represented by the point itself. -/
theorem sharedOldDomainInnerAssignment_domainAssignment_eq
    {d t : ℕ} {ADomIn : Domain F} {RandOut RandIn ActOut AuxOut ActIn ReadIn : Type}
    [DecidableEq ReadIn]
    (I : ActiveReadTupleData (spDomain F d s r hsr) ADomIn RandIn t
      ActIn ReadIn (Fin d → F))
    (outerAct : RandOut → ActOut)
    (hdomainVar : ∀ x : Fin d → F, I.domainVarAux x = x)
    (ω : RandOut)
    (A :
      LinearActiveReadVar (RandOut × ReadIn)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    ConcreteTupleReader.domainAssignment I.toActiveReader
        (sharedOldDomainInnerAssignment outerAct ω A) =
      fun x : Fin d → F => A (Sum.inr (Sum.inr (outerAct ω, x))) := by
  funext x
  change sharedOldDomainInnerAssignment outerAct ω A (Sum.inr (I.domainVarAux x)) =
    A (Sum.inr (Sum.inr (outerAct ω, x)))
  rw [hdomainVar x]
  rfl

/-- The shared-old-domain assignment supplies the `aOf G` witness required by
the Lemma 4.21 core counting theorem. The generic tagged composition does not have this
invariant; the CR composition uses it. -/
theorem exists_sharedOldDomainInnerAssignment_domainStable
    {d t : ℕ} {ADomIn : Domain F} {RandOut RandIn ActOut AuxOut ActIn ReadIn : Type}
    [DecidableEq ReadIn]
    (I : RandOut →
      ActiveReadTupleData (spDomain F d s r hsr) ADomIn RandIn t
        ActIn ReadIn (Fin d → F))
    (outerAct : RandOut → ActOut)
    (hdomainVar : ∀ (ω : RandOut) (x : Fin d → F), (I ω).domainVarAux x = x)
    (A :
      LinearActiveReadVar (RandOut × ReadIn)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    ∃ aOf : ActOut → (spDomain F d s r hsr).Assignment,
      ∀ ω : RandOut,
        ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A) =
          aOf (outerAct ω) := by
  refine ⟨fun G x => A (Sum.inr (Sum.inr (G, x))), ?_⟩
  intro ω
  exact sharedOldDomainInnerAssignment_domainAssignment_eq
    (I ω) outerAct (hdomainVar ω) ω A

/-- Concrete SP-reader version of the shared-old-domain invariant.  This is the
form used by the CR composition procedure: every inner reader is the canonical
SP reader for the tuple of old active variables touched by the sampled outer
local reader, and the old-domain assignment therefore factors through the old
active domain `G = outerAct ω`. -/
theorem exists_sharedOldDomainInnerAssignment_domainStable_concreteSP
    {d t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut AuxOut : Type}
    (xs : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (A :
      LinearActiveReadVar
        (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    ∃ aOf : ActOut → (spDomain F d s r hsr).Assignment,
      ∀ ω : RandOut,
        ConcreteTupleReader.domainAssignment
            ((concreteCanonicalFixedTupleSPActiveReadData hsr (xs ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A) =
          aOf (outerAct ω) := by
  exact exists_sharedOldDomainInnerAssignment_domainStable
    (fun ω => concreteCanonicalFixedTupleSPActiveReadData hsr (xs ω))
    outerAct
    (fun ω x => concreteCanonicalFixedTupleSPActiveReadData_domainVarAux hsr (xs ω) x)
    A

/-- Concrete SubSp-reader version of the shared-old-domain
invariant. This is the domain-stability witness needed for the core half of
Lemma 4.21 when the inner sampler is the `SubSpThree` sampler of Lemma 4.2
rather than the canonical SP inner sampler. -/
theorem exists_sharedOldDomainInnerAssignment_domainStable_concreteSubSp
    {d t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut AuxOut : Type}
    (xs : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (A :
      LinearActiveReadVar
        (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F) :
    ∃ aOf : ActOut → (spDomain F d s r hsr).Assignment,
      ∀ ω : RandOut,
        ConcreteTupleReader.domainAssignment
            ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
              (xs ω)).toActiveReader)
            (sharedOldDomainInnerAssignment outerAct ω A) =
          aOf (outerAct ω) := by
  exact exists_sharedOldDomainInnerAssignment_domainStable
    (fun ω => concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr (xs ω))
    outerAct
    (fun ω x =>
      concretePositiveAritySubSpFixedTupleSPActiveReadData_domainVarAux
        ht hsr (xs ω) x)
    A

/-- Fixed-assignment Lemma 4.21 soundness for the shared-old-domain SubSp composition.
This combines the peripheral/core split, the all-active-domain α(G) maximizer argument, and
the concrete domain-stability witness `aOf`. -/
theorem composeActiveSubSpShared_eventProb_isErroneous_le_peripheral_add_core
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty (SubSpThree F d (t - 1))]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut,
      {read : ReadOut // R.outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut,
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).ActiveSound ρ₀ εp)
    (A :
      LinearActiveReadVar (RandOut × SubSpActiveRead F d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (hA :
      (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).ActiveAssignment A)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hdomain : ∀ ω : RandOut,
      ConcreteTupleReader.domainAssignment
          ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
            (xsInner ω)).toActiveReader)
          (sharedOldDomainInnerAssignment outerAct ω A) =
        aOf (outerAct ω))
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    Probability.eventProb
        (fun sample : RandOut × SubSpThree F d (t - 1) =>
          ConcreteTupleReader.isErroneous
            ((composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
              hreadAct hreadPoint).toActiveReader)
            sample ρ A) ≤
      εp + (2 / ρ₀) * ε := by
  classical
  let T := (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex
    hreadAct hreadPoint).toActiveReader
  let Peripheral : RandOut × SubSpThree F d (t - 1) → Prop :=
    fun sample =>
      ((concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
        (sharedOldDomainInnerAssignment outerAct sample.1 A)
  let CoreL : RandOut → Prop :=
    fun ω => ∃ η : SubSpThree F d (t - 1),
      T.isErroneous (ω, η) ρ A ∧ ¬ Peripheral (ω, η)
  have hdecomp :
      ∀ sample : RandOut × SubSpThree F d (t - 1),
        T.isErroneous sample ρ A → Peripheral sample ∨ CoreL sample.1 := by
    intro sample herr
    by_cases hper : Peripheral sample
    · exact Or.inl hper
    · exact Or.inr ⟨sample.2, herr, hper⟩
  have hperipheral :
      Probability.eventProb Peripheral ≤ εp := by
    exact composeActiveSubSpShared_peripheral_eventProb_le_of_innerActiveSound
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint hinnerSound hA
  have hCoreWitness :
      ∀ ω, CoreL ω →
        ∃ g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg,
          (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSubSpSharedOuterTargetAssignmentForAct hsr R
                (outerAct ω) A g) := by
    intro ω hω
    rcases hω with ⟨η, herr, hnotPer⟩
    rcases composeActiveSubSpShared_isErroneous_imp_peripheral_or_outer_target
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint herr with
      hper | hcore
    · exact False.elim (hnotPer hper)
    · rcases hcore with ⟨g, hgperm, herrOuter⟩
      refine ⟨g, ?_, ?_⟩
      · rwa [← hdomain ω]
      · simp [composeActiveSubSpSharedOuterTargetAssignment] at herrOuter ⊢
        exact herrOuter
  have hcore :
      Probability.eventProb CoreL ≤ (2 / ρ₀) * ε :=
    composeActiveSubSpShared_core_eventProb_le_two_div_mul_activeSound
      hsr R outerAct hreadAct houterSound A aOf hρ₀_pos hsquare CoreL
      hCoreWitness
  calc
    Probability.eventProb (fun sample : RandOut × SubSpThree F d (t - 1) =>
        T.isErroneous sample ρ A)
        ≤ Probability.eventProb (fun sample : RandOut × SubSpThree F d (t - 1) =>
          Peripheral sample ∨ CoreL sample.1) :=
          Probability.eventProb_mono hdecomp
    _ ≤ Probability.eventProb Peripheral +
          Probability.eventProb
            (fun sample : RandOut × SubSpThree F d (t - 1) =>
              CoreL sample.1) :=
          DHK.eventProb_or_le Peripheral
            (fun sample : RandOut × SubSpThree F d (t - 1) =>
              CoreL sample.1)
    _ = Probability.eventProb Peripheral + Probability.eventProb CoreL := by
          rw [DHK.eventProb_fst
            (β := SubSpThree F d (t - 1)) CoreL]
    _ ≤ εp + (2 / ρ₀) * ε := by
          exact add_le_add hperipheral hcore

/-- Active-soundness form of Lemma 4.21 for the shared-old-domain SubSp composition.
Unlike the generic tagged composition theorem, this proves the paper's domain-sharing
invariant internally from the concrete assignment layout. -/
theorem composeActiveSubSpShared_activeSound_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty (SubSpThree F d (t - 1))]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut,
      {read : ReadOut // R.outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut,
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner ω)).ActiveSound ρ₀ εp)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    (composeActiveSubSpShared ht hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).ActiveSound ρ (εp + (2 / ρ₀) * ε) := by
  intro A hA
  rcases exists_sharedOldDomainInnerAssignment_domainStable_concreteSubSp
      ht hsr xsInner outerAct A with
    ⟨aOf, hdomain⟩
  exact
    composeActiveSubSpShared_eventProb_isErroneous_le_peripheral_add_core
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint houterSound
      hinnerSound A hA aOf hdomain hρ₀_pos hsquare

/-- Fixed-assignment Lemma 4.21 soundness for the concrete shared-old-domain
SP composition.  This combines the peripheral/core split, the
all-active-domain α(G) maximizer argument, and the concrete domain-stability
witness `aOf`. -/
theorem composeActiveSPShared_eventProb_isErroneous_le_peripheral_add_core
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty (CanonicalFixedTupleSPRand F d)]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut,
      {read : ReadOut // R.outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut,
      (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).ActiveSound
        ρ₀ εp)
    (A :
      LinearActiveReadVar (RandOut × SPRandActiveRead F d t)
        (AuxOut ⊕ (ActOut × (Fin d → F))) → F)
    (hA :
      (composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).ActiveAssignment A)
    (aOf : ActOut → (spDomain F d s r hsr).Assignment)
    (hdomain : ∀ ω : RandOut,
      ConcreteTupleReader.domainAssignment
          ((concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner ω)).toActiveReader)
          (sharedOldDomainInnerAssignment outerAct ω A) =
        aOf (outerAct ω))
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    Probability.eventProb
        (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
          ConcreteTupleReader.isErroneous
            ((composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
              hreadPoint).toActiveReader)
            sample ρ A) ≤
      εp + (2 / ρ₀) * ε := by
  classical
  let T := (composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
    hreadPoint).toActiveReader
  let Peripheral : RandOut × CanonicalFixedTupleSPRand F d → Prop :=
    fun sample =>
      ((concreteCanonicalFixedTupleSPActiveReadData hsr
        (xsInner sample.1)).toActiveReader).isErroneous sample.2 ρ₀
        (sharedOldDomainInnerAssignment outerAct sample.1 A)
  let CoreL : RandOut → Prop :=
    fun ω => ∃ η : CanonicalFixedTupleSPRand F d,
      T.isErroneous (ω, η) ρ A ∧ ¬ Peripheral (ω, η)
  have hdecomp :
      ∀ sample : RandOut × CanonicalFixedTupleSPRand F d,
        T.isErroneous sample ρ A → Peripheral sample ∨ CoreL sample.1 := by
    intro sample herr
    by_cases hper : Peripheral sample
    · exact Or.inl hper
    · exact Or.inr ⟨sample.2, herr, hper⟩
  have hperipheral :
      Probability.eventProb Peripheral ≤ εp := by
    exact composeActiveSPShared_peripheral_eventProb_le_of_innerActiveSound
      hsr R xsInner outerAct readIndex hreadAct hreadPoint hinnerSound hA
  have hCoreWitness :
      ∀ ω, CoreL ω →
        ∃ g : LDF F (spDomain F d s r hsr).dim
            (spDomain F d s r hsr).upperDeg,
          (spDomain F d s r hsr).IsPermissible ρ₀ (aOf (outerAct ω)) g ∧
            R.toActiveReader.isErroneous ω ρ
              (composeActiveSPSharedOuterTargetAssignmentForAct hsr R
                (outerAct ω) A g) := by
    intro ω hω
    rcases hω with ⟨η, herr, hnotPer⟩
    rcases composeActiveSPShared_isErroneous_imp_peripheral_or_outer_target
        hsr R xsInner outerAct readIndex hreadAct hreadPoint herr with
      hper | hcore
    · exact False.elim (hnotPer hper)
    · rcases hcore with ⟨g, hgperm, herrOuter⟩
      refine ⟨g, ?_, ?_⟩
      · rwa [← hdomain ω]
      · simp [composeActiveSPSharedOuterTargetAssignment] at herrOuter ⊢
        exact herrOuter
  have hcore :
      Probability.eventProb CoreL ≤ (2 / ρ₀) * ε :=
    composeActiveSPShared_core_eventProb_le_two_div_mul_activeSound
      hsr R outerAct hreadAct houterSound A aOf hρ₀_pos hsquare CoreL
      hCoreWitness
  calc
    Probability.eventProb (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
        T.isErroneous sample ρ A)
        ≤ Probability.eventProb (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
          Peripheral sample ∨ CoreL sample.1) :=
          Probability.eventProb_mono hdecomp
    _ ≤ Probability.eventProb Peripheral +
          Probability.eventProb
            (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
              CoreL sample.1) :=
          DHK.eventProb_or_le Peripheral
            (fun sample : RandOut × CanonicalFixedTupleSPRand F d =>
              CoreL sample.1)
    _ = Probability.eventProb Peripheral + Probability.eventProb CoreL := by
          rw [DHK.eventProb_fst
            (β := CanonicalFixedTupleSPRand F d) CoreL]
    _ ≤ εp + (2 / ρ₀) * ε := by
          exact add_le_add hperipheral hcore

/-- Active-soundness form of Lemma 4.21 for the concrete shared-old-domain SP
composition.  Unlike the generic tagged composition theorem, this theorem
proves the paper's domain-sharing invariant internally from the concrete
assignment layout. -/
theorem composeActiveSPShared_activeSound_of_innerActiveSound
    {D : Domain F} {d k t s r : ℕ} (hsr : s ≤ r)
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty (CanonicalFixedTupleSPRand F d)]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (R :
      ActiveReadTupleData D (spDomain F d s r hsr) RandOut k
        ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut,
      {read : ReadOut // R.outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : R.ActiveSound ρ ε)
    (hinnerSound : ∀ ω : RandOut,
      (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner ω)).ActiveSound
        ρ₀ εp)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    (composeActiveSPShared hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).ActiveSound ρ (εp + (2 / ρ₀) * ε) := by
  intro A hA
  rcases exists_sharedOldDomainInnerAssignment_domainStable_concreteSP
      hsr xsInner outerAct A with
    ⟨aOf, hdomain⟩
  exact composeActiveSPShared_eventProb_isErroneous_le_peripheral_add_core
    hsr R xsInner outerAct readIndex hreadAct hreadPoint houterSound hinnerSound
    A hA aOf hdomain hρ₀_pos hsquare

/-- Pointwise active soundness for the shared-family §4.5 composition, obtained
from the one-equation Lemma 4.21 after fixing the equation tag. -/
theorem composeActiveSPSharedFamily_activeSound_of_innerActiveSound
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (hsr : s ≤ r)
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local] [Nonempty (CanonicalFixedTupleSPRand F d)]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε)
    (hinnerSound : ∀ (e : Eq) (ω : Local),
      (concreteCanonicalFixedTupleSPActiveReadData hsr (xsInner e ω)).ActiveSound
        ρ₀ εp)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    ∀ e : Eq,
      ((composeActiveSPSharedFamily hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).toData e).ActiveSound ρ (εp + (2 / ρ₀) * ε) := by
  intro e A hA
  let C :=
    composeActiveSPShared hsr (R.toData e) (xsInner e) (outerAct e)
      (readIndex e) (hreadAct e) (hreadPoint e)
  have hCsound :
      C.ActiveSound ρ (εp + (2 / ρ₀) * ε) :=
    composeActiveSPShared_activeSound_of_innerActiveSound hsr (R.toData e)
      (xsInner e) (outerAct e) (readIndex e) (hreadAct e) (hreadPoint e)
      (houterSound e) (hinnerSound e) hρ₀_pos hsquare
  have hAcomp : C.ActiveAssignment A :=
    composeActiveSPSharedFamily_activeAssignment_to_composed hsr R xsInner
      outerAct readIndex hreadAct hreadPoint e hA
  have h := hCsound A hAcomp
  change Probability.eventProb (fun ω => C.toActiveReader.isErroneous ω ρ A) ≤
    εp + (2 / ρ₀) * ε
  exact h

/-- Pointwise active soundness for the shared-family SubSp
§4.5 composition, obtained from the one-equation Lemma 4.21 after
fixing the equation tag. -/
theorem composeActiveSubSpSharedFamily_activeSound_of_innerActiveSound
    {D : Domain F} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local] [Nonempty (SubSpThree F d (t - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (R :
      SharedActiveReadTupleFamily D (spDomain F d s r hsr) Eq Local k
        ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ ρ₀ ε εp : ℝ}
    (houterSound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε)
    (hinnerSound : ∀ (e : Eq) (ω : Local),
      (concretePositiveAritySubSpFixedTupleSPActiveReadData ht hsr
        (xsInner e ω)).ActiveSound ρ₀ εp)
    (hρ₀_pos : 0 < ρ₀)
    (hsquare :
      4 * (((spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ₀ ^ 2) :
    ∀ e : Eq,
      ((composeActiveSubSpSharedFamily ht hsr R xsInner outerAct readIndex
        hreadAct hreadPoint).toData e).ActiveSound ρ
          (εp + (2 / ρ₀) * ε) := by
  intro e A hA
  let C :=
    composeActiveSubSpShared ht hsr (R.toData e) (xsInner e) (outerAct e)
      (readIndex e) (hreadAct e) (hreadPoint e)
  have hCsound :
      C.ActiveSound ρ (εp + (2 / ρ₀) * ε) :=
    composeActiveSubSpShared_activeSound_of_innerActiveSound ht hsr (R.toData e)
      (xsInner e) (outerAct e) (readIndex e) (hreadAct e) (hreadPoint e)
      (houterSound e) (hinnerSound e) hρ₀_pos hsquare
  have hAcomp : C.ActiveAssignment A :=
    composeActiveSubSpSharedFamily_activeAssignment_to_composed ht hsr R xsInner
      outerAct readIndex hreadAct hreadPoint e hA
  have h := hCsound A hAcomp
  change Probability.eventProb (fun ω => C.toActiveReader.isErroneous ω ρ A) ≤
    εp + (2 / ρ₀) * ε
  exact h

end

end SubspaceVsPoint
end
end PCP.DFKRS
