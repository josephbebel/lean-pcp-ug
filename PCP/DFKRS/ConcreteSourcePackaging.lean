import PCP.DFKRS.MainReduction
import PCP.DFKRS.RestrictedReader
import PCP.DFKRS.SystemRepresentation

/-!
# DFKRS §3.2--§3.4: the residual conjunction system as quadratic product-check syntax

The Claim 3.4 reader does not produce one indicator-valued equation.  It
produces a fixed-width conjunction: the plugged product-check equation and all
of the reader's linear local tests.  This file defines that residual family
(`concreteClaim34ConjunctionSystem`), its ordered `N`-tuple amplification of Claim 3.6
(`ampConjunctionSystem`), and the finite-support algebra (`FiniteQuadratic`) that writes
each residual as a quadratic form in finitely many coordinates.  Every residual stays
indexed separately until the full-coefficient replacement (`concreteFullCoeffQuadratic`).

## Main results

* `concreteClaim34ProductCheckInput`, `concreteClaim34SparseProductCheckInput`: the
  full-coefficient residual system written as a quadratic `ProductCheckInput`, over all
  reader-support coordinates and with uniform per-equation query width respectively.
* `concreteClaim34SparseProductCheckInput_soundness_of_baseline` and
  `concreteClaim34SparseProductCheckInput_complete_of_lowDegreeProductCheck`: the `2 / |F|`
  soundness bound and perfect completeness of the sparse input.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The Claim 3.4 conjunction -/

/-- The residual family supplied by a concrete Claim 3.4 reader.

`none` is the plugged product-check equation.  `some j` is the `j`-th linear
local test, with `getD` padding the list by the zero equation so every reader
has the same residual index type. -/
def concreteClaim34ConjunctionSystem
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ) :
    RestrictedConjunctionSystem (F := F) where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := data.R.Var
  ConjIdx := data.Rand
  ResidualIdx := Option (Fin data.localTestCountBound)
  evalResidual := fun ω r _active A =>
    match r with
    | none =>
        prodCheckPluggedEvalFin Ψ (data.eqOf ω)
          (fun i => data.R.evaluator ω A i)
    | some j =>
        (data.R.localTests ω).getD j.1 (LinearForm.constForm 0) |>.eval A
  activeDep := fun _ _ => 0
  coreDep := fun ω _ => (data.R.localReaderSupport ω).card

omit [Fintype F] [DecidableEq F] in
/-- Padding by the zero equation preserves the conjunction of a bounded list of
linear tests. -/
theorem all_getD_linearForm_eval_eq_zero_iff
    {Var : Type} [DecidableEq Var]
    {Ls : List (LinearForm F Var)} {b : ℕ} (hL : Ls.length ≤ b)
    (A : Var → F) :
    (∀ j : Fin b,
      (Ls.getD j.1 (LinearForm.constForm 0)).eval A = 0) ↔
      ∀ L ∈ Ls, L.eval A = 0 := by
  constructor
  · intro hall L hmem
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hmem
    have hib : i < b := lt_of_lt_of_le hi hL
    have hj := hall ⟨i, hib⟩
    rw [List.getD_eq_getElem Ls (LinearForm.constForm 0) hi] at hj
    simpa [hLi] using hj
  · intro hall j
    by_cases hj : j.1 < Ls.length
    · rw [List.getD_eq_getElem Ls (LinearForm.constForm 0) hj]
      exact hall _ (List.getElem_mem hj)
    · rw [List.getD_eq_default Ls (LinearForm.constForm 0)
        (Nat.le_of_not_gt hj)]
      simp

/-- The residual conjunction is satisfied exactly on the reader's
acceptance event intersected with the plugged product-check equation. -/
theorem concreteClaim34ConjunctionSystem_evalResidual_eq_zero_iff
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ω : data.Rand) (A : data.R.Var → F) :
    (∀ r : Option (Fin data.localTestCountBound),
      (concreteClaim34ConjunctionSystem data).evalResidual ω r
        (fun e => Empty.elim e) A = 0) ↔
      data.R.accepts ω A ∧ data.ψ' ω A := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply (all_getD_linearForm_eval_eq_zero_iff
        (data.localTestCountBound_spec ω) A).mp
      intro j
      simpa [concreteClaim34ConjunctionSystem] using h (some j)
    · apply (data.ψ'_iff ω A).mpr
      simpa [concreteClaim34ConjunctionSystem] using h none
  · rintro ⟨hacc, hψ⟩ r
    cases r with
    | none =>
        simpa [concreteClaim34ConjunctionSystem] using
          (data.ψ'_iff ω A).mp hψ
    | some j =>
        apply (all_getD_linearForm_eval_eq_zero_iff
          (data.localTestCountBound_spec ω) A).mpr hacc j

/-- The conjunction family and the indicator-valued system
`concreteTargetClaim34System` have the same satisfaction fraction.  This is an
identity of events only; the source used below retains every residual equation. -/
theorem concreteClaim34ConjunctionSystem_satFrac_eq_indicator
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (a : (concreteTargetClaim34System data.R data.ψ').Assignment) :
    (concreteClaim34ConjunctionSystem data).satFrac a.active a.core =
      a.satFrac := by
  classical
  unfold RestrictedConjunctionSystem.satFrac
  rw [concreteTargetClaim34System_satFrac_eq data.R data.ψ' a]
  congr 1
  funext ω
  apply propext
  exact concreteClaim34ConjunctionSystem_evalResidual_eq_zero_iff data ω a.core

/-! ### Ordered tuple amplification of the residual family -/

/-- The ordered N-tuple conjunction family from DFKRS Claim 3.6.  The residual
index remembers which tuple coordinate and which residual of that coordinate
is being tested. -/
def ampConjunctionSystem (Φ : RestrictedConjunctionSystem (F := F))
    (N : ℕ) (hN : 0 < N) : RestrictedConjunctionSystem (F := F) := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact
    { ActIdx := Φ.ActIdx
      activeDomain := Φ.activeDomain
      CoreIdx := Φ.CoreIdx
      ConjIdx := Fin N → Φ.ConjIdx
      ResidualIdx := Fin N × Φ.ResidualIdx
      evalResidual := fun e ir active core =>
        Φ.evalResidual (e ir.1) ir.2 active core
      activeDep := fun e ir => Φ.activeDep (e ir.1) ir.2
      coreDep := fun e ir => Φ.coreDep (e ir.1) ir.2 }

instance ampConjunctionSystem_conjFintype
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N) :
    Fintype (ampConjunctionSystem Φ N hN).ConjIdx := by
  dsimp [ampConjunctionSystem]
  infer_instance

instance ampConjunctionSystem_conjNonempty
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N) :
    Nonempty (ampConjunctionSystem Φ N hN).ConjIdx := by
  dsimp [ampConjunctionSystem]
  exact ⟨fun _ => Classical.choice (inferInstance : Nonempty Φ.ConjIdx)⟩

instance ampConjunctionSystem_residualFintype
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N) :
    Fintype (ampConjunctionSystem Φ N hN).ResidualIdx := by
  dsimp [ampConjunctionSystem]
  infer_instance

instance ampConjunctionSystem_residualNonempty
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N) :
    Nonempty (ampConjunctionSystem Φ N hN).ResidualIdx := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  dsimp [ampConjunctionSystem]
  infer_instance

instance ampConjunctionSystem_residualDecidableEq
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N) :
    DecidableEq (ampConjunctionSystem Φ N hN).ResidualIdx := by
  dsimp [ampConjunctionSystem]
  infer_instance

omit [Fintype F] in
/-- A tuple is fully satisfied exactly when every component conjunction is
fully satisfied.  No residual is replaced by an indicator in this identity. -/
theorem ampConjunctionSystem_fullySat_iff
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N)
    (active : ∀ i : Φ.ActIdx,
      LDF F (Φ.activeDomain i).dim (Φ.activeDomain i).upperDeg)
    (core : Φ.CoreIdx → F) (e : (ampConjunctionSystem Φ N hN).ConjIdx) :
    (∀ ir : (ampConjunctionSystem Φ N hN).ResidualIdx,
      (ampConjunctionSystem Φ N hN).evalResidual e ir active core = 0) ↔
      ∀ i : Fin N, ∀ r : Φ.ResidualIdx,
        Φ.evalResidual (e i) r active core = 0 := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  constructor
  · intro h i r
    exact h (i, r)
  · intro h ir
    exact h ir.1 ir.2

omit [Fintype F] in
/-- The ordered tuple conjunction has the product probability of its base
conjunction.  This is the residual-family form of DFKRS Claim 3.6: the tuple
coordinates remain independent, while every residual in a coordinate is kept
inside that coordinate's conjunction event. -/
theorem ampConjunctionSystem_satFrac_eq_pow
    (Φ : RestrictedConjunctionSystem (F := F)) (N : ℕ) (hN : 0 < N)
    (active : ∀ i : Φ.ActIdx,
      LDF F (Φ.activeDomain i).dim (Φ.activeDomain i).upperDeg)
    (core : Φ.CoreIdx → F) :
    (ampConjunctionSystem Φ N hN).satFrac active core =
      (Φ.satFrac active core) ^ N := by
  classical
  unfold RestrictedConjunctionSystem.satFrac
  rw [DHK.eventProb_eq_card_filter_div, DHK.eventProb_eq_card_filter_div]
  have hset :
      ((Finset.univ : Finset (Fin N → Φ.ConjIdx)).filter
        (fun e => ∀ ir : Fin N × Φ.ResidualIdx,
          Φ.evalResidual (e ir.1) ir.2 active core = 0))
      = Fintype.piFinset (fun _ : Fin N =>
          (Finset.univ : Finset Φ.ConjIdx).filter
            (fun c => ∀ r, Φ.evalResidual c r active core = 0)) := by
    ext e
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro he
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro r
      exact he (i, r)
    · intro he ir
      exact (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp he ir.1)).2 ir.2
  change
      ((Finset.univ : Finset (Fin N → Φ.ConjIdx)).filter
        (fun e => ∀ ir : Fin N × Φ.ResidualIdx,
          Φ.evalResidual (e ir.1) ir.2 active core = 0)).card /
        (Fintype.card (Fin N → Φ.ConjIdx) : ℝ)
      =
      (((Finset.univ : Finset Φ.ConjIdx).filter
        (fun c => ∀ r, Φ.evalResidual c r active core = 0)).card /
        (Fintype.card Φ.ConjIdx : ℝ)) ^ N
  rw [hset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [div_pow]

/-! ### Finite-support coordinate algebra -/

/-- The union of all variables read by a variable-target reader family. -/
noncomputable def allReaderSupport
    {D : Domain F} {Rand : Type} [Fintype Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) : Finset R.Var := by
  classical
  exact (Finset.univ : Finset Rand).biUnion (fun ω => R.localReaderSupport ω)

omit [Fintype F] in
theorem localReaderSupport_subset_allReaderSupport
    {D : Domain F} {Rand : Type} [Fintype Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ω : Rand) :
    R.localReaderSupport ω ⊆ allReaderSupport R := by
  classical
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ _, hv⟩

omit [Fintype F] in
theorem localTest_support_subset_allReaderSupport
    {D : Domain F} {Rand : Type} [Fintype Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ω : Rand)
    {L : LinearForm F R.Var} (hL : L ∈ R.localTests ω) :
    L.support ⊆ allReaderSupport R := by
  intro v hv
  apply localReaderSupport_subset_allReaderSupport R ω
  exact Finset.mem_union_left _ (LinearForm.mem_listSupport_of_mem hL hv)

omit [Fintype F] in
theorem evaluator_support_subset_allReaderSupport
    {D : Domain F} {Rand : Type} [Fintype Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ω : Rand) (i : Fin k) :
    (R.evaluators ω i).support ⊆ allReaderSupport R := by
  intro v hv
  apply localReaderSupport_subset_allReaderSupport R ω
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)

omit [Fintype F] in
/-- The union of all local reader supports is bounded by the number of reader
indices times the local access bound. This is the finite-union accounting
step used when the residual family is restricted to a finite coordinate set. -/
theorem allReaderSupport_card_le
    {D : Domain F} {Rand : Type} [Fintype Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k)
    {testCount supportBound : ℕ}
    (hcount : ∀ ω : Rand, (R.localTests ω).length ≤ testCount)
    (htests : ∀ (ω : Rand) (L : LinearForm F R.Var),
      L ∈ R.localTests ω → L.support.card ≤ supportBound)
    (hevals : ∀ (ω : Rand) (i : Fin k),
      (R.evaluators ω i).support.card ≤ supportBound) :
    (allReaderSupport R).card ≤
      Fintype.card Rand * ((testCount + k) * supportBound) := by
  classical
  unfold allReaderSupport
  calc
    ((Finset.univ : Finset Rand).biUnion
        (fun ω => R.localReaderSupport ω)).card ≤
        (Finset.univ : Finset Rand).card *
          ((testCount + k) * supportBound) := by
      exact Finset.card_biUnion_le_card_mul
        (Finset.univ : Finset Rand)
        (fun ω => R.localReaderSupport ω)
        ((testCount + k) * supportBound)
        (fun ω _hω => ConcreteTargetReader.localReaderSupport_card_le R ω
          (hcount ω)
          (fun L hL => htests ω L hL)
          (fun i => hevals ω i))
    _ = Fintype.card Rand * ((testCount + k) * supportBound) := by
      simp

/-- The generated Claim 3.4 reader family has a finite global support whose
cardinality is bounded by the number of generated indices and the local access
bound. This is the size bound for the finite-coordinate
quadratic forms below. -/
theorem PaperClaim34ConcreteProductCheckData.allReaderSupport_card_le
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ) :
    (allReaderSupport data.R).card ≤
      Fintype.card data.Rand *
        ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
          data.localReadSupportBound) := by
  exact PCP.DFKRS.allReaderSupport_card_le data.R
    data.localTestCountBound_spec
    data.localTestSupportBound
    data.evaluatorSupportBound

/-- Coefficients of a linear form in the canonical finite coordinate set S.
Coordinates outside the declared support are explicitly zero. -/
def finiteSupportCoeff {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L : LinearForm F Var) (i : Fin S.card) : F :=
  if ((Finset.equivFin S).symm i).1 ∈ L.support then
    L.coeff ((Finset.equivFin S).symm i).1
  else 0

omit [Fintype F] [DecidableEq F] in
theorem finiteSupportCoeff_eq_zero_of_not_mem_support
    {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L : LinearForm F Var) (i : Fin S.card)
    (h : ((Finset.equivFin S).symm i).1 ∉ L.support) :
    finiteSupportCoeff S L i = 0 := by
  unfold finiteSupportCoeff
  rw [ite_eq_right h]

/-- The finite coordinate assignment induced by an assignment of all reader
variables. -/
def finiteSupportAssignment {Var : Type} [DecidableEq Var]
    (S : Finset Var) (A : Var → F) (i : Fin S.card) : F :=
  A ((Finset.equivFin S).symm i).1

/-- Extend a finite coordinate assignment to the original variable alphabet,
using zero outside the chosen finite support. -/
def finiteSupportExtension {Var : Type} [DecidableEq Var]
    (S : Finset Var) (B : Fin S.card → F) : Var → F :=
  fun v => if hv : v ∈ S then
    B ((Finset.equivFin S) ⟨v, hv⟩)
  else 0

/-- The canonical coordinates `i : Fin S.card` whose variable lies in `V`.  It is a
filtered preimage rather than an arbitrary coordinate bound, so its cardinality is
at most `V.card` (`finiteSupportIndexSet_card_le`). -/

noncomputable def finiteSupportIndexSet {Var : Type} [DecidableEq Var]
    (S V : Finset Var) : Finset (Fin S.card) := by
  classical
  exact (Finset.univ : Finset (Fin S.card)).filter
    (fun i => ((Finset.equivFin S).symm i).1 ∈ V)

theorem finiteSupportIndexSet_mem_iff {Var : Type} [DecidableEq Var]
    (S V : Finset Var) (i : Fin S.card) :
    i ∈ finiteSupportIndexSet S V ↔
      ((Finset.equivFin S).symm i).1 ∈ V := by
  simp [finiteSupportIndexSet]

theorem finiteSupportIndexSet_card_le {Var : Type} [DecidableEq Var]
    (S V : Finset Var) :
    (finiteSupportIndexSet S V).card ≤ V.card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun i : Fin S.card => ((Finset.equivFin S).symm i).1)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj hij
    have hsub :
        (Finset.equivFin S).symm i = (Finset.equivFin S).symm j :=
      Subtype.ext hij
    exact (Finset.equivFin S).symm.injective hsub

omit [Fintype F] [DecidableEq F] in
/-- Restricting the zero extension recovers every finite coordinate exactly. -/
theorem finiteSupportAssignment_extension {Var : Type} [DecidableEq Var]
    (S : Finset Var) (B : Fin S.card → F) :
    finiteSupportAssignment S (finiteSupportExtension S B) = B := by
  funext i
  unfold finiteSupportAssignment finiteSupportExtension
  have hi : ((Finset.equivFin S).symm i).1 ∈ S :=
    ((Finset.equivFin S).symm i).2
  simp [hi]

omit [Fintype F] [DecidableEq F] in
/-- A linear reader form evaluates exactly as its finite-support coordinate
sum. -/
theorem linearForm_eval_finiteSupport
    {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L : LinearForm F Var) (A : Var → F)
    (hS : L.support ⊆ S) :
    L.eval A = L.const + ∑ i : Fin S.card,
      finiteSupportCoeff S L i * finiteSupportAssignment S A i := by
  unfold LinearForm.eval finiteSupportCoeff finiteSupportAssignment
  have hsum :
      (∑ v ∈ L.support, L.coeff v * A v) =
        ∑ v ∈ S, (if v ∈ L.support then L.coeff v else 0) * A v := by
    calc
      (∑ v ∈ L.support, L.coeff v * A v) =
          ∑ v ∈ L.support,
            (if v ∈ L.support then L.coeff v else 0) * A v := by
            apply Finset.sum_congr rfl
            intro v hv
            simp [hv]
      _ = ∑ v ∈ S, (if v ∈ L.support then L.coeff v else 0) * A v := by
            exact Finset.sum_subset hS (by
              intro v _hv hnot
              rw [ite_eq_right hnot]
              simp)
  rw [hsum]
  congr 1
  calc
    (∑ v ∈ S, (if v ∈ L.support then L.coeff v else 0) * A v) =
        ∑ v : S, (if v.1 ∈ L.support then L.coeff v.1 else 0) * A v.1 := by
          exact (Finset.sum_coe_sort S
            (fun v => (if v ∈ L.support then L.coeff v else 0) * A v)).symm
    _ = ∑ i : Fin S.card,
        (if ((Finset.equivFin S).symm i).1 ∈ L.support then
          L.coeff ((Finset.equivFin S).symm i).1 else 0) *
            A ((Finset.equivFin S).symm i).1 := by
          rw [← Fintype.sum_equiv (Finset.equivFin S)
            (fun v : S =>
              (if v.1 ∈ L.support then L.coeff v.1 else 0) * A v.1)
            (fun i : Fin S.card =>
              (if ((Finset.equivFin S).symm i).1 ∈ L.support then
                L.coeff ((Finset.equivFin S).symm i).1 else 0) *
                A ((Finset.equivFin S).symm i).1)
            (fun v => by simp)]

/-! ### Quadratic forms on the finite reader support -/

/-- A constant/linear/quadratic form on a finite coordinate set.  This is the
coefficient shape required by ProductCheckInput.rawEval. -/
structure FiniteQuadratic (q : ℕ) where
  cst : F
  lin : Fin q → F
  quad : Fin q → Fin q → F

namespace FiniteQuadratic

/-- Evaluate a finite quadratic form on a coordinate assignment. -/
def eval {q : ℕ} (Q : FiniteQuadratic (F := F) q) (A : Fin q → F) : F :=
  Q.cst + (∑ i, Q.lin i * A i) +
    ∑ u, ∑ v, Q.quad u v * (A u * A v)

/-- The quadratic form for a constant. -/
def const (c : F) (q : ℕ) : FiniteQuadratic (F := F) q where
  cst := c
  lin := fun _ => 0
  quad := fun _ _ => 0

/-- The affine quadratic form obtained from one reader linear form. -/
def linear {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L : LinearForm F Var) :
    FiniteQuadratic (F := F) S.card where
  cst := L.const
  lin := fun i => finiteSupportCoeff S L i
  quad := fun _ _ => 0

/-- The quadratic form for the product of two reader linear forms. -/
def product {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L M : LinearForm F Var) :
    FiniteQuadratic (F := F) S.card where
  cst := L.const * M.const
  lin := fun i =>
    L.const * finiteSupportCoeff S M i +
      M.const * finiteSupportCoeff S L i
  quad := fun u v =>
    finiteSupportCoeff S L u * finiteSupportCoeff S M v

/-- Coefficientwise sum of two finite quadratic forms. -/
def add {q : ℕ} (P Q : FiniteQuadratic (F := F) q) :
    FiniteQuadratic (F := F) q where
  cst := P.cst + Q.cst
  lin := fun i => P.lin i + Q.lin i
  quad := fun u v => P.quad u v + Q.quad u v

/-- Coefficientwise negation of a finite quadratic form. -/
def neg {q : ℕ} (P : FiniteQuadratic (F := F) q) :
    FiniteQuadratic (F := F) q where
  cst := -P.cst
  lin := fun i => -P.lin i
  quad := fun u v => -P.quad u v

/-- Difference of two finite quadratic forms, `P + (-Q)`. -/
def sub {q : ℕ} (P Q : FiniteQuadratic (F := F) q) :
    FiniteQuadratic (F := F) q :=
  add P (neg Q)

/-- Scalar multiple `c • P` of a finite quadratic form, coefficientwise. -/
def smul (c : F) {q : ℕ} (P : FiniteQuadratic (F := F) q) :
    FiniteQuadratic (F := F) q where
  cst := c * P.cst
  lin := fun i => c * P.lin i
  quad := fun u v => c * P.quad u v

/-- Coefficientwise sum of a finite family of finite quadratic forms. -/
def sum {ι : Type} [Fintype ι] {q : ℕ}
    (P : ι → FiniteQuadratic (F := F) q) :
    FiniteQuadratic (F := F) q where
  cst := ∑ i, (P i).cst
  lin := fun v => ∑ i, (P i).lin v
  quad := fun u v => ∑ i, (P i).quad u v

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_const {q : ℕ} (c : F) (A : Fin q → F) :
    eval (const c q) A = c := by
  simp [eval, const]

omit [Fintype F] [DecidableEq F] in
theorem eval_add {q : ℕ} (P Q : FiniteQuadratic (F := F) q) (A : Fin q → F) :
    eval (add P Q) A = eval P A + eval Q A := by
  unfold eval add
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

omit [Fintype F] [DecidableEq F] in
theorem eval_neg {q : ℕ} (P : FiniteQuadratic (F := F) q) (A : Fin q → F) :
    eval (neg P) A = -eval P A := by
  unfold eval neg
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

omit [Fintype F] [DecidableEq F] in
theorem eval_sub {q : ℕ} (P Q : FiniteQuadratic (F := F) q) (A : Fin q → F) :
    eval (sub P Q) A = eval P A - eval Q A := by
  unfold sub
  rw [eval_add, eval_neg]
  ring

omit [Fintype F] [DecidableEq F] in
theorem eval_smul (c : F) {q : ℕ} (P : FiniteQuadratic (F := F) q)
    (A : Fin q → F) :
    eval (smul c P) A = c * eval P A := by
  unfold eval smul
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  ring

omit [Fintype F] [DecidableEq F] in
theorem eval_sum {ι : Type} [Fintype ι] {q : ℕ}
    (P : ι → FiniteQuadratic (F := F) q) (A : Fin q → F) :
    eval (sum P) A = ∑ i, eval (P i) A := by
  unfold eval sum
  have hlin :
      (∑ v : Fin q, (∑ i : ι, (P i).lin v) * A v) =
        ∑ i : ι, ∑ v : Fin q, (P i).lin v * A v := by
    calc
      (∑ v : Fin q, (∑ i : ι, (P i).lin v) * A v) =
          ∑ v : Fin q, ∑ i : ι, (P i).lin v * A v := by
            apply Finset.sum_congr rfl
            intro v _hv
            rw [Finset.sum_mul]
      _ = ∑ i : ι, ∑ v : Fin q, (P i).lin v * A v := by
            rw [Finset.sum_comm]
  have hquad :
      (∑ u : Fin q, ∑ v : Fin q,
          (∑ i : ι, (P i).quad u v) * (A u * A v)) =
        ∑ i : ι, ∑ u : Fin q, ∑ v : Fin q,
          (P i).quad u v * (A u * A v) := by
    calc
      (∑ u : Fin q, ∑ v : Fin q,
          (∑ i : ι, (P i).quad u v) * (A u * A v)) =
          ∑ u : Fin q, ∑ v : Fin q, ∑ i : ι,
            (P i).quad u v * (A u * A v) := by
            apply Finset.sum_congr rfl
            intro u _hu
            apply Finset.sum_congr rfl
            intro v _hv
            rw [Finset.sum_mul]
      _ = ∑ u : Fin q, ∑ i : ι, ∑ v : Fin q,
            (P i).quad u v * (A u * A v) := by
            apply Finset.sum_congr rfl
            intro u _hu
            rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ u : Fin q, ∑ v : Fin q,
            (P i).quad u v * (A u * A v) := by
            rw [Finset.sum_comm]
  rw [hlin, hquad]
  have hcombine :
      (∑ i : ι, (P i).cst) +
          (∑ i : ι, ∑ v : Fin q, (P i).lin v * A v) +
          (∑ i : ι, ∑ u : Fin q, ∑ v : Fin q,
            (P i).quad u v * (A u * A v)) =
        ∑ i : ι,
          ((P i).cst + (∑ v : Fin q, (P i).lin v * A v) +
            ∑ u : Fin q, ∑ v : Fin q,
              (P i).quad u v * (A u * A v)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hcombine]

omit [Fintype F] [DecidableEq F] in
theorem eval_linear {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L : LinearForm F Var) (A : Var → F)
    (hS : L.support ⊆ S) :
    eval (linear S L) (finiteSupportAssignment S A) = L.eval A := by
  simpa [eval, linear] using
    (linearForm_eval_finiteSupport S L A hS).symm

omit [Fintype F] [DecidableEq F] in
theorem eval_product {Var : Type} [DecidableEq Var]
    (S : Finset Var) (L M : LinearForm F Var) (A : Var → F)
    (hL : L.support ⊆ S) (hM : M.support ⊆ S) :
    eval (product S L M) (finiteSupportAssignment S A) = L.eval A * M.eval A := by
  have hL' := linearForm_eval_finiteSupport S L A hL
  have hM' := linearForm_eval_finiteSupport S M A hM
  have hlin :
      (∑ i : Fin S.card,
        (L.const * finiteSupportCoeff S M i +
          M.const * finiteSupportCoeff S L i) *
            finiteSupportAssignment S A i) =
        L.const * ∑ i : Fin S.card,
            finiteSupportCoeff S M i * finiteSupportAssignment S A i +
          M.const * ∑ i : Fin S.card,
            finiteSupportCoeff S L i * finiteSupportAssignment S A i := by
    calc
      (∑ i : Fin S.card,
        (L.const * finiteSupportCoeff S M i +
          M.const * finiteSupportCoeff S L i) *
            finiteSupportAssignment S A i) =
          ∑ i : Fin S.card,
            (L.const * (finiteSupportCoeff S M i *
              finiteSupportAssignment S A i) +
             M.const * (finiteSupportCoeff S L i *
              finiteSupportAssignment S A i)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (∑ i : Fin S.card,
              L.const * (finiteSupportCoeff S M i *
                finiteSupportAssignment S A i)) +
            ∑ i : Fin S.card,
              M.const * (finiteSupportCoeff S L i *
                finiteSupportAssignment S A i) := by
            rw [Finset.sum_add_distrib]
      _ = L.const * ∑ i : Fin S.card,
            finiteSupportCoeff S M i * finiteSupportAssignment S A i +
          M.const * ∑ i : Fin S.card,
            finiteSupportCoeff S L i * finiteSupportAssignment S A i := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hquad :
      (∑ u : Fin S.card, ∑ v : Fin S.card,
        finiteSupportCoeff S L u * finiteSupportCoeff S M v *
          (finiteSupportAssignment S A u * finiteSupportAssignment S A v)) =
        (∑ u : Fin S.card,
            finiteSupportCoeff S L u * finiteSupportAssignment S A u) *
          (∑ v : Fin S.card,
            finiteSupportCoeff S M v * finiteSupportAssignment S A v) := by
    calc
      (∑ u : Fin S.card, ∑ v : Fin S.card,
        finiteSupportCoeff S L u * finiteSupportCoeff S M v *
          (finiteSupportAssignment S A u * finiteSupportAssignment S A v)) =
          ∑ u : Fin S.card, ∑ v : Fin S.card,
            (finiteSupportCoeff S L u * finiteSupportAssignment S A u) *
              (finiteSupportCoeff S M v * finiteSupportAssignment S A v) := by
            apply Finset.sum_congr rfl
            intro u _hu
            apply Finset.sum_congr rfl
            intro v _hv
            ring
      _ = ∑ u : Fin S.card,
            (finiteSupportCoeff S L u * finiteSupportAssignment S A u) *
              (∑ v : Fin S.card,
                finiteSupportCoeff S M v * finiteSupportAssignment S A v) := by
            apply Finset.sum_congr rfl
            intro u _hu
            rw [Finset.mul_sum]
      _ = (∑ u : Fin S.card,
            finiteSupportCoeff S L u * finiteSupportAssignment S A u) *
          (∑ v : Fin S.card,
            finiteSupportCoeff S M v * finiteSupportAssignment S A v) := by
            rw [Finset.sum_mul]
  unfold eval product
  rw [hlin, hquad]
  calc
    L.const * M.const +
          (L.const * ∑ i : Fin S.card,
            finiteSupportCoeff S M i * finiteSupportAssignment S A i +
            M.const * ∑ i : Fin S.card,
            finiteSupportCoeff S L i * finiteSupportAssignment S A i) +
          (∑ u : Fin S.card,
            finiteSupportCoeff S L u * finiteSupportAssignment S A u) *
            (∑ v : Fin S.card,
            finiteSupportCoeff S M v * finiteSupportAssignment S A v) =
        (L.const + ∑ i : Fin S.card,
          finiteSupportCoeff S L i * finiteSupportAssignment S A i) *
          (M.const + ∑ i : Fin S.card,
          finiteSupportCoeff S M i * finiteSupportAssignment S A i) := by
            ring
    _ = L.eval A * M.eval A := by rw [hL', hM']

end FiniteQuadratic

/-! ### Tagged finite-support quadratic algebra -/

/-- The tagged coordinate set `Σ r, support r` of a residual family: each residual `r`
gets its own copy of its support coordinates.  The tag keeps the residual index in the
quadratic coefficient, which prevents cross-residual products from being introduced by
the finite-coordinate relabeling. -/

noncomputable def supportTaggedFinset {R : Type} [Fintype R] {q : ℕ}
    (support : R → Finset (Fin q)) : Finset (Σ _ : R, Fin q) := by
  classical
  exact (Finset.univ : Finset R).sigma support

/-- The underlying coordinate `Fin q` of the `u`-th tagged coordinate (forgetting the
residual tag). -/
noncomputable def supportTaggedVarMap {R : Type} [Fintype R] {q : ℕ}
    (support : R → Finset (Fin q))
    (u : Fin (supportTaggedFinset support).card) : Fin q :=
  ((Finset.equivFin (supportTaggedFinset support)).symm u).1.2

/-- Linear coefficient of the `u`-th tagged coordinate `(r, i)`: `weight r` times the
linear coefficient of `Q r` at `i`. -/
noncomputable def supportTaggedLin {R : Type} [Fintype R] {q : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (u : Fin (supportTaggedFinset support).card) : F :=
  let z := (Finset.equivFin (supportTaggedFinset support)).symm u
  weight z.1.1 * (Q z.1.1).lin z.1.2

/-- Quadratic coefficient of the tagged pair `((r, i), (r', j))`: `weight r` times the
quadratic coefficient of `Q r` at `(i, j)` when `r = r'`, and `0` across residuals. -/
noncomputable def supportTaggedQuad {R : Type} [Fintype R] {q : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (u v : Fin (supportTaggedFinset support).card) : F := by
  classical
  let z := (Finset.equivFin (supportTaggedFinset support)).symm u
  let z' := (Finset.equivFin (supportTaggedFinset support)).symm v
  exact if z.1.1 = z'.1.1 then
    weight z.1.1 * (Q z.1.1).quad z.1.2 z'.1.2
  else 0

/-- Constant term of the weighted residual sum `∑ r, weight r * Q r`. -/
noncomputable def supportTaggedCst {R : Type} [Fintype R] {q : ℕ}
    (weight : R → F) (Q : R → FiniteQuadratic (F := F) q) : F :=
  ∑ r, weight r * (Q r).cst

omit [Fintype F] [DecidableEq F] in
/-- The tagged quadratic form evaluates to the weighted residual sum
`∑ r, weight r * (Q r).eval A`, provided each `Q r` has zero linear and quadratic
coefficients outside `support r`.  These support-zero conditions are the two
finite-coordinate restrictions used in the paper's coefficient step; the identity is
stated before padding to a uniform width. -/
theorem supportTaggedQuadratic_eval_eq
    {R : Type} [Fintype R] {q : ℕ}
    (support : R → Finset (Fin q))
    (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (hlin : ∀ r i, i ∉ support r → (Q r).lin i = 0)
    (hquad : ∀ r i j, i ∉ support r ∨ j ∉ support r →
      (Q r).quad i j = 0)
    (A : Fin q → F) :
    supportTaggedCst weight Q +
        ∑ u, supportTaggedLin support weight Q u * A (supportTaggedVarMap support u) +
        ∑ u, ∑ v, supportTaggedQuad support weight Q u v *
          (A (supportTaggedVarMap support u) * A (supportTaggedVarMap support v)) =
      ∑ r, weight r * (Q r).eval A := by
  classical
  have hlin_restrict (r : R) :
      (∑ i : Fin q, (Q r).lin i * A i) =
        ∑ i ∈ support r, (Q r).lin i * A i := by
    calc
      (∑ i : Fin q, (Q r).lin i * A i) =
          ∑ i ∈ (Finset.univ : Finset (Fin q)), (Q r).lin i * A i := rfl
      _ = ∑ i ∈ support r, (Q r).lin i * A i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [hlin r i hi, zero_mul])
  have hquad_inner (r : R) (i : Fin q) :
      (∑ j : Fin q, (Q r).quad i j * (A i * A j)) =
        ∑ j ∈ support r, (Q r).quad i j * (A i * A j) := by
    calc
      (∑ j : Fin q, (Q r).quad i j * (A i * A j)) =
          ∑ j ∈ (Finset.univ : Finset (Fin q)),
            (Q r).quad i j * (A i * A j) := rfl
      _ = ∑ j ∈ support r, (Q r).quad i j * (A i * A j) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun j _ hj => by
            rw [hquad r i j (Or.inr hj), zero_mul])
  have hquad_restrict (r : R) :
      (∑ i : Fin q, ∑ j : Fin q, (Q r).quad i j * (A i * A j)) =
        ∑ i ∈ support r, ∑ j ∈ support r,
          (Q r).quad i j * (A i * A j) := by
    calc
      (∑ i : Fin q, ∑ j : Fin q, (Q r).quad i j * (A i * A j)) =
          ∑ i ∈ (Finset.univ : Finset (Fin q)),
            ∑ j : Fin q, (Q r).quad i j * (A i * A j) := rfl
      _ = ∑ i ∈ support r, ∑ j : Fin q, (Q r).quad i j * (A i * A j) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hquad r i j (Or.inl hi), zero_mul])
      _ = ∑ i ∈ support r, ∑ j ∈ support r,
            (Q r).quad i j * (A i * A j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hquad_inner r i
  let T : Finset (Σ _ : R, Fin q) := supportTaggedFinset support
  have hsum :
      ∀ (f : (Σ _ : R, Fin q) → F),
        (∑ u : Fin T.card, f ((Finset.equivFin T).symm u).1) =
          ∑ z ∈ T, f z := by
    intro f
    calc
      (∑ u : Fin T.card, f ((Finset.equivFin T).symm u).1) =
          ∑ z : T, f z.1 := by
            exact (Fintype.sum_equiv (Finset.equivFin T)
              (fun z : T => f z.1)
              (fun u : Fin T.card => f ((Finset.equivFin T).symm u).1)
              (fun z => by simp)).symm
      _ = ∑ z ∈ T, f z := Finset.sum_coe_sort T f
  have hlin_tag :
      ∑ u, supportTaggedLin support weight Q u * A (supportTaggedVarMap support u) =
        ∑ r, ∑ i ∈ support r,
          weight r * ((Q r).lin i * A i) := by
    unfold supportTaggedLin supportTaggedVarMap
    dsimp only
    let f : (Σ _ : R, Fin q) → F := fun z =>
      weight z.1 * (Q z.1).lin z.2 * A z.2
    calc
      (∑ u : Fin T.card,
          (weight ((Finset.equivFin T).symm u).1.1 *
            (Q ((Finset.equivFin T).symm u).1.1).lin
              ((Finset.equivFin T).symm u).1.2) *
            A ((Finset.equivFin T).symm u).1.2) =
          ∑ u : Fin T.card, f ((Finset.equivFin T).symm u).1 := by
            rfl
      _ = ∑ z ∈ T, f z := hsum f
      _ = ∑ r, ∑ i ∈ support r,
          weight r * ((Q r).lin i * A i) := by
        change
          ∑ z ∈ (Finset.univ : Finset R).sigma support, f z =
            ∑ r, ∑ i ∈ support r,
              weight r * ((Q r).lin i * A i)
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [f]
        ring
  have hquad_tag :
      ∑ u, ∑ v, supportTaggedQuad support weight Q u v *
          (A (supportTaggedVarMap support u) * A (supportTaggedVarMap support v)) =
        ∑ r, ∑ i ∈ support r, ∑ j ∈ support r,
          weight r * ((Q r).quad i j * (A i * A j)) := by
    unfold supportTaggedQuad supportTaggedVarMap
    dsimp only
    have hsame (r : R) (i : Fin q) :
        (∑ v : Fin T.card,
          (if r = ((Finset.equivFin T).symm v).1.1 then
            weight r * (Q r).quad i ((Finset.equivFin T).symm v).1.2
          else 0) *
            (A i * A ((Finset.equivFin T).symm v).1.2)) =
          ∑ j ∈ support r,
            weight r * ((Q r).quad i j * (A i * A j)) := by
      let g : (Σ _ : R, Fin q) → F := fun z =>
        (if r = z.1 then weight r * (Q r).quad i z.2 else 0) *
          (A i * A z.2)
      calc
        (∑ v : Fin T.card,
          (if r = ((Finset.equivFin T).symm v).1.1 then
            weight r * (Q r).quad i ((Finset.equivFin T).symm v).1.2
          else 0) *
            (A i * A ((Finset.equivFin T).symm v).1.2)) =
            ∑ v : Fin T.card, g ((Finset.equivFin T).symm v).1 := by
              rfl
        _ = ∑ z ∈ T, g z := hsum g
        _ = ∑ j ∈ support r,
            weight r * ((Q r).quad i j * (A i * A j)) := by
          change
            ∑ z ∈ (Finset.univ : Finset R).sigma support, g z =
              ∑ j ∈ support r,
                weight r * ((Q r).quad i j * (A i * A j))
          rw [Finset.sum_sigma]
          rw [Finset.sum_eq_single r]
          · apply Finset.sum_congr rfl
            intro j hj
            dsimp [g]
            rw [ite_eq_left rfl]
            ring
          · intro b hb hbr
            have hbr' : r ≠ b := Ne.symm hbr
            simp [g, hbr']
          · intro hr
            exact (hr (Finset.mem_univ r)).elim
    let g : (Σ _ : R, Fin q) → F := fun z =>
      ∑ v : Fin T.card,
        (if z.1 = ((Finset.equivFin T).symm v).1.1 then
          weight z.1 * (Q z.1).quad z.2
            ((Finset.equivFin T).symm v).1.2
        else 0) *
          (A z.2 * A ((Finset.equivFin T).symm v).1.2)
    calc
      (∑ u : Fin T.card, ∑ v : Fin T.card,
          (if ((Finset.equivFin T).symm u).1.1 =
              ((Finset.equivFin T).symm v).1.1 then
            weight ((Finset.equivFin T).symm u).1.1 *
              (Q ((Finset.equivFin T).symm u).1.1).quad
                ((Finset.equivFin T).symm u).1.2
                ((Finset.equivFin T).symm v).1.2
          else 0) *
            (A ((Finset.equivFin T).symm u).1.2 *
              A ((Finset.equivFin T).symm v).1.2)) =
          ∑ u : Fin T.card, g ((Finset.equivFin T).symm u).1 := by
            rfl
      _ = ∑ z ∈ T, g z := hsum g
      _ = ∑ r, ∑ i ∈ support r, ∑ j ∈ support r,
          weight r * ((Q r).quad i j * (A i * A j)) := by
        change
          ∑ z ∈ (Finset.univ : Finset R).sigma support, g z =
            ∑ r, ∑ i ∈ support r, ∑ j ∈ support r,
              weight r * ((Q r).quad i j * (A i * A j))
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [g]
        exact hsame r i
  unfold FiniteQuadratic.eval
  rw [hlin_tag, hquad_tag]
  unfold supportTaggedCst
  calc
    (∑ r, weight r * (Q r).cst) +
          (∑ r, ∑ i ∈ support r,
            weight r * ((Q r).lin i * A i)) +
          (∑ r, ∑ i ∈ support r, ∑ j ∈ support r,
            weight r * ((Q r).quad i j * (A i * A j))) =
        ∑ r, (weight r * (Q r).cst +
          weight r * (∑ i : Fin q, (Q r).lin i * A i) +
          weight r * (∑ i : Fin q, ∑ j : Fin q,
            (Q r).quad i j * (A i * A j))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hlin_weighted :
          (∑ i ∈ support r, weight r * ((Q r).lin i * A i)) =
            weight r * ∑ i : Fin q, (Q r).lin i * A i := by
        rw [← Finset.mul_sum, ← hlin_restrict r]
      have hquad_weighted :
          (∑ i ∈ support r, ∑ j ∈ support r,
            weight r * ((Q r).quad i j * (A i * A j))) =
            weight r * ∑ i : Fin q, ∑ j : Fin q,
              (Q r).quad i j * (A i * A j) := by
        calc
          (∑ i ∈ support r, ∑ j ∈ support r,
              weight r * ((Q r).quad i j * (A i * A j))) =
              ∑ i ∈ support r, weight r * (∑ j ∈ support r,
                (Q r).quad i j * (A i * A j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
          _ = weight r * ∑ i ∈ support r, ∑ j ∈ support r,
              (Q r).quad i j * (A i * A j) := by
            rw [Finset.mul_sum]
          _ = weight r * ∑ i : Fin q, ∑ j : Fin q,
              (Q r).quad i j * (A i * A j) := by
            rw [hquad_restrict r]
      rw [hlin_weighted, hquad_weighted]
    _ = ∑ r, weight r * (Q r).eval A := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [FiniteQuadratic.eval]
      ring


/-- The `u`-th slot of the tagged carrier padded to width `K`: the `u`-th tagged
coordinate when `u` is below the tagged cardinality, and `none` (a coefficient-zero
padding slot) otherwise. -/

noncomputable def supportTaggedSlot {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (u : Fin K) :
    Option (Σ _ : R, Fin q) := by
  classical
  let T := supportTaggedFinset support
  exact if hu : u.val < T.card then
    some ((Finset.equivFin T).symm ⟨u.val, hu⟩)
  else none

/-- The global coordinate read by the `u`-th padded slot, in `Fin (q + 1)`.  Padding
slots read coordinate `0`; the extra coordinate makes this map total even when `q = 0`. -/
noncomputable def supportTaggedPaddedVarMap {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (u : Fin K) : Fin (q + 1) := by
  classical
  exact match supportTaggedSlot support u with
    | none => 0
    | some z => Fin.castLE (Nat.le_succ q) z.2

/-- Linear coefficient of the `u`-th padded slot: the tagged coefficient
`supportTaggedLin` on real slots and `0` on padding slots. -/
noncomputable def supportTaggedPaddedLin {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q) (u : Fin K) : F := by
  classical
  exact match supportTaggedSlot support u with
    | none => 0
    | some z => weight z.1 * (Q z.1).lin z.2

/-- Quadratic coefficient of a pair of padded slots: the tagged coefficient
`supportTaggedQuad` when both are real slots of the same residual, and `0` otherwise. -/
noncomputable def supportTaggedPaddedQuad {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q) (u v : Fin K) : F := by
  classical
  exact match supportTaggedSlot support u, supportTaggedSlot support v with
    | some z, some z' =>
        if z.1 = z'.1 then weight z.1 * (Q z.1).quad z.2 z'.2 else 0
    | _, _ => 0

theorem supportTaggedSlot_cast {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q))
    (h : (supportTaggedFinset support).card ≤ K)
    (u : Fin (supportTaggedFinset support).card) :
    supportTaggedSlot support (Fin.castLE h u) =
      some ((Finset.equivFin (supportTaggedFinset support)).symm u) := by
  simp [supportTaggedSlot, u.isLt]

theorem supportTaggedSumFinPad
    {M : Type} [AddCommMonoid M] {t K : ℕ}
    (h : t ≤ K) (f : Fin K → M)
    (hzero : ∀ i : Fin K, t ≤ i.val → f i = 0) :
    ∑ i : Fin K, f i = ∑ i : Fin t, f (Fin.castLE h i) := by
  rw [Finset.sum_fin_eq_sum_range]
  calc
    (∑ x ∈ Finset.range K, if hx : x < K then f ⟨x, hx⟩ else 0) =
        ∑ x ∈ Finset.range t, if hx : x < K then f ⟨x, hx⟩ else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr h)
      intro x hxK hxT
      have hxK' : x < K := Finset.mem_range.mp hxK
      have hxT' : ¬ x < t := by
        intro hxt
        exact hxT (Finset.mem_range.mpr hxt)
      have htx : t ≤ x := Nat.le_of_not_gt hxT'
      simp only [hxK']
      exact hzero ⟨x, hxK'⟩ htx
    _ = ∑ i : Fin t, f (Fin.castLE h i) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro x hx
      have hxt : x < t := Finset.mem_range.mp hx
      have hxK : x < K := lt_of_lt_of_le hxt h
      have hfin : (⟨x, hxK⟩ : Fin K) = Fin.castLE h ⟨x, hxt⟩ := by
        apply Fin.ext
        rfl
      rw [dite_eq_left hxK, dite_eq_left hxt, hfin]

omit [Fintype F] [DecidableEq F] in
theorem supportTaggedPaddedLin_sum
    {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (h : (supportTaggedFinset support).card ≤ K)
    (B : Fin (q + 1) → F) :
    ∑ u : Fin K, supportTaggedPaddedLin support weight Q u *
        B (supportTaggedPaddedVarMap support u) =
      ∑ u : Fin (supportTaggedFinset support).card,
        supportTaggedLin support weight Q u *
          B (Fin.castLE (Nat.le_succ q) (supportTaggedVarMap support u)) := by
  have hpad :
      ∀ u : Fin K, (supportTaggedFinset support).card ≤ u.val →
        supportTaggedPaddedLin support weight Q u *
          B (supportTaggedPaddedVarMap support u) = 0 := by
    intro u hu
    have hu' : ¬ u.val < (supportTaggedFinset support).card :=
      Nat.not_lt.mpr hu
    simp [supportTaggedPaddedLin, supportTaggedPaddedVarMap,
      supportTaggedSlot, hu']
  calc
    (∑ u : Fin K, supportTaggedPaddedLin support weight Q u *
        B (supportTaggedPaddedVarMap support u)) =
        ∑ u : Fin (supportTaggedFinset support).card,
          supportTaggedPaddedLin support weight Q (Fin.castLE h u) *
            B (supportTaggedPaddedVarMap support (Fin.castLE h u)) :=
      supportTaggedSumFinPad h _ hpad
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      unfold supportTaggedPaddedLin supportTaggedPaddedVarMap
      rw [supportTaggedSlot_cast support h u]
      simp [supportTaggedLin, supportTaggedVarMap]

omit [Fintype F] [DecidableEq F] in
theorem supportTaggedPaddedQuad_sum
    {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (h : (supportTaggedFinset support).card ≤ K)
    (B : Fin (q + 1) → F) :
    ∑ u : Fin K, ∑ v : Fin K,
        supportTaggedPaddedQuad support weight Q u v *
          (B (supportTaggedPaddedVarMap support u) *
            B (supportTaggedPaddedVarMap support v)) =
      ∑ u : Fin (supportTaggedFinset support).card,
        ∑ v : Fin (supportTaggedFinset support).card,
          supportTaggedQuad support weight Q u v *
            (B (Fin.castLE (Nat.le_succ q) (supportTaggedVarMap support u)) *
              B (Fin.castLE (Nat.le_succ q) (supportTaggedVarMap support v))) := by
  have hpadOuter :
      ∀ u : Fin K, (supportTaggedFinset support).card ≤ u.val →
        (∑ v : Fin K, supportTaggedPaddedQuad support weight Q u v *
          (B (supportTaggedPaddedVarMap support u) *
            B (supportTaggedPaddedVarMap support v))) = 0 := by
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    have hu' : ¬ u.val < (supportTaggedFinset support).card :=
      Nat.not_lt.mpr hu
    simp [supportTaggedPaddedQuad, supportTaggedSlot, hu']
  have hpadInner :
      ∀ u v : Fin K, (supportTaggedFinset support).card ≤ v.val →
        supportTaggedPaddedQuad support weight Q u v *
          (B (supportTaggedPaddedVarMap support u) *
            B (supportTaggedPaddedVarMap support v)) = 0 := by
    intro u v hv
    have hv' : ¬ v.val < (supportTaggedFinset support).card :=
      Nat.not_lt.mpr hv
    simp [supportTaggedPaddedQuad, supportTaggedSlot, hv']
  calc
    (∑ u : Fin K, ∑ v : Fin K,
        supportTaggedPaddedQuad support weight Q u v *
          (B (supportTaggedPaddedVarMap support u) *
            B (supportTaggedPaddedVarMap support v))) =
      ∑ u : Fin (supportTaggedFinset support).card,
        (∑ v : Fin K, supportTaggedPaddedQuad support weight Q (Fin.castLE h u) v *
          (B (supportTaggedPaddedVarMap support (Fin.castLE h u)) *
            B (supportTaggedPaddedVarMap support v))) := by
          exact supportTaggedSumFinPad h _ hpadOuter
    _ = ∑ u : Fin (supportTaggedFinset support).card,
        ∑ v : Fin (supportTaggedFinset support).card,
          supportTaggedPaddedQuad support weight Q (Fin.castLE h u) (Fin.castLE h v) *
            (B (supportTaggedPaddedVarMap support (Fin.castLE h u)) *
              B (supportTaggedPaddedVarMap support (Fin.castLE h v))) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact supportTaggedSumFinPad h _
        (fun v hv => hpadInner (Fin.castLE h u) v hv)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      unfold supportTaggedPaddedQuad supportTaggedPaddedVarMap
      rw [supportTaggedSlot_cast support h u, supportTaggedSlot_cast support h v]
      simp [supportTaggedQuad, supportTaggedVarMap]

omit [Fintype F] [DecidableEq F] in
theorem supportTaggedPaddedQuadratic_eval_eq
    {R : Type} [Fintype R] {q K : ℕ}
    (support : R → Finset (Fin q)) (weight : R → F)
    (Q : R → FiniteQuadratic (F := F) q)
    (hlin : ∀ r i, i ∉ support r → (Q r).lin i = 0)
    (hquad : ∀ r i j, i ∉ support r ∨ j ∉ support r →
      (Q r).quad i j = 0)
    (h : (supportTaggedFinset support).card ≤ K)
    (B : Fin (q + 1) → F) :
    ∑ r, weight r * (Q r).cst +
        ∑ u : Fin K, supportTaggedPaddedLin support weight Q u *
        B (supportTaggedPaddedVarMap support u) +
        ∑ u : Fin K, ∑ v : Fin K,
          supportTaggedPaddedQuad support weight Q u v *
            (B (supportTaggedPaddedVarMap support u) *
              B (supportTaggedPaddedVarMap support v)) =
      ∑ r, weight r * (Q r).eval
        (fun i => B (Fin.castLE (Nat.le_succ q) i)) := by
  rw [supportTaggedPaddedLin_sum support weight Q h B,
    supportTaggedPaddedQuad_sum support weight Q h B]
  exact supportTaggedQuadratic_eval_eq support weight Q hlin hquad
    (fun i => B (Fin.castLE (Nat.le_succ q) i))

/-! ### Quadratic form of the plugged product-check residual -/

/-- The finite quadratic form obtained by substituting reader evaluator forms
into one plugged product-check equation.  The linear arithmetized terms remain
linear; only the product-test term creates products of evaluator forms. -/
noncomputable def pluggedQuadratic
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var)
    (ω : data.Rand) :
    FiniteQuadratic (F := F) S.card := by
  let e := data.eqOf ω
  let qlin : Fin Ψ.queryArity → FiniteQuadratic (F := F) S.card := fun v =>
    FiniteQuadratic.smul (e.2.2.1 * Ψ.lin e.1 v)
      (FiniteQuadratic.linear S
        (data.R.evaluators ω
          ((productCheckQueryFinEquiv Ψ.queryArity) (ProductCheckQuery.var v))))
  let qquad : Fin Ψ.queryArity → Fin Ψ.queryArity →
      FiniteQuadratic (F := F) S.card := fun u v =>
    FiniteQuadratic.smul (e.2.2.1 * Ψ.quad e.1 u v)
      (FiniteQuadratic.linear S
        (data.R.evaluators ω
          ((productCheckQueryFinEquiv Ψ.queryArity) (ProductCheckQuery.quad u v))))
  let qtest : FiniteQuadratic (F := F) S.card :=
    FiniteQuadratic.smul e.2.2.2
      (FiniteQuadratic.sub
        (FiniteQuadratic.product S
          (data.R.evaluators ω
            ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testLeft))
          (data.R.evaluators ω
            ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testRight)))
        (FiniteQuadratic.linear S
          (data.R.evaluators ω
          ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testPair))))
  exact
    FiniteQuadratic.add
      (FiniteQuadratic.add
        (FiniteQuadratic.add
          (FiniteQuadratic.const (e.2.2.1 * Ψ.cst e.1) S.card)
          (FiniteQuadratic.sum qlin))
        (FiniteQuadratic.sum (fun u => FiniteQuadratic.sum (qquad u))))
      qtest

/-- The plugged residual only reads the local reader support: its linear coefficient
vanishes at every coordinate outside `data.R.localReaderSupport ω`.  This and the
quadratic analogue below are the support-zero hypotheses of the tagged coefficient
reindex. -/

theorem pluggedQuadratic_lin_zero_of_not_mem_localReaderSupport
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (ω : data.Rand)
    (i : Fin S.card)
    (hv : ((Finset.equivFin S).symm i).1 ∉ data.R.localReaderSupport ω) :
    (pluggedQuadratic data S ω).lin i = 0 := by
  have hev (q : ProductCheckQuery Ψ.queryArity) :
      finiteSupportCoeff S
          (data.R.evaluators ω ((productCheckQueryFinEquiv Ψ.queryArity) q)) i = 0 := by
    have hnot :
        ((Finset.equivFin S).symm i).1 ∉
          (data.R.evaluators ω
            ((productCheckQueryFinEquiv Ψ.queryArity) q)).support := by
      intro hi
      exact hv (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨
          (productCheckQueryFinEquiv Ψ.queryArity) q,
          Finset.mem_univ _, hi⟩))
    exact finiteSupportCoeff_eq_zero_of_not_mem_support S _ i hnot
  unfold pluggedQuadratic
  dsimp
  simp [FiniteQuadratic.add, FiniteQuadratic.sum, FiniteQuadratic.smul,
    FiniteQuadratic.linear, FiniteQuadratic.product, FiniteQuadratic.sub,
    FiniteQuadratic.const, FiniteQuadratic.neg, hev]

/-- The quadratic coefficients of the plugged residual vanish whenever one of the two
coordinates lies outside the local reader support. -/
theorem pluggedQuadratic_quad_zero_of_not_mem_localReaderSupport
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (ω : data.Rand)
    (i j : Fin S.card)
    (hv : ((Finset.equivFin S).symm i).1 ∉ data.R.localReaderSupport ω ∨
      ((Finset.equivFin S).symm j).1 ∉ data.R.localReaderSupport ω) :
    (pluggedQuadratic data S ω).quad i j = 0 := by
  have hev (q : ProductCheckQuery Ψ.queryArity) (u : Fin S.card)
      (hu : ((Finset.equivFin S).symm u).1 ∉ data.R.localReaderSupport ω) :
      finiteSupportCoeff S
          (data.R.evaluators ω ((productCheckQueryFinEquiv Ψ.queryArity) q)) u = 0 := by
    have hnot :
        ((Finset.equivFin S).symm u).1 ∉
          (data.R.evaluators ω
            ((productCheckQueryFinEquiv Ψ.queryArity) q)).support := by
      intro hi
      exact hu (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨
          (productCheckQueryFinEquiv Ψ.queryArity) q,
          Finset.mem_univ _, hi⟩))
    exact finiteSupportCoeff_eq_zero_of_not_mem_support S _ u hnot
  rcases hv with hvi | hvj
  · have hevi := hev (ProductCheckQuery.testLeft) i hvi
    unfold pluggedQuadratic
    dsimp
    simp [FiniteQuadratic.add, FiniteQuadratic.sum, FiniteQuadratic.smul,
      FiniteQuadratic.linear, FiniteQuadratic.product, FiniteQuadratic.sub,
      FiniteQuadratic.const, FiniteQuadratic.neg, hevi]
  · have hevj := hev (ProductCheckQuery.testRight) j hvj
    unfold pluggedQuadratic
    dsimp
    simp [FiniteQuadratic.add, FiniteQuadratic.sum, FiniteQuadratic.smul,
      FiniteQuadratic.linear, FiniteQuadratic.product, FiniteQuadratic.sub,
      FiniteQuadratic.const, FiniteQuadratic.neg, hevj]

/-- The plugged quadratic form evaluates to the exact canonical plugged
product-check residual. -/
theorem pluggedQuadratic_eval_eq
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var)
    (ω : data.Rand) (A : data.R.Var → F)
    (hS : ∀ i : Fin (productCheckQueryArity Ψ.queryArity),
      (data.R.evaluators ω i).support ⊆ S) :
    FiniteQuadratic.eval (pluggedQuadratic data S ω)
        (finiteSupportAssignment S A) =
      prodCheckPluggedEvalFin Ψ (data.eqOf ω)
        (fun i => data.R.evaluator ω A i) := by
  have hquery : ∀ i : Fin (productCheckQueryArity Ψ.queryArity),
      FiniteQuadratic.eval
          (FiniteQuadratic.linear S (data.R.evaluators ω i))
          (finiteSupportAssignment S A) =
        data.R.evaluator ω A i := by
    intro i
    exact FiniteQuadratic.eval_linear S (data.R.evaluators ω i) A (hS i)
  have hprod :
      FiniteQuadratic.eval
          (FiniteQuadratic.product S
            (data.R.evaluators ω
              ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testLeft))
            (data.R.evaluators ω
              ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testRight)))
          (finiteSupportAssignment S A) =
        data.R.evaluator ω A
            ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testLeft) *
          data.R.evaluator ω A
            ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testRight) := by
    exact FiniteQuadratic.eval_product S
      (data.R.evaluators ω
        ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testLeft))
      (data.R.evaluators ω
        ((productCheckQueryFinEquiv Ψ.queryArity) ProductCheckQuery.testRight)) A
      (hS _) (hS _)
  unfold pluggedQuadratic
  dsimp
  rw [FiniteQuadratic.eval_add, FiniteQuadratic.eval_add,
    FiniteQuadratic.eval_add]
  rw [FiniteQuadratic.eval_const]
  simp_rw [FiniteQuadratic.eval_sum, FiniteQuadratic.eval_smul, hquery]
  rw [FiniteQuadratic.eval_sub, hprod, hquery]
  simp [prodCheckPluggedEvalFin, prodCheckPluggedEval, ← Finset.mul_sum,
    mul_add, mul_assoc]

/-! ### Residual-indexed quadratic source forms -/

/-- The quadratic form for one residual of one amplified conjunction.  The
plugged residual is quadratic in the finite reader coordinates; a padded local
test remains linear. -/
noncomputable def concreteResidualQuadratic
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ConjIdx)
    (ir : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx) :
    FiniteQuadratic (F := F) S.card :=
  match ir.2 with
  | none => pluggedQuadratic data S (e ir.1)
  | some j =>
      FiniteQuadratic.linear S
        ((data.R.localTests (e ir.1)).getD j.1 (LinearForm.constForm 0))

/-- The finite support of a residual: the canonical-coordinate image of the variables
read by the local reader of its tuple coordinate. -/

noncomputable def concreteResidualFiniteSupport
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx) :
    (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx →
      Finset (Fin S.card) :=
  fun ir => finiteSupportIndexSet S
    (data.R.localReaderSupport (e.1 ir.1))

/-- The linear coefficients of a residual quadratic form vanish outside its finite
support `concreteResidualFiniteSupport`.  This and the quadratic analogue are the support
hypotheses of the tagged coefficient reindex. -/

theorem concreteResidualQuadratic_lin_zero_of_not_mem_support
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx)
    (ir : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx)
    (i : Fin S.card)
    (hi : i ∉ concreteResidualFiniteSupport data S N hN e ir) :
    (concreteResidualQuadratic data S N hN e.1 ir).lin i = 0 := by
  have hi' : i ∉ finiteSupportIndexSet S
      (data.R.localReaderSupport (e.1 ir.1)) := by
    simpa [concreteResidualFiniteSupport] using hi
  have hv : ((Finset.equivFin S).symm i).1 ∉
      data.R.localReaderSupport (e.1 ir.1) := by
    intro hv
    exact hi' ((finiteSupportIndexSet_mem_iff S
      (data.R.localReaderSupport (e.1 ir.1)) i).2 hv)
  rcases ir with ⟨r, rres⟩
  cases rres with
  | none =>
      exact pluggedQuadratic_lin_zero_of_not_mem_localReaderSupport
        data S (e.1 r) i hv
  | some j =>
      by_cases hj : j.1 < (data.R.localTests (e.1 r)).length
      · have hmem := List.getElem_mem hj
        have hnot : ((Finset.equivFin S).symm i).1 ∉
            (data.R.localTests (e.1 r))[j.1].support := by
          intro hL
          apply hv
          exact Finset.mem_union_left _
            (LinearForm.mem_listSupport_of_mem hmem hL)
        change finiteSupportCoeff S
          ((data.R.localTests (e.1 r)).getD j.1
            (LinearForm.constForm 0)) i = 0
        rw [List.getD_eq_getElem (data.R.localTests (e.1 r))
          (LinearForm.constForm 0) hj]
        exact finiteSupportCoeff_eq_zero_of_not_mem_support S _ i hnot
      · have hnot : ((Finset.equivFin S).symm i).1 ∉
            (LinearForm.constForm (F := F) (Var := data.R.Var) 0).support := by
          simp [LinearForm.constForm]
        change finiteSupportCoeff S
          ((data.R.localTests (e.1 r)).getD j.1
            (LinearForm.constForm 0)) i = 0
        rw [List.getD_eq_default (data.R.localTests (e.1 r))
          (LinearForm.constForm 0) (Nat.le_of_not_gt hj)]
        exact finiteSupportCoeff_eq_zero_of_not_mem_support S _ i hnot

/-- The quadratic coefficients of a residual quadratic form vanish whenever one of the
two coordinates lies outside its finite support. -/
theorem concreteResidualQuadratic_quad_zero_of_not_mem_support
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx)
    (ir : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx)
    (i j : Fin S.card)
    (hij : i ∉ concreteResidualFiniteSupport data S N hN e ir ∨
      j ∉ concreteResidualFiniteSupport data S N hN e ir) :
    (concreteResidualQuadratic data S N hN e.1 ir).quad i j = 0 := by
  rcases hij with hi | hj
  · have hi' : i ∉ finiteSupportIndexSet S
        (data.R.localReaderSupport (e.1 ir.1)) := by
      simpa [concreteResidualFiniteSupport] using hi
    have hv : ((Finset.equivFin S).symm i).1 ∉
        data.R.localReaderSupport (e.1 ir.1) := by
      intro hv
      exact hi' ((finiteSupportIndexSet_mem_iff S
        (data.R.localReaderSupport (e.1 ir.1)) i).2 hv)
    rcases ir with ⟨r, rres⟩
    cases rres with
    | none =>
        exact pluggedQuadratic_quad_zero_of_not_mem_localReaderSupport
          data S (e.1 r) i j (Or.inl hv)
    | some _ =>
        simp [concreteResidualQuadratic, FiniteQuadratic.linear]
  · have hj' : j ∉ finiteSupportIndexSet S
        (data.R.localReaderSupport (e.1 ir.1)) := by
      simpa [concreteResidualFiniteSupport] using hj
    have hv : ((Finset.equivFin S).symm j).1 ∉
        data.R.localReaderSupport (e.1 ir.1) := by
      intro hv
      exact hj' ((finiteSupportIndexSet_mem_iff S
        (data.R.localReaderSupport (e.1 ir.1)) j).2 hv)
    rcases ir with ⟨r, rres⟩
    cases rres with
    | none =>
        exact pluggedQuadratic_quad_zero_of_not_mem_localReaderSupport
          data S (e.1 r) i j (Or.inr hv)
    | some _ =>
        simp [concreteResidualQuadratic, FiniteQuadratic.linear]

/-- Evaluating the residual quadratic form gives exactly the corresponding
residual equation of the amplified conjunction system. -/
theorem concreteResidualQuadratic_eval_eq
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ConjIdx)
    (ir : (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx)
    (A : data.R.Var → F)
    (hS_eval : ∀ i : Fin (productCheckQueryArity Ψ.queryArity),
      (data.R.evaluators (e ir.1) i).support ⊆ S)
    (hS_local : ∀ L, L ∈ data.R.localTests (e ir.1) → L.support ⊆ S) :
    FiniteQuadratic.eval (concreteResidualQuadratic data S N hN e ir)
        (finiteSupportAssignment S A) =
      RestrictedConjunctionSystem.evalResidual
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN)
        e ir (fun x => Empty.elim x) A := by
  rcases ir with ⟨i, r⟩
  cases r with
  | none =>
      exact pluggedQuadratic_eval_eq data S (e i) A hS_eval
  | some j =>
      by_cases hj : j.1 < (data.R.localTests (e i)).length
      · have hL := hS_local _ (List.getElem_mem hj)
        have hget :
            (data.R.localTests (e i)).getD j.1 (LinearForm.constForm (F := F) 0) =
              (data.R.localTests (e i))[j.1] :=
          List.getD_eq_getElem (data.R.localTests (e i))
            (LinearForm.constForm (F := F) 0) hj
        have hL' :
            ((data.R.localTests (e i)).getD j.1
              (LinearForm.constForm (F := F) 0)).support ⊆ S := by
          rw [hget]
          exact hL
        simpa [concreteResidualQuadratic, ampConjunctionSystem,
          concreteClaim34ConjunctionSystem,
          hget] using
          (FiniteQuadratic.eval_linear S
            ((data.R.localTests (e i)).getD j.1
              (LinearForm.constForm (F := F) 0)) A hL')
      · have hconst :
            (LinearForm.constForm (F := F) (Var := data.R.Var) 0).support ⊆ S := by
          simp [LinearForm.constForm]
        have heval := FiniteQuadratic.eval_linear S
          (LinearForm.constForm (F := F) (Var := data.R.Var) 0) A hconst
        have hget :
            (data.R.localTests (e i)).getD j.1
                (LinearForm.constForm (F := F) 0) =
              LinearForm.constForm (F := F) 0 :=
          List.getD_eq_default (data.R.localTests (e i))
            (LinearForm.constForm (F := F) 0) (Nat.le_of_not_gt hj)
        simp only [concreteResidualQuadratic]
        change
          FiniteQuadratic.eval
              (FiniteQuadratic.linear S
                ((data.R.localTests (e i)).getD j.1
                  (LinearForm.constForm (F := F) 0)))
              (finiteSupportAssignment S A) =
            ((data.R.localTests (e i)).getD j.1
              (LinearForm.constForm (F := F) 0)).eval A
        rw [hget]
        simpa only [LinearForm.constForm_eval] using heval

/-! ### Full-coefficient quadratic source form -/

/-- The finite quadratic form for one equation of the full-coefficient
replacement.  Its coefficient vector is summed over the complete residual index
of the amplified conjunction, so the residual coordinate is not discarded. -/
noncomputable def concreteFullCoeffQuadratic
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx) :
    FiniteQuadratic (F := F) S.card :=
  FiniteQuadratic.sum (fun ir =>
    FiniteQuadratic.smul (e.2 ir)
      (concreteResidualQuadratic data S N hN e.1 ir))

/-- The full-coefficient quadratic form evaluates to the corresponding linear
combination of the amplified residual equations. -/
theorem concreteFullCoeffQuadratic_eval_eq
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx)
    (A : data.R.Var → F)
    (hS_eval : ∀ (ω : data.Rand) (i : Fin (productCheckQueryArity Ψ.queryArity)),
      (data.R.evaluators ω i).support ⊆ S)
    (hS_local : ∀ (ω : data.Rand) (L : LinearForm F data.R.Var),
      L ∈ data.R.localTests ω → L.support ⊆ S) :
    FiniteQuadratic.eval (concreteFullCoeffQuadratic data S N hN e)
        (finiteSupportAssignment S A) =
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
        (fun x : Empty => Empty.elim x) A := by
  have hres : ∀ ir :
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx,
      FiniteQuadratic.eval
          (concreteResidualQuadratic data S N hN e.1 ir)
          (finiteSupportAssignment S A) =
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN).evalResidual e.1 ir
            (fun x : Empty => Empty.elim x) A := by
    intro ir
    exact concreteResidualQuadratic_eval_eq data S N hN e.1 ir A
      (fun i => hS_eval (e.1 ir.1) i)
      (fun L hL => hS_local (e.1 ir.1) L hL)
  unfold concreteFullCoeffQuadratic
  rw [FiniteQuadratic.eval_sum]
  simp_rw [FiniteQuadratic.eval_smul, hres]
  rfl

/-! ### Dependency accounting for the residual full-coefficient system -/

/-- The residual full-coefficient system retains the shared reader variables,
but each generated equation reads only the residuals of its `N` tuple
coordinates. Consequently its core dependency is bounded by the tuple length,
the padded local-test width, and the local reader access bound. -/
theorem concreteFullCoeffSystem_coreDep_le
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx) :
    (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).coreDep e ≤
      (N * (data.localTestCountBound + 1)) *
        ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
          data.localReadSupportBound) := by
  change ∑ r : Fin N × Option (Fin data.localTestCountBound),
      (data.R.localReaderSupport (e.1 r.1)).card ≤
    (N * (data.localTestCountBound + 1)) *
      ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
        data.localReadSupportBound)
  have hB : ∀ ω : data.Rand,
      (data.R.localReaderSupport ω).card ≤
        (data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
          data.localReadSupportBound :=
    fun ω => data.localReaderSupport_card_le ω
  calc
    ∑ r : Fin N × Option (Fin data.localTestCountBound),
        (data.R.localReaderSupport (e.1 r.1)).card
        ≤ ∑ _r : Fin N × Option (Fin data.localTestCountBound),
          ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
            data.localReadSupportBound) := by
      exact Finset.sum_le_sum (fun r _hr => hB (e.1 r.1))
    _ = (N * (data.localTestCountBound + 1)) *
        ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
          data.localReadSupportBound) := by
      simp [Fintype.card_prod, Fintype.card_fin]

/-! ### The sparse `ProductCheckInput` of uniform query width -/

/-- The local query width of the sparse input: the paper's uniform bound
`N · (b + 1) · ((b + a) · s)` on one full-coefficient equation's tagged residual support,
where `b` bounds the local-test count, `a = productCheckQueryArity Ψ.queryArity` and `s` the
local read-support bound.  It is independent of the global reader support cardinality. -/

def concreteClaim34SparseQueryArity
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ) (N : ℕ) : ℕ :=
  (N * (data.localTestCountBound + 1)) *
    ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
      data.localReadSupportBound)

/-- The residual supports `concreteResidualFiniteSupport` used for one equation of the
sparse input. -/
noncomputable def concreteClaim34SparseSupport
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx) :
    (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx →
      Finset (Fin S.card) :=
  fun ir => concreteResidualFiniteSupport data S N hN e ir

theorem concreteClaim34SparseSupport_card_le
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (S : Finset data.R.Var) (N : ℕ) (hN : 0 < N)
    (e : (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).EqIdx) :
    (supportTaggedFinset
      (concreteClaim34SparseSupport data S N hN e)).card ≤
      concreteClaim34SparseQueryArity data N := by
  unfold supportTaggedFinset concreteClaim34SparseSupport
  rw [Finset.card_sigma]
  calc
    (∑ ir : (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx,
        (finiteSupportIndexSet S
          (data.R.localReaderSupport (e.1 ir.1))).card) ≤
        ∑ ir : (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx,
          (data.R.localReaderSupport (e.1 ir.1)).card := by
      exact Finset.sum_le_sum (fun ir _hir =>
        finiteSupportIndexSet_card_le S
          (data.R.localReaderSupport (e.1 ir.1)))
    _ = (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).coreDep e := by
      rfl
    _ ≤ concreteClaim34SparseQueryArity data N := by
      exact concreteFullCoeffSystem_coreDep_le data N hN e

/-- The full-coefficient residual system as a sparse quadratic `ProductCheckInput`.
It has one global coordinate for every reader-support coordinate and one extra coordinate
for padding.  Equation-local slots are tagged residual coordinates, padded with zero
coefficients to the uniform width `concreteClaim34SparseQueryArity`. -/

noncomputable def concreteClaim34SparseProductCheckInput
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m) :
    ProductCheckInput F ((allReaderSupport data.R).card + 1) where
  EqIn := (RestrictedConjunctionSystem.fullCoeffSystem
    (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN)).EqIdx
  queryArity := concreteClaim34SparseQueryArity data N
  d := m
  xPt := C.variablePoint
  xI := C.unitPoint
  varMap := fun e u =>
    supportTaggedPaddedVarMap
      (concreteClaim34SparseSupport data (allReaderSupport data.R) N hN e)
      u
  cst := fun e =>
    supportTaggedCst
      (fun ir => e.2 ir)
      (fun ir => concreteResidualQuadratic data (allReaderSupport data.R) N hN e.1 ir)
  lin := fun e =>
    supportTaggedPaddedLin
      (concreteClaim34SparseSupport data (allReaderSupport data.R) N hN e)
      (fun ir => e.2 ir)
      (fun ir => concreteResidualQuadratic data (allReaderSupport data.R) N hN e.1 ir)
  quad := fun e =>
    supportTaggedPaddedQuad
      (concreteClaim34SparseSupport data (allReaderSupport data.R) N hN e)
      (fun ir => e.2 ir)
      (fun ir => concreteResidualQuadratic data (allReaderSupport data.R) N hN e.1 ir)

instance concreteClaim34SparseProductCheckInput_eqInFintype
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m) :
    Fintype (concreteClaim34SparseProductCheckInput data N hN C).EqIn := by
  unfold concreteClaim34SparseProductCheckInput
  infer_instance

instance concreteClaim34SparseProductCheckInput_eqInNonempty
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m) :
    Nonempty (concreteClaim34SparseProductCheckInput data N hN C).EqIn := by
  unfold concreteClaim34SparseProductCheckInput
  infer_instance

/-- The sparse input has the same raw equation values as the
full-coefficient residual system.  This is the finite-support form
of the tagged quadratic identity. -/

theorem concreteClaim34SparseProductCheckInput_rawEval_eq_fullCoeffSystem_eval
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m)
    (e : (concreteClaim34SparseProductCheckInput data N hN C).EqIn)
    (B : Fin ((allReaderSupport data.R).card + 1) → F) :
    (concreteClaim34SparseProductCheckInput data N hN C).rawEval e B =
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
        (fun x : Empty => Empty.elim x)
        (finiteSupportExtension (Var := data.R.Var)
          (allReaderSupport data.R)
          (fun i => B (Fin.castLE (Nat.le_succ (allReaderSupport data.R).card) i))) := by
  let S : Finset data.R.Var := allReaderSupport data.R
  let A : Fin S.card → F :=
    fun i => B (Fin.castLE (Nat.le_succ S.card) i)
  have hS_eval : ∀ (ω : data.Rand)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
      (data.R.evaluators ω i).support ⊆ S := by
    intro ω i
    exact evaluator_support_subset_allReaderSupport data.R ω i
  have hS_local : ∀ (ω : data.Rand) (L : LinearForm F data.R.Var),
      L ∈ data.R.localTests ω → L.support ⊆ S := by
    intro ω L hL
    exact localTest_support_subset_allReaderSupport data.R ω hL
  have hlin : ∀ ir :
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx,
      ∀ i : Fin S.card,
        i ∉ concreteClaim34SparseSupport data S N hN e ir →
          (concreteResidualQuadratic data S N hN e.1 ir).lin i = 0 := by
    intro ir i hi
    apply concreteResidualQuadratic_lin_zero_of_not_mem_support
      data S N hN e ir i
    simpa [concreteClaim34SparseSupport] using hi
  have hquad : ∀ ir :
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN).ResidualIdx,
      ∀ i j : Fin S.card,
        i ∉ concreteClaim34SparseSupport data S N hN e ir ∨
          j ∉ concreteClaim34SparseSupport data S N hN e ir →
          (concreteResidualQuadratic data S N hN e.1 ir).quad i j = 0 := by
    intro ir i j hij
    apply concreteResidualQuadratic_quad_zero_of_not_mem_support
      data S N hN e ir i j
    simpa [concreteClaim34SparseSupport] using hij
  have htag := supportTaggedPaddedQuadratic_eval_eq
    (concreteClaim34SparseSupport data S N hN e)
    (fun ir => e.2 ir)
    (fun ir => concreteResidualQuadratic data S N hN e.1 ir)
    hlin hquad
    (concreteClaim34SparseSupport_card_le data S N hN e) B
  have hfull := concreteFullCoeffQuadratic_eval_eq data S N hN e
    (finiteSupportExtension (Var := data.R.Var) S A) hS_eval hS_local
  have hsum :
      (∑ ir, e.2 ir *
        (concreteResidualQuadratic data S N hN e.1 ir).eval A) =
        FiniteQuadratic.eval
          (concreteFullCoeffQuadratic data S N hN e) A := by
    symm
    unfold concreteFullCoeffQuadratic
    rw [FiniteQuadratic.eval_sum]
    simp_rw [FiniteQuadratic.eval_smul]
  have hfull' :
      FiniteQuadratic.eval
          (concreteFullCoeffQuadratic data S N hN e) A =
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
          (fun x : Empty => Empty.elim x)
          (finiteSupportExtension (Var := data.R.Var) S A) := by
    simpa only [finiteSupportAssignment_extension] using hfull
  change
    supportTaggedCst (fun ir => e.2 ir)
        (fun ir => concreteResidualQuadratic data S N hN e.1 ir) +
        ∑ u, supportTaggedPaddedLin
          (concreteClaim34SparseSupport data S N hN e)
          (fun ir => e.2 ir)
          (fun ir => concreteResidualQuadratic data S N hN e.1 ir) u *
            B (supportTaggedPaddedVarMap
              (concreteClaim34SparseSupport data S N hN e) u) +
        ∑ u, ∑ v, supportTaggedPaddedQuad
          (concreteClaim34SparseSupport data S N hN e)
          (fun ir => e.2 ir)
          (fun ir => concreteResidualQuadratic data S N hN e.1 ir) u v *
            (B (supportTaggedPaddedVarMap
                (concreteClaim34SparseSupport data S N hN e) u) *
              B (supportTaggedPaddedVarMap
                (concreteClaim34SparseSupport data S N hN e) v)) = _
  calc
    _ = ∑ ir, e.2 ir *
        (concreteResidualQuadratic data S N hN e.1 ir).eval A := htag
    _ = FiniteQuadratic.eval
        (concreteFullCoeffQuadratic data S N hN e) A := hsum
    _ = _ := hfull'

/-! ### Soundness and completeness of the sparse input -/

/-- Extend a sparse product-check assignment to the full reader-variable
assignment.  The extra global coordinate is the padding coordinate and is
ignored by the extension. -/
def concreteClaim34SparseProductCheckInput.toFullCoeffAssignment
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m)
    (a : (prodCheckInputSystem
      (concreteClaim34SparseProductCheckInput data N hN C)).Assignment) :
    (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).Assignment :=
  { active := fun x => Empty.elim x
    core := finiteSupportExtension (Var := data.R.Var)
      (allReaderSupport data.R)
      (fun i => a.core (Fin.castLE
        (Nat.le_succ (allReaderSupport data.R).card) i)) }

/-- The sparse finite-support relabeling preserves the complete satisfied
fraction.  The dummy global coordinate never occurs in a tagged coefficient,
so the raw-equation identity gives an equation-by-equation predicate
equivalence before the average is taken. -/
theorem concreteClaim34SparseProductCheckInput_satFrac_eq_fullCoeffSystem_satFrac
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m)
    (a : (prodCheckInputSystem
      (concreteClaim34SparseProductCheckInput data N hN C)).Assignment) :
    a.satFrac =
      (concreteClaim34SparseProductCheckInput.toFullCoeffAssignment
        data N hN C a).satFrac := by
  classical
  unfold concreteClaim34SparseProductCheckInput.toFullCoeffAssignment
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (prodCheckInputSystem
        (concreteClaim34SparseProductCheckInput data N hN C)).EqIdx ≠ 0)]
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).EqIdx ≠ 0)]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  change
    (concreteClaim34SparseProductCheckInput data N hN C).rawEval e a.core = 0 ↔
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
        (fun x : Empty => Empty.elim x)
        (finiteSupportExtension (Var := data.R.Var)
          (allReaderSupport data.R)
          (fun i => a.core (Fin.castLE
            (Nat.le_succ (allReaderSupport data.R).card) i))) = 0
  rw [concreteClaim34SparseProductCheckInput_rawEval_eq_fullCoeffSystem_eval
    data N hN C e a.core]

/-- The sparse finite-support input inherits the `2 / |F|` soundness bound
from the full-coefficient residual system. -/
theorem concreteClaim34SparseProductCheckInput_soundness_of_baseline
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) (hNα : 1 ≤ (N : ℝ) * data.α)
    {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m)
    (hbaseline : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∀ a : (prodCheckInputSystem
      (concreteClaim34SparseProductCheckInput data N hN C)).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ) := by
  intro a
  let aFull :=
    concreteClaim34SparseProductCheckInput.toFullCoeffAssignment data N hN C a
  have hactive :
      aFull.active = (fun x : Empty => Empty.elim x) := by
    funext x
    exact Empty.elim x
  let aTarget : (concreteTargetClaim34System data.R data.ψ').Assignment :=
    { active := fun x => Empty.elim x
      core := aFull.core }
  have hbaseTarget :
      aTarget.satFrac ≤ (Fintype.card F : ℝ) ^ (-data.α) :=
    data.soundness_at_baseline hbaseline aTarget
  have hbase0 :
      (concreteClaim34ConjunctionSystem data).satFrac
          (fun x : Empty => Empty.elim x) aFull.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    exact (concreteClaim34ConjunctionSystem_satFrac_eq_indicator data aTarget).trans_le
      hbaseTarget
  have hbase :
      (concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    rw [hactive]
    exact hbase0
  have hamp :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core =
        ((concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core) ^ N :=
    ampConjunctionSystem_satFrac_eq_pow
      (concreteClaim34ConjunctionSystem data) N hN
      aFull.active aFull.core
  have hbase_nonneg :
      0 ≤ (concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core :=
    Probability.eventProb_nonneg _
  have hmono :
      ((concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core) ^ N ≤
        ((Fintype.card F : ℝ) ^ (-data.α)) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase N
  have hcard1 : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hbound :
      ((Fintype.card F : ℝ) ^ (-data.α)) ^ N ≤
        1 / (Fintype.card F : ℝ) :=
    rpow_neg_pow_le_inv (Fintype.card F : ℝ) hcard1 data.α N hNα
  have hamp_le :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core ≤
        1 / (Fintype.card F : ℝ) := by
    rw [hamp]
    exact hmono.trans hbound
  have hfull :
      aFull.satFrac ≤
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core + 1 / (Fintype.card F : ℝ) :=
    RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN) aFull
  calc
    a.satFrac = aFull.satFrac := by
      simpa [aFull] using
        (concreteClaim34SparseProductCheckInput_satFrac_eq_fullCoeffSystem_satFrac
          data N hN C a)
    _ ≤
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core + 1 / (Fintype.card F : ℝ) := hfull
    _ ≤ 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
      gcongr
    _ = 2 / (Fintype.card F : ℝ) := by ring

/-- The sparse finite-support input is perfectly complete whenever the
underlying low-degree product-check table is complete.  Restricting the
complete reader assignment to the global support is valid because every
residual quadratic form has already been proved support-bounded. -/
theorem concreteClaim34SparseProductCheckInput_complete_of_lowDegreeProductCheck
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    {g : LDF F
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg}
    (hcomplete : ∀ e :
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) ((allReaderSupport data.R).card + 1) m) :
    ∃ a : (prodCheckInputSystem
      (concreteClaim34SparseProductCheckInput data N hN C)).Assignment,
      a.satFrac = 1 := by
  obtain ⟨a', ha'⟩ := data.complete_at_lowDegreeProductCheck hcomplete
  have hforall :
      ∀ ω : data.Rand, data.R.accepts ω a'.core ∧ data.ψ' ω a'.core :=
    (concreteTargetClaim34System_satFrac_eq_one_iff data.R data.ψ' a').mp ha'
  let aFull :
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).Assignment :=
    { active := fun x => Empty.elim x
      core := a'.core }
  have hfully :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).fullySat
        aFull.active aFull.core := by
    intro e ir
    exact
      (concreteClaim34ConjunctionSystem_evalResidual_eq_zero_iff data
        (e ir.1) a'.core).mpr (hforall (e ir.1)) ir.2
  have hcoeff :
      ∀ e :
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).EqIdx,
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
          aFull.active aFull.core = 0 :=
    RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN)
      aFull.active aFull.core hfully
  let aPack : (prodCheckInputSystem
      (concreteClaim34SparseProductCheckInput data N hN C)).Assignment :=
    { active := fun x => Empty.elim x
      core := fun i =>
        if hi : i.val < (allReaderSupport data.R).card then
          finiteSupportAssignment (allReaderSupport data.R) a'.core ⟨i.val, hi⟩
        else 0 }
  have hcore :
      (fun i : Fin (allReaderSupport data.R).card =>
        aPack.core (Fin.castLE
          (Nat.le_succ (allReaderSupport data.R).card) i)) =
        finiteSupportAssignment (allReaderSupport data.R) a'.core := by
    funext i
    simp [aPack]
  have hS_eval : ∀ (ω : data.Rand)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
      (data.R.evaluators ω i).support ⊆ allReaderSupport data.R := by
    intro ω i
    exact evaluator_support_subset_allReaderSupport data.R ω i
  have hS_local : ∀ (ω : data.Rand) (L : LinearForm F data.R.Var),
      L ∈ data.R.localTests ω → L.support ⊆ allReaderSupport data.R := by
    intro ω L hL
    exact localTest_support_subset_allReaderSupport data.R ω hL
  have hraw : ∀ e :
      (concreteClaim34SparseProductCheckInput data N hN C).EqIn,
      (concreteClaim34SparseProductCheckInput data N hN C).rawEval e aPack.core = 0 := by
    intro e
    rw [concreteClaim34SparseProductCheckInput_rawEval_eq_fullCoeffSystem_eval
      data N hN C e aPack.core]
    have hQ := concreteFullCoeffQuadratic_eval_eq data
      (allReaderSupport data.R) N hN e
      (finiteSupportExtension (Var := data.R.Var)
        (allReaderSupport data.R)
        (fun i => aPack.core (Fin.castLE
          (Nat.le_succ (allReaderSupport data.R).card) i)))
      hS_eval hS_local
    rw [← hQ, finiteSupportAssignment_extension, hcore]
    rw [concreteFullCoeffQuadratic_eval_eq data
      (allReaderSupport data.R) N hN e a'.core hS_eval hS_local]
    exact hcoeff e
  refine ⟨aPack, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (prodCheckInputSystem
        (concreteClaim34SparseProductCheckInput data N hN C)).EqIdx ≠ 0)]
  have hall : ((Finset.univ : Finset
      (prodCheckInputSystem
        (concreteClaim34SparseProductCheckInput data N hN C)).EqIdx).filter
      (fun e => (prodCheckInputSystem
        (concreteClaim34SparseProductCheckInput data N hN C)).evalEq e
        aPack.active aPack.core = 0)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    change (concreteClaim34SparseProductCheckInput data N hN C).rawEval e aPack.core = 0
    exact hraw e
  rw [hall, Finset.card_univ]
  exact div_self (by exact_mod_cast
    (Fintype.card_ne_zero :
      Fintype.card (prodCheckInputSystem
        (concreteClaim34SparseProductCheckInput data N hN C)).EqIdx ≠ 0))

/-! ### Soundness and completeness of the residual full-coefficient system -/

/-- The amplified residual full-coefficient system has the required
`2 / |F|` NO-instance bound before the finite support relabeling.  This is the
statement for the residual conjunction family;
`concreteClaim34ProductCheckInput_soundness_of_baseline` is its finite-coordinate
transport. -/
theorem concreteFullCoeffSystem_soundness_of_baseline
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) (hNα : 1 ≤ (N : ℝ) * data.α)
    (hbaseline : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∀ a :
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ) := by
  intro a
  let aTarget : (concreteTargetClaim34System data.R data.ψ').Assignment :=
    { active := fun x => Empty.elim x
      core := a.core }
  have hbaseTarget :
      aTarget.satFrac ≤ (Fintype.card F : ℝ) ^ (-data.α) :=
    data.soundness_at_baseline hbaseline aTarget
  have hbase0 :
      (concreteClaim34ConjunctionSystem data).satFrac
          (fun x : Empty => Empty.elim x) a.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    exact (concreteClaim34ConjunctionSystem_satFrac_eq_indicator data aTarget).trans_le
      hbaseTarget
  have hbase :
      (concreteClaim34ConjunctionSystem data).satFrac
          a.active a.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    have hactive : a.active = (fun x : Empty => Empty.elim x) := by
      funext x
      exact Empty.elim x
    rw [hactive]
    exact hbase0
  have hamp :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          a.active a.core =
        ((concreteClaim34ConjunctionSystem data).satFrac
          a.active a.core) ^ N :=
    ampConjunctionSystem_satFrac_eq_pow
      (concreteClaim34ConjunctionSystem data) N hN a.active a.core
  have hbase_nonneg :
      0 ≤ (concreteClaim34ConjunctionSystem data).satFrac
          a.active a.core :=
    Probability.eventProb_nonneg _
  have hmono :
      ((concreteClaim34ConjunctionSystem data).satFrac
          a.active a.core) ^ N ≤
        ((Fintype.card F : ℝ) ^ (-data.α)) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase N
  have hcard1 : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hbound :
      ((Fintype.card F : ℝ) ^ (-data.α)) ^ N ≤
        1 / (Fintype.card F : ℝ) :=
    rpow_neg_pow_le_inv (Fintype.card F : ℝ) hcard1 data.α N hNα
  have hamp_le :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          a.active a.core ≤
        1 / (Fintype.card F : ℝ) := by
    rw [hamp]
    exact hmono.trans hbound
  calc
    a.satFrac ≤
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          a.active a.core + 1 / (Fintype.card F : ℝ) :=
      RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN) a
    _ ≤ 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
      gcongr
    _ = 2 / (Fintype.card F : ℝ) := by ring

/-- The amplified residual full-coefficient system is perfectly complete
whenever the low-degree product-check table is complete.  Every residual in
the ordered tuple is retained until the full-coefficient vanishing theorem is
applied. -/
theorem concreteFullCoeffSystem_complete_of_lowDegreeProductCheck
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    {g : LDF F
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg}
    (hcomplete : ∀ e :
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0)
    (N : ℕ) (hN : 0 < N) :
    ∃ a :
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).Assignment,
      a.satFrac = 1 := by
  obtain ⟨a', ha'⟩ := data.complete_at_lowDegreeProductCheck hcomplete
  have hforall :
      ∀ ω : data.Rand, data.R.accepts ω a'.core ∧ data.ψ' ω a'.core :=
    (concreteTargetClaim34System_satFrac_eq_one_iff data.R data.ψ' a').mp ha'
  let aFull :
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).Assignment :=
    { active := fun x => Empty.elim x
      core := a'.core }
  have hfully :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).fullySat
        aFull.active aFull.core := by
    intro e ir
    exact
      (concreteClaim34ConjunctionSystem_evalResidual_eq_zero_iff data
        (e ir.1) a'.core).mpr (hforall (e ir.1)) ir.2
  have hcoeff :
      ∀ e :
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).EqIdx,
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
          aFull.active aFull.core = 0 :=
    RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN)
      aFull.active aFull.core hfully
  refine ⟨aFull, ?_⟩
  rw [RestrictedConjunctionSystem.fullCoeffSystem_satFrac_eq_eventProb]
  apply prop54_eventProb_eq_one_of_forall
  intro e
  exact hcoeff e

/-! ### The finite-support product-check input -/

/-- The full-coefficient residual system as a quadratic
`ProductCheckInput`.  The reader support is relabeled by `Fin S.card`; the
principal cube supplies the active-domain points for the next product-check
stage.  This is the exact finite-support transport, but its global variable
count `S.card` also bounds the query width, so it does not have the paper's
constant query count; `concreteClaim34SparseProductCheckInput` does. -/
noncomputable def concreteClaim34ProductCheckInput
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m) :
    ProductCheckInput F (allReaderSupport data.R).card where
  EqIn := (RestrictedConjunctionSystem.fullCoeffSystem
    (ampConjunctionSystem
      (concreteClaim34ConjunctionSystem data) N hN)).EqIdx
  queryArity := (allReaderSupport data.R).card
  d := m
  xPt := C.variablePoint
  xI := C.unitPoint
  varMap := fun _ v => v
  cst := fun e =>
    (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e).cst
  lin := fun e =>
    (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e).lin
  quad := fun e =>
    (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e).quad

instance concreteClaim34ProductCheckInput_eqInFintype
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m) :
    Fintype (concreteClaim34ProductCheckInput data N hN C).EqIn := by
  unfold concreteClaim34ProductCheckInput
  infer_instance

instance concreteClaim34ProductCheckInput_eqInNonempty
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m) :
    Nonempty (concreteClaim34ProductCheckInput data N hN C).EqIn := by
  unfold concreteClaim34ProductCheckInput
  infer_instance

/-- Raw evaluation of `concreteClaim34ProductCheckInput` is exactly the full-coefficient
equation evaluated on the corresponding relabeled reader assignment. -/
theorem concreteClaim34ProductCheckInput_rawEval_eq_fullCoeffSystem_eval
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m)
    (e : (concreteClaim34ProductCheckInput data N hN C).EqIn)
    (B : Fin (allReaderSupport data.R).card → F) :
    (concreteClaim34ProductCheckInput data N hN C).rawEval e B =
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
        (fun x : Empty => Empty.elim x)
        (finiteSupportExtension (Var := data.R.Var)
          (allReaderSupport data.R) B) := by
  have hS_eval : ∀ (ω : data.Rand) (i : Fin (productCheckQueryArity Ψ.queryArity)),
      (data.R.evaluators ω i).support ⊆ allReaderSupport data.R := by
    intro ω i
    exact evaluator_support_subset_allReaderSupport data.R ω i
  have hS_local : ∀ (ω : data.Rand) (L : LinearForm F data.R.Var),
      L ∈ data.R.localTests ω → L.support ⊆ allReaderSupport data.R := by
    intro ω L hL
    exact localTest_support_subset_allReaderSupport data.R ω hL
  have hQ := concreteFullCoeffQuadratic_eval_eq data
    (allReaderSupport data.R) N hN e
    (finiteSupportExtension (Var := data.R.Var)
      (allReaderSupport data.R) B) hS_eval hS_local
  change FiniteQuadratic.eval
      (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e) B =
    (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
      (fun x : Empty => Empty.elim x)
      (finiteSupportExtension (Var := data.R.Var)
        (allReaderSupport data.R) B)
  calc
    FiniteQuadratic.eval
          (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e) B =
        FiniteQuadratic.eval
          (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e)
            (finiteSupportAssignment (allReaderSupport data.R)
              (finiteSupportExtension (Var := data.R.Var)
                (allReaderSupport data.R) B)) := by
      rw [finiteSupportAssignment_extension]
    _ = _ := hQ

/-- Extend a finite product-check assignment to the full reader-variable
assignment by zero outside the union of variables touched by the reader. -/
def concreteClaim34ProductCheckInput.toFullCoeffAssignment
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m)
    (a : (prodCheckInputSystem
      (concreteClaim34ProductCheckInput data N hN C)).Assignment) :
    (RestrictedConjunctionSystem.fullCoeffSystem
      (ampConjunctionSystem
        (concreteClaim34ConjunctionSystem data) N hN)).Assignment :=
  { active := fun x => Empty.elim x
    core := finiteSupportExtension (Var := data.R.Var)
      (allReaderSupport data.R) a.core }

/-- The finite relabeling preserves the complete satisfied fraction of
`concreteClaim34ProductCheckInput`.  This is the probability transport used by the
soundness half of the Claim 3.4-to-3.6 reduction. -/
theorem concreteClaim34ProductCheckInput_satFrac_eq_fullCoeffSystem_satFrac
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m)
    (a : (prodCheckInputSystem
      (concreteClaim34ProductCheckInput data N hN C)).Assignment) :
    a.satFrac =
      (concreteClaim34ProductCheckInput.toFullCoeffAssignment data N hN C a).satFrac := by
  classical
  unfold concreteClaim34ProductCheckInput.toFullCoeffAssignment
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (prodCheckInputSystem
        (concreteClaim34ProductCheckInput data N hN C)).EqIdx ≠ 0)]
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).EqIdx ≠ 0)]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  change
    (concreteClaim34ProductCheckInput data N hN C).rawEval e a.core = 0 ↔
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
        (fun x : Empty => Empty.elim x)
        (finiteSupportExtension (Var := data.R.Var)
          (allReaderSupport data.R) a.core) = 0
  rw [concreteClaim34ProductCheckInput_rawEval_eq_fullCoeffSystem_eval
    data N hN C e a.core]

/-- The finite-support input `concreteClaim34ProductCheckInput` retains the `2 / |F|` NO-instance
bound.  The proof follows DFKRS §3.2--§3.4 in order: the baseline bound gives
the concrete reader conjunction gap, ordered tuple amplification lowers it to
`1 / |F|`, and full-coefficient replacement spends the second `1 / |F|`. -/
theorem concreteClaim34ProductCheckInput_soundness_of_baseline
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (N : ℕ) (hN : 0 < N) (hNα : 1 ≤ (N : ℝ) * data.α)
    {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m)
    (hbaseline : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∀ a : (prodCheckInputSystem
      (concreteClaim34ProductCheckInput data N hN C)).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ) := by
  intro a
  let aFull :=
    concreteClaim34ProductCheckInput.toFullCoeffAssignment data N hN C a
  have hactive :
      aFull.active = (fun x : Empty => Empty.elim x) := by
    funext x
    exact Empty.elim x
  let aTarget : (concreteTargetClaim34System data.R data.ψ').Assignment :=
    { active := fun x => Empty.elim x
      core := aFull.core }
  have hbaseTarget :
      aTarget.satFrac ≤ (Fintype.card F : ℝ) ^ (-data.α) :=
    data.soundness_at_baseline hbaseline aTarget
  have hbase0 :
      (concreteClaim34ConjunctionSystem data).satFrac
          (fun x : Empty => Empty.elim x) aFull.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    exact (concreteClaim34ConjunctionSystem_satFrac_eq_indicator data aTarget).trans_le
      hbaseTarget
  have hbase :
      (concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core ≤
        (Fintype.card F : ℝ) ^ (-data.α) := by
    rw [hactive]
    exact hbase0
  have hamp :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core =
        ((concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core) ^ N :=
    ampConjunctionSystem_satFrac_eq_pow
      (concreteClaim34ConjunctionSystem data) N hN
      aFull.active aFull.core
  have hbase_nonneg :
      0 ≤ (concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core :=
    Probability.eventProb_nonneg _
  have hmono :
      ((concreteClaim34ConjunctionSystem data).satFrac
          aFull.active aFull.core) ^ N ≤
        ((Fintype.card F : ℝ) ^ (-data.α)) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase N
  have hcard1 : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hbound :
      ((Fintype.card F : ℝ) ^ (-data.α)) ^ N ≤
        1 / (Fintype.card F : ℝ) :=
    rpow_neg_pow_le_inv (Fintype.card F : ℝ) hcard1 data.α N hNα
  have hamp_le :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core ≤
        1 / (Fintype.card F : ℝ) := by
    rw [hamp]
    exact hmono.trans hbound
  have hfull :
      aFull.satFrac ≤
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core + 1 / (Fintype.card F : ℝ) :=
    RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN) aFull
  calc
    a.satFrac = aFull.satFrac := by
      simpa [aFull] using
        (concreteClaim34ProductCheckInput_satFrac_eq_fullCoeffSystem_satFrac
          data N hN C a)
    _ ≤
        (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).satFrac
          aFull.active aFull.core + 1 / (Fintype.card F : ℝ) := hfull
    _ ≤ 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
      gcongr
    _ = 2 / (Fintype.card F : ℝ) := by ring

/-- The finite-support input `concreteClaim34ProductCheckInput` is perfectly complete whenever the
underlying low-degree product-check table is complete.  The proof retains the
full residual tuple, applies the full-coefficient vanishing lemma, and only
then restricts the reader assignment to the finite support coordinates. -/
theorem concreteClaim34ProductCheckInput_complete_of_lowDegreeProductCheck
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    {g : LDF F
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg}
    (hcomplete : ∀ e :
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0)
    (N : ℕ) (hN : 0 < N) {m : ℕ}
    (C : PrincipalCube (F := F) (allReaderSupport data.R).card m) :
    ∃ a : (prodCheckInputSystem
      (concreteClaim34ProductCheckInput data N hN C)).Assignment,
      a.satFrac = 1 := by
  obtain ⟨a', ha'⟩ := data.complete_at_lowDegreeProductCheck hcomplete
  have hforall :
      ∀ ω : data.Rand, data.R.accepts ω a'.core ∧ data.ψ' ω a'.core :=
    (concreteTargetClaim34System_satFrac_eq_one_iff data.R data.ψ' a').mp ha'
  let aFull :
      (RestrictedConjunctionSystem.fullCoeffSystem
        (ampConjunctionSystem
          (concreteClaim34ConjunctionSystem data) N hN)).Assignment :=
    { active := fun x => Empty.elim x
      core := a'.core }
  have hfully :
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN).fullySat
        aFull.active aFull.core := by
    intro e ir
    exact
      (concreteClaim34ConjunctionSystem_evalResidual_eq_zero_iff data
        (e ir.1) a'.core).mpr (hforall (e ir.1)) ir.2
  have hcoeff :
      ∀ e :
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).EqIdx,
        (RestrictedConjunctionSystem.fullCoeffSystem
          (ampConjunctionSystem
            (concreteClaim34ConjunctionSystem data) N hN)).evalEq e
          aFull.active aFull.core = 0 :=
    RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
      (ampConjunctionSystem (concreteClaim34ConjunctionSystem data) N hN)
      aFull.active aFull.core hfully
  let aPack : (prodCheckInputSystem
      (concreteClaim34ProductCheckInput data N hN C)).Assignment :=
    { active := fun x => Empty.elim x
      core := finiteSupportAssignment (allReaderSupport data.R) a'.core }
  have hS_eval : ∀ (ω : data.Rand) (i : Fin (productCheckQueryArity Ψ.queryArity)),
      (data.R.evaluators ω i).support ⊆ allReaderSupport data.R := by
    intro ω i
    exact evaluator_support_subset_allReaderSupport data.R ω i
  have hS_local : ∀ (ω : data.Rand) (L : LinearForm F data.R.Var),
      L ∈ data.R.localTests ω → L.support ⊆ allReaderSupport data.R := by
    intro ω L hL
    exact localTest_support_subset_allReaderSupport data.R ω hL
  have hraw : ∀ e :
      (concreteClaim34ProductCheckInput data N hN C).EqIn,
      (concreteClaim34ProductCheckInput data N hN C).rawEval e aPack.core = 0 := by
    intro e
    change FiniteQuadratic.eval
        (concreteFullCoeffQuadratic data (allReaderSupport data.R) N hN e)
        (finiteSupportAssignment (allReaderSupport data.R) a'.core) = 0
    rw [concreteFullCoeffQuadratic_eval_eq data
      (allReaderSupport data.R) N hN e a'.core hS_eval hS_local]
    exact hcoeff e
  refine ⟨aPack, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (Fintype.card_ne_zero : Fintype.card
      (prodCheckInputSystem
        (concreteClaim34ProductCheckInput data N hN C)).EqIdx ≠ 0)]
  have hall : ((Finset.univ : Finset
      (prodCheckInputSystem
        (concreteClaim34ProductCheckInput data N hN C)).EqIdx).filter
      (fun e => (prodCheckInputSystem
        (concreteClaim34ProductCheckInput data N hN C)).evalEq e
        aPack.active aPack.core = 0)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    change (concreteClaim34ProductCheckInput data N hN C).rawEval e aPack.core = 0
    exact hraw e
  rw [hall, Finset.card_univ]
  exact div_self (by exact_mod_cast
    (Fintype.card_ne_zero :
      Fintype.card (prodCheckInputSystem
        (concreteClaim34ProductCheckInput data N hN C)).EqIdx ≠ 0))

end
end
end PCP.DFKRS
