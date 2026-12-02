import PCP.DFKRS.Foundations
import Mathlib.Data.Finsupp.Weight

/-!
# The tuple-evaluating LDF-reader model (Definition 2.8 of DFKRS)

Definition 2.8 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP,
towards a polynomially-small error-probability": the `(ρ, ε)`-LDF-reader. An LDF-reader evaluating
a `k`-tuple `(x₁, …, x_k)` of points of a domain is a collection of *local-readers*, indexed by a
finite randomness. Each local-reader has:

* a *local-test* (`accepts`) — a predicate on the representation/assignment, and
* `k` *evaluators* — values claimed to be `f(x₁), …, f(x_k)` for some LDF `f`.

A local-reader is **`ρ`-erroneous** (w.r.t. an assignment `a` of the domain) if it
*accepts* yet its evaluators are *not* the evaluations of any `ρ`-permissible LDF at the
tuple. The reader is **`(ρ, ε)`-sound** if, for every assignment, the fraction of
`ρ`-erroneous local-readers is at most `ε`.

The Subspace-vs-Point reader (Lemma 4.2) and the Composition-Recursion (CR) reader (Lemma 4.21)
are readers of this kind. Unlike `Domain.LDFReader`, which has only a `read` function, a
`TupleReader` has a local-test and `k` evaluators, which the composition argument needs.

## Main definitions

* `TupleReader`: the semantic reader of Definition 2.8, with `isErroneous` and `isSound`.
* `LinearForm`: finite linear forms in representation variables, with substitution and support
  bounds.
* `ConcreteTupleReader`, `ConcreteTargetReader`: readers whose local-tests and evaluators are
  linear forms, for a fixed target tuple or a target tuple depending on the randomness.
* `LinearActiveReadTupleData.finalize`, `MultiLinearActiveReadTupleData.finalize`: the final
  step of the CR construction (§4.6), replacing each read `G[u]` of an active linear domain by
  `G⁰ + ∑ᵢ Gⁱ uᵢ`; it preserves soundness and multiplies supports by at most `d + 1`.
* `ConcreteTupleReader.targetOfTupleFamily`: the variable-target reader assembled from a family
  of fixed-tuple readers over one shared variable space.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A tuple-evaluating LDF-reader (DFKRS Definition 2.8): for each random string a
local-test `accepts` and `k` evaluators, both reading the domain assignment, together
with the evaluated query tuple `xs`. -/
structure TupleReader (D : Domain F) (Rand : Type*) (k : ℕ) where
  /-- The evaluated `k`-tuple of points in `F^{d(F)}`. -/
  xs : Fin k → (Fin D.dim → F)
  /-- The local-test: whether the local-reader accepts under a given assignment. -/
  accepts : Rand → D.Assignment → Prop
  /-- The `k` evaluators: the values the local-reader returns at the query tuple. -/
  evaluator : Rand → D.Assignment → Fin k → F

namespace TupleReader

variable {D : Domain F} {Rand : Type*} {k : ℕ}

/-- A local-reader `R` is `ρ`-erroneous w.r.t. assignment `a` if it accepts yet its
evaluators are not the evaluations of any `ρ`-permissible LDF at the query tuple. -/
def isErroneous (T : TupleReader D Rand k) (R : Rand) (ρ : ℝ) (a : D.Assignment) : Prop :=
  T.accepts R a ∧
    ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ a f →
      ∃ i, T.evaluator R a i ≠ f.eval (T.xs i)

/-- `(ρ, ε)`-soundness: for every assignment, the fraction of `ρ`-erroneous
local-readers is at most `ε`. -/
def isSound [Fintype Rand] (T : TupleReader D Rand k) (ρ ε : ℝ) : Prop :=
  ∀ a : D.Assignment, Probability.eventProb (fun R => T.isErroneous R ρ a) ≤ ε

omit [Fintype F] in
/-- Soundness is monotone in the error bound `ε`. -/
theorem isSound.mono_ε [Fintype Rand] {T : TupleReader D Rand k} {ρ ε ε' : ℝ}
    (h : T.isSound ρ ε) (hε : ε ≤ ε') : T.isSound ρ ε' :=
  fun a => (h a).trans hε

end TupleReader

/-! ### Linear local-reader syntax

In the paper an LDF-reader has representation variables, linear local-tests and linear
evaluators. `TupleReader` above records only the resulting acceptance predicate and evaluator
values. The structures below record the representation variables and the linear forms
themselves, together with the encoding of a good assignment that every local-test accepts.
-/

/-- A finite linear form in representation variables. The support is part of the
data, so evaluation does not require the full variable type to be finite. -/
structure LinearForm (F : Type*) [Semiring F] (Var : Type*) where
  coeff : Var → F
  const : F
  support : Finset Var

namespace LinearForm

variable {Var : Type*} [DecidableEq Var]

/-- Evaluate a finite linear form under a variable assignment. -/
def eval (L : LinearForm F Var) (A : Var → F) : F :=
  L.const + ∑ v ∈ L.support, L.coeff v * A v

omit [Fintype F] in
/-- The constant finite linear form. -/
def constForm (c : F) : LinearForm F Var where
  coeff := fun _ => 0
  const := c
  support := ∅

omit [Fintype F] [DecidableEq F] [DecidableEq Var] in
@[simp] theorem constForm_eval (c : F) (A : Var → F) :
    (constForm (Var := Var) c).eval A = c := by
  simp [eval, constForm]

omit [Fintype F] in
/-- The finite linear form reading one representation variable. -/
def varForm (v : Var) : LinearForm F Var where
  coeff := fun w => if w = v then 1 else 0
  const := 0
  support := {v}

omit [Fintype F] [DecidableEq F] in
@[simp] theorem varForm_eval (v : Var) (A : Var → F) :
    (varForm (F := F) v).eval A = A v := by
  simp [eval, varForm]

variable {Var' : Type*} [DecidableEq Var']

omit [Fintype F] in
/-- Transport a finite linear form along an injective variable map. Variables
outside the image have coefficient zero; the support is the image of the old
support. -/
@[reducible] noncomputable def mapEmbedding (emb : Var ↪ Var') (L : LinearForm F Var) :
    LinearForm F Var' where
  coeff := by
    classical
    exact fun v' =>
      if h : ∃ v : Var, emb v = v' then L.coeff (Classical.choose h) else 0
  const := L.const
  support := L.support.map emb

omit [Fintype F] [DecidableEq F] [DecidableEq Var] [DecidableEq Var'] in
@[simp] theorem mapEmbedding_coeff_apply (emb : Var ↪ Var') (L : LinearForm F Var)
    (v : Var) :
    (L.mapEmbedding emb).coeff (emb v) = L.coeff v := by
  classical
  unfold mapEmbedding
  have h : ∃ w : Var, emb w = emb v := ⟨v, rfl⟩
  simp only
  rw [dite_eq_left h]
  have hchoose : Classical.choose h = v :=
    emb.injective (Classical.choose_spec h)
  rw [hchoose]

omit [Fintype F] [DecidableEq F] [DecidableEq Var] [DecidableEq Var'] in
/-- Evaluation is preserved by transporting a linear form along an embedding
and pulling back the assignment. -/
theorem mapEmbedding_eval (emb : Var ↪ Var') (L : LinearForm F Var)
    (A : Var' → F) :
    (L.mapEmbedding emb).eval A = L.eval (fun v => A (emb v)) := by
  classical
  unfold eval
  change
    L.const + ∑ v' ∈ L.support.map emb, (L.mapEmbedding emb).coeff v' * A v' =
      L.const + ∑ v ∈ L.support, L.coeff v * A (emb v)
  rw [Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro v _hv
  rw [mapEmbedding_coeff_apply]

omit [Fintype F] [DecidableEq F] [DecidableEq Var] [DecidableEq Var'] in
/-- Transporting a linear form through an injective variable map preserves the
number of variables in its finite support. -/
@[simp] theorem mapEmbedding_support_card (emb : Var ↪ Var') (L : LinearForm F Var) :
    (L.mapEmbedding emb).support.card = L.support.card := by
  unfold mapEmbedding
  simp

omit [Fintype F] in
/-- A finite linear combination `c + ∑_{i ∈ s} aᵢ Lᵢ` of linear forms. This is the algebraic
operation of the paper's composition step: after the active-domain variables are replaced by the
evaluators of an inner reader, each outer local-test or evaluator becomes one finite linear form
over the new representation variables. -/
noncomputable def linearCombination {ι : Type*} (c : F) (s : Finset ι)
    (a : ι → F) (L : ι → LinearForm F Var) : LinearForm F Var where
  coeff := fun v =>
    ∑ i ∈ s, a i * if v ∈ (L i).support then (L i).coeff v else 0
  const := c + ∑ i ∈ s, a i * (L i).const
  support := s.biUnion fun i => (L i).support

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of a finite linear combination is the corresponding finite
linear combination of evaluations. -/
theorem linearCombination_eval {ι : Type*} (c : F) (s : Finset ι)
    (a : ι → F) (L : ι → LinearForm F Var) (A : Var → F) :
    (linearCombination c s a L).eval A =
      c + ∑ i ∈ s, a i * (L i).eval A := by
  classical
  have hcoeff :
    ∑ v ∈ s.biUnion (fun i => (L i).support),
        (∑ i ∈ s, a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v
      = ∑ i ∈ s, a i * ∑ v ∈ (L i).support, (L i).coeff v * A v := by
    calc
      ∑ v ∈ s.biUnion (fun i => (L i).support),
          (∑ i ∈ s, a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v
          =
        ∑ v ∈ s.biUnion (fun i => (L i).support),
        ∑ i ∈ s, (a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v := by
          apply Finset.sum_congr rfl
          intro v _hv
          rw [Finset.sum_mul]
      _ =
        ∑ i ∈ s, ∑ v ∈ s.biUnion (fun i => (L i).support),
        (a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v := by
          rw [Finset.sum_comm]
      _ = ∑ i ∈ s, a i * ∑ v ∈ (L i).support, (L i).coeff v * A v := by
        apply Finset.sum_congr rfl
        intro i hi
        have hsubset : (L i).support ⊆ s.biUnion (fun i => (L i).support) := by
          intro v hv
          exact Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
        calc
          ∑ v ∈ s.biUnion (fun i => (L i).support),
              (a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v
              =
            ∑ v ∈ (L i).support,
              (a i * if v ∈ (L i).support then (L i).coeff v else 0) * A v := by
              exact (Finset.sum_subset hsubset (by
                intro v hvU hv
                simp [hv])).symm
          _ = ∑ v ∈ (L i).support, a i * ((L i).coeff v * A v) := by
            apply Finset.sum_congr rfl
            intro v hv
            simp [hv, mul_assoc]
          _ = a i * ∑ v ∈ (L i).support, (L i).coeff v * A v := by
            rw [Finset.mul_sum]
  unfold linearCombination eval
  rw [hcoeff]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  ring

omit [Fintype F] in
/-- Substitute each variable of a finite linear form by another finite linear
form. This is the local algebra behind DFKRS Section 4.5: replacing active
domain reads in an outer local-reader by the evaluator forms of an inner
local-reader. -/
@[reducible] noncomputable def subst (L : LinearForm F Var) (σ : Var → LinearForm F Var') :
    LinearForm F Var' :=
  linearCombination (Var := Var') L.const L.support L.coeff σ

omit [Fintype F] [DecidableEq F] in
/-- The support of a finite linear combination is bounded by the number of
combined forms times a uniform bound on each combined support. This bounds the number of
variables a composed local reader reads. -/
theorem linearCombination_support_card_le {ι : Type*} (c : F) (s : Finset ι)
    (a : ι → F) (L : ι → LinearForm F Var) {b : ℕ}
    (hL : ∀ i, i ∈ s → (L i).support.card ≤ b) :
    (linearCombination c s a L).support.card ≤ s.card * b := by
  unfold linearCombination
  exact Finset.card_biUnion_le_card_mul s (fun i => (L i).support) b hL

omit [Fintype F] [DecidableEq F] in
/-- If a variable occurs in a finite linear combination, then it occurs in one
of the combined forms whose index lies in the combining support. -/
theorem mem_support_linearCombination {ι : Type*} (c : F) (s : Finset ι)
    (a : ι → F) (L : ι → LinearForm F Var) {v : Var}
    (hv : v ∈ (linearCombination c s a L).support) :
    ∃ i, i ∈ s ∧ v ∈ (L i).support := by
  unfold linearCombination at hv
  exact Finset.mem_biUnion.mp hv

omit [Fintype F] [DecidableEq F] [DecidableEq Var] in
/-- Substituting every variable of a finite linear form by a form whose support
has size at most `b` expands the support by at most a factor of `b`. -/
theorem subst_support_card_le (L : LinearForm F Var)
    (σ : Var → LinearForm F Var') {b : ℕ}
    (hσ : ∀ v, v ∈ L.support → (σ v).support.card ≤ b) :
    (L.subst σ).support.card ≤ L.support.card * b := by
  unfold subst
  exact linearCombination_support_card_le L.const L.support L.coeff σ hσ

omit [Fintype F] [DecidableEq F] [DecidableEq Var] in
/-- If a variable occurs after substituting a linear form, then it occurs in the
replacement of some old variable that appeared in the original support. -/
theorem mem_support_subst (L : LinearForm F Var)
    (σ : Var → LinearForm F Var') {v' : Var'}
    (hv : v' ∈ (L.subst σ).support) :
    ∃ v, v ∈ L.support ∧ v' ∈ (σ v).support := by
  unfold subst at hv
  exact mem_support_linearCombination L.const L.support L.coeff σ hv

omit [Fintype F] in
/-- The union of supports of a finite list of linear forms. This is the exact
set of representation variables touched by a conjunction of linear local-test
equations. -/
def listSupport (Ls : List (LinearForm F Var)) : Finset Var :=
  Ls.foldr (fun L acc => L.support ∪ acc) ∅

omit [Fintype F] [DecidableEq F] in
@[simp] theorem listSupport_nil :
    listSupport ([] : List (LinearForm F Var)) = ∅ := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem listSupport_cons (L : LinearForm F Var)
    (Ls : List (LinearForm F Var)) :
    listSupport (L :: Ls) = L.support ∪ listSupport Ls := rfl

omit [Fintype F] [DecidableEq F] in
/-- If every linear form in a finite list has support size at most `b`, then
the union of all supports in the list has size at most `length * b`. This is
the local-reader access-counting fact for a conjunction of linear equations. -/
theorem listSupport_card_le_length_mul (Ls : List (LinearForm F Var)) {b : ℕ}
    (hLs : ∀ L, L ∈ Ls → L.support.card ≤ b) :
    (listSupport Ls).card ≤ Ls.length * b := by
  induction Ls with
  | nil =>
      simp
  | cons L Ls ih =>
      calc
        (listSupport (L :: Ls)).card
            ≤ L.support.card + (listSupport Ls).card := by
              rw [listSupport_cons]
              exact Finset.card_union_le L.support (listSupport Ls)
        _ ≤ b + Ls.length * b := by
              exact Nat.add_le_add
                (hLs L (by simp))
                (ih (fun L' hL' => hLs L' (by simp [hL'])))
        _ = (L :: Ls).length * b := by
              rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

omit [Fintype F] [DecidableEq F] [DecidableEq Var] in
/-- Evaluation is preserved by linear-form substitution. -/
theorem subst_eval (L : LinearForm F Var) (σ : Var → LinearForm F Var')
    (A : Var' → F) :
    (L.subst σ).eval A = L.eval (fun v => (σ v).eval A) := by
  unfold subst
  rw [linearCombination_eval]
  rfl

omit [Fintype F] in
/-- The coefficient-reader form of DFKRS Section 4.6 and Claim 3.4.
For a coefficient-vector representation indexed by `Option (Fin d)`, it reads
the affine linear polynomial at `u`:
`G⁰ + ∑ i, Gⁱ * uᵢ`. The `none` variable is the constant coefficient and
`some i` is the coefficient of coordinate `i`. -/
noncomputable def coeffReadForm {d : ℕ} (coeffVar : Option (Fin d) → Var)
    (u : Fin d → F) : LinearForm F Var :=
  linearCombination 0 (Finset.univ : Finset (Option (Fin d)))
    (fun oi => Option.elim' (1 : F) u oi)
    (fun oi => varForm (F := F) (coeffVar oi))

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the coefficient-reader form as an `Option (Fin d)` sum. -/
theorem coeffReadForm_eval_option {d : ℕ} (coeffVar : Option (Fin d) → Var)
    (u : Fin d → F) (A : Var → F) :
    (coeffReadForm coeffVar u).eval A =
      ∑ oi : Option (Fin d), Option.elim' (1 : F) u oi * A (coeffVar oi) := by
  classical
  unfold coeffReadForm
  rw [linearCombination_eval]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the coefficient-reader form in the paper's expanded
constant-plus-linear-coefficients shape. -/
theorem coeffReadForm_eval {d : ℕ} (coeffVar : Option (Fin d) → Var)
    (u : Fin d → F) (A : Var → F) :
    (coeffReadForm coeffVar u).eval A =
      A (coeffVar none) + ∑ i : Fin d, u i * A (coeffVar (some i)) := by
  rw [coeffReadForm_eval_option]
  rw [Fintype.sum_option]
  simp

end LinearForm

/-! ### Final affine-linear coefficient reads

DFKRS Section 4.6 ends the Composition-Recursion (CR) constructor by replacing each active linear
domain `G` by coefficient variables `G⁰, G¹, ..., Gᵈ`. A read `G[u]` is then replaced by the
affine linear form `G⁰ + ∑ i, Gⁱ * uᵢ`. The definitions and lemmas below are the algebra of this
replacement.
-/

/-- The affine linear LDF represented by coefficient values indexed as
`none = constant coefficient`, `some i = coefficient of coordinate i`. -/
noncomputable def affineLinearLDF {d : ℕ} (coeff : Option (Fin d) → F) :
    LDF F d 1 where
  poly := MvPolynomial.C (coeff none) +
    MvPolynomial.linearComb (fun i : Fin d => coeff (some i))
  total_degree_le := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    exact max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
      (MvPolynomial.linearComb_totalDegree_le _)

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the affine linear LDF in expanded coefficient form. -/
@[simp] theorem affineLinearLDF_eval {d : ℕ} (coeff : Option (Fin d) → F)
    (u : Fin d → F) :
    (affineLinearLDF coeff).eval u =
      coeff none + ∑ i : Fin d, u i * coeff (some i) := by
  unfold affineLinearLDF LDF.eval
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]

omit [Fintype F] [DecidableEq F] in
/-- The coefficient-reader linear form reads exactly the affine
linear LDF represented by the same coefficient assignment. -/
theorem LinearForm.coeffReadForm_eval_affineLinearLDF {Var : Type*} [DecidableEq Var]
    {d : ℕ} (coeffVar : Option (Fin d) → Var) (u : Fin d → F)
    (A : Var → F) :
    (LinearForm.coeffReadForm coeffVar u).eval A =
      (affineLinearLDF (fun oi => A (coeffVar oi))).eval u := by
  rw [LinearForm.coeffReadForm_eval, affineLinearLDF_eval]

omit [Fintype F] [DecidableEq F] in
/-- A monomial of total degree at most one is either constant or a coordinate
monomial. This is the support split used in the Section 4.6 coefficient
replacement. -/
theorem finsupp_eq_zero_or_single_of_degree_le_one {d : ℕ}
    (m : Fin d →₀ ℕ) (hm : m.degree ≤ 1) :
    m = 0 ∨ ∃ i : Fin d, m = Finsupp.single i 1 := by
  rcases Nat.eq_zero_or_pos m.degree with hzero | hpos
  · left
    exact (Finsupp.degree_eq_zero_iff m).mp hzero
  · right
    have hdeg : m.degree = 1 := by omega
    have hmset : m ∈ {m : Fin d →₀ ℕ | m.degree = 1} := by
      exact hdeg
    rw [← Finsupp.range_single_one] at hmset
    rcases hmset with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

omit [Fintype F] [DecidableEq F] in
/-- The affine-linear `linearComb` part has zero constant coefficient. -/
@[simp] theorem MvPolynomial.linearComb_coeff_zero {d : ℕ}
    (coeff : Fin d → F) :
    ((MvPolynomial.linearComb coeff)).coeff (0) = 0 := by
  classical
  unfold MvPolynomial.linearComb
  rw [MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_mul]

omit [Fintype F] [DecidableEq F] in
/-- The coordinate coefficient of `linearComb` is the corresponding input
coefficient. -/
@[simp] theorem MvPolynomial.linearComb_coeff_single {d : ℕ}
    (coeff : Fin d → F) (i : Fin d) :
    ((MvPolynomial.linearComb coeff)).coeff ((Finsupp.single i 1)) =
      coeff i := by
  classical
  unfold MvPolynomial.linearComb
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simpa using
      (MvPolynomial.coeff_X_mul (0 : Fin d →₀ ℕ) i
        (MvPolynomial.C (coeff i) : MvPolynomial (Fin d) F))
  · intro j _hj hji
    rw [MvPolynomial.coeff_X_mul']
    simp [hji]
  · simp

omit [Fintype F] [DecidableEq F] in
/-- The constant coefficient of the affine-linear LDF is its `none`
coefficient variable. -/
@[simp] theorem affineLinearLDF_coeff_zero {d : ℕ}
    (coeff : Option (Fin d) → F) :
    ((affineLinearLDF coeff).poly).coeff 0 = coeff none := by
  unfold affineLinearLDF
  simp

omit [Fintype F] [DecidableEq F] in
/-- The `i`th coordinate coefficient of the affine-linear LDF is its
`some i` coefficient variable. -/
@[simp] theorem affineLinearLDF_coeff_single {d : ℕ}
    (coeff : Option (Fin d) → F) (i : Fin d) :
    ((affineLinearLDF coeff).poly).coeff (Finsupp.single i 1) =
      coeff (some i) := by
  unfold affineLinearLDF
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hC :
      ((MvPolynomial.C (coeff none) : MvPolynomial (Fin d) F)).coeff ((Finsupp.single i 1)) = 0 := by
    rw [MvPolynomial.coeff_C]
    rw [ite_eq_right]
    intro h
    have hzero : Finsupp.single i (1 : ℕ) = 0 := h.symm
    exact one_ne_zero ((Finsupp.single_eq_zero).mp hzero)
  rw [hC, zero_add]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Coefficients extracted from a degree-`≤ 1` LDF reconstruct that LDF as an
affine-linear LDF. This is the algebraic core of DFKRS Section 4.6's final
coefficient-variable replacement. -/
theorem affineLinearLDF_coeffs_poly_eq {d : ℕ} (g : LDF F d 1) :
    (affineLinearLDF
      (fun oi => Option.elim'
        ((g.poly).coeff (0))
        (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi)).poly =
      g.poly := by
  classical
  apply MvPolynomial.ext
  intro m
  have hleft_deg :
      ((affineLinearLDF
        (fun oi => Option.elim'
          ((g.poly).coeff (0))
          (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi)).poly).totalDegree
        ≤ 1 :=
    (affineLinearLDF
      (fun oi => Option.elim'
        ((g.poly).coeff (0))
        (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi)).total_degree_le
  by_cases hmle : m.degree ≤ 1
  · rcases finsupp_eq_zero_or_single_of_degree_le_one m hmle with rfl | ⟨i, rfl⟩
    · simp
    · simp
  · have hmgt : 1 < m.degree := by omega
    have hleft_zero :
        (((affineLinearLDF
            (fun oi => Option.elim'
              ((g.poly).coeff (0))
              (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi)).poly)).coeff (m) = 0 := by
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (lt_of_le_of_lt hleft_deg hmgt)
    have hright_zero : (g.poly).coeff (m) = 0 := by
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (lt_of_le_of_lt g.total_degree_le hmgt)
    rw [hleft_zero, hright_zero]

omit [Fintype F] [DecidableEq F] in
/-- A degree-`≤ 1` LDF is evaluated by the affine coefficient read
using its constant and coordinate coefficients. -/
theorem affineLinearLDF_coeffs_eval {d : ℕ} (g : LDF F d 1)
    (u : Fin d → F) :
    (affineLinearLDF
      (fun oi => Option.elim'
        ((g.poly).coeff (0))
        (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi)).eval u =
      g.eval u := by
  rw [LDF.eval]
  rw [affineLinearLDF_coeffs_poly_eq g]
  rfl

omit [Fintype F] [DecidableEq F] in
/-- The coefficient-reader form evaluates to any linear LDF when the
coefficient variables are assigned the LDF's constant and coordinate
coefficients. -/
theorem LinearForm.coeffReadForm_eval_linearLDF_coeffs {Var : Type*}
    [DecidableEq Var] {d : ℕ} (coeffVar : Option (Fin d) → Var)
    (g : LDF F d 1) (u : Fin d → F)
    (A : Var → F)
    (hA : ∀ oi : Option (Fin d),
      A (coeffVar oi) =
        Option.elim' ((g.poly).coeff (0))
          (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi) :
    (LinearForm.coeffReadForm coeffVar u).eval A = g.eval u := by
  rw [LinearForm.coeffReadForm_eval_affineLinearLDF]
  rw [show (fun oi : Option (Fin d) => A (coeffVar oi)) =
      (fun oi => Option.elim' ((g.poly).coeff (0))
        (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi) by
        funext oi
        exact hA oi]
  exact affineLinearLDF_coeffs_eval g u

omit [Fintype F] [DecidableEq F] in
/-- The coefficient assignment of a linear LDF: `none` is the constant
coefficient and `some i` is the coefficient of `Xᵢ`. -/
def linearLDFCoeff {d : ℕ} (g : LDF F d 1) (oi : Option (Fin d)) : F :=
  Option.elim' ((g.poly).coeff (0))
    (fun i => (g.poly).coeff ((Finsupp.single i 1))) oi

omit [Fintype F] [DecidableEq F] in
@[simp] theorem linearLDFCoeff_none {d : ℕ} (g : LDF F d 1) :
    linearLDFCoeff g none = (g.poly).coeff (0) := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem linearLDFCoeff_some {d : ℕ} (g : LDF F d 1) (i : Fin d) :
    linearLDFCoeff g (some i) =
      (g.poly).coeff ((Finsupp.single i 1)) := rfl

omit [Fintype F] [DecidableEq F] in
/-- A degree-`≤ 1` LDF is exactly the affine-linear LDF built from its
coefficient assignment. -/
theorem affineLinearLDF_linearLDFCoeff_poly_eq {d : ℕ} (g : LDF F d 1) :
    (affineLinearLDF (linearLDFCoeff g)).poly = g.poly := by
  exact affineLinearLDF_coeffs_poly_eq g

omit [Fintype F] [DecidableEq F] in
/-- The variables of the final CR reader for one linear active domain: the coefficient variables
`G⁰, …, Gᵈ` (indexed by `Option (Fin d)`) on the left and an arbitrary auxiliary variable type on
the right. -/
abbrev LinearCoeffVar (d : ℕ) (Aux : Type) : Type :=
  Option (Fin d) ⊕ Aux

namespace LinearCoeffVar

omit [Fintype F] [DecidableEq F] in
/-- The variable representing `G⁰` or `Gⁱ` for the linear active domain. -/
def coeff {d : ℕ} {Aux : Type} (oi : Option (Fin d)) : LinearCoeffVar d Aux :=
  Sum.inl oi

omit [Fintype F] [DecidableEq F] in
/-- An auxiliary variable, left unchanged by the final coefficient replacement. -/
def aux {d : ℕ} {Aux : Type} (v : Aux) : LinearCoeffVar d Aux :=
  Sum.inr v

end LinearCoeffVar

omit [Fintype F] [DecidableEq F] in
/-- The paper's final read form
`G[u] ↦ G⁰ + ∑ᵢ Gⁱ uᵢ`, over coefficient variables plus auxiliary variables. -/
noncomputable def linearCoeffReadForm {d : ℕ} {Aux : Type} [DecidableEq Aux]
    (u : Fin d → F) : LinearForm F (LinearCoeffVar d Aux) :=
  LinearForm.coeffReadForm (LinearCoeffVar.coeff (Aux := Aux)) u

omit [Fintype F] [DecidableEq F] in
/-- Encoding assignment for one final linear active domain: coefficient
variables receive the coefficients of the encoded linear LDF `g`; auxiliary
variables receive the values `auxEncoding`. -/
def linearCoeffEncoding {d : ℕ} {Aux : Type} (g : LDF F d 1)
    (auxEncoding : Aux → F) : LinearCoeffVar d Aux → F
  | Sum.inl oi => linearLDFCoeff g oi
  | Sum.inr v => auxEncoding v

omit [Fintype F] [DecidableEq F] in
/-- The final coefficient replacement is correct on encoding assignments:
the linear form `G⁰ + ∑ᵢ Gⁱ uᵢ` evaluates to the encoded linear LDF at `u`. -/
theorem linearCoeffReadForm_eval_encoding {d : ℕ} {Aux : Type} [DecidableEq Aux]
    (g : LDF F d 1) (auxEncoding : Aux → F) (u : Fin d → F) :
    (linearCoeffReadForm (Aux := Aux) u).eval
        (linearCoeffEncoding g auxEncoding) = g.eval u := by
  exact LinearForm.coeffReadForm_eval_linearLDF_coeffs
    (LinearCoeffVar.coeff (Aux := Aux)) g u
    (linearCoeffEncoding g auxEncoding)
    (by
      intro oi
      rfl)

omit [Fintype F] [DecidableEq F] in
/-- The support of a coefficient-reader form is contained in the coefficient
variables it names. -/
theorem LinearForm.coeffReadForm_support_subset {Var : Type*} [DecidableEq Var]
    {d : ℕ} (coeffVar : Option (Fin d) → Var) (u : Fin d → F) :
    (LinearForm.coeffReadForm coeffVar u).support ⊆
      (Finset.univ : Finset (Option (Fin d))).image coeffVar := by
  intro v hv
  unfold LinearForm.coeffReadForm LinearForm.linearCombination at hv
  rcases Finset.mem_biUnion.mp hv with ⟨oi, hoi, hvoi⟩
  have hv_eq : v = coeffVar oi := by
    simpa [LinearForm.varForm] using hvoi
  exact Finset.mem_image.mpr
    ⟨oi, hoi, hv_eq.symm⟩

omit [Fintype F] [DecidableEq F] in
/-- A coefficient-reader form for a `d`-dimensional affine linear LDF mentions
at most `d + 1` variables (`G⁰, G¹, ..., Gᵈ`). -/
theorem LinearForm.coeffReadForm_support_card_le {Var : Type*} [DecidableEq Var]
    {d : ℕ} (coeffVar : Option (Fin d) → Var) (u : Fin d → F) :
    (LinearForm.coeffReadForm coeffVar u).support.card ≤ d + 1 := by
  classical
  have hsubset := LinearForm.coeffReadForm_support_subset coeffVar u
  have hcard₁ :
      (LinearForm.coeffReadForm coeffVar u).support.card ≤
        ((Finset.univ : Finset (Option (Fin d))).image coeffVar).card :=
    Finset.card_le_card hsubset
  have hcard₂ :
      ((Finset.univ : Finset (Option (Fin d))).image coeffVar).card ≤
        (Finset.univ : Finset (Option (Fin d))).card :=
    Finset.card_image_le
  have hcard₃ :
      (Finset.univ : Finset (Option (Fin d))).card = d + 1 := by
    simp
  omega

omit [Fintype F] [DecidableEq F] in
/-- The final CR coefficient read for one active linear value has support size
at most `d + 1`. -/
theorem linearCoeffReadForm_support_card_le {d : ℕ} {Aux : Type}
    [DecidableEq Aux] (u : Fin d → F) :
    (linearCoeffReadForm (F := F) (Aux := Aux) u).support.card ≤ d + 1 :=
  LinearForm.coeffReadForm_support_card_le
    (LinearCoeffVar.coeff (Aux := Aux)) u

omit [Fintype F] in
/-- Variables before the final CR coefficient replacement for one linear
active domain: either an active point-read variable `G[u]` or an auxiliary
representation variable. -/
abbrev LinearActiveVar (F : Type*) (d : ℕ) (Aux : Type) :=
  (Fin d → F) ⊕ Aux

namespace LinearActiveVar

omit [Fintype F] in
/-- The active point-read variable `G[u]`. -/
def read {d : ℕ} {Aux : Type} (u : Fin d → F) : LinearActiveVar F d Aux :=
  Sum.inl u

omit [Fintype F] in
/-- An auxiliary representation variable, left unchanged by the coefficient replacement. -/
def aux {d : ℕ} {Aux : Type} (v : Aux) : LinearActiveVar F d Aux :=
  Sum.inr v

end LinearActiveVar

omit [Fintype F] in
/-- The assignment before the final coefficient replacement: active
point-read variables `G[u]` take the value `g u` of the linear LDF `g`, and auxiliary variables
take the values `auxEncoding`. -/
def linearActiveEncoding {d : ℕ} {Aux : Type} (g : LDF F d 1)
    (auxEncoding : Aux → F) : LinearActiveVar F d Aux → F
  | Sum.inl u => g.eval u
  | Sum.inr v => auxEncoding v

omit [Fintype F] in
/-- The final CR substitution on variables:
`G[u] ↦ G⁰ + ∑ᵢ Gⁱ uᵢ`, while auxiliary variables are retained. -/
noncomputable def linearActiveSubst {d : ℕ} {Aux : Type} [DecidableEq Aux] :
    LinearActiveVar F d Aux → LinearForm F (LinearCoeffVar d Aux)
  | Sum.inl u => linearCoeffReadForm (Aux := Aux) u
  | Sum.inr v => LinearForm.varForm (F := F) (LinearCoeffVar.aux (d := d) v)

omit [Fintype F] [DecidableEq F] in
/-- The final CR substitution is correct on encoding assignments for each
variable. -/
theorem linearActiveSubst_eval_encoding {d : ℕ} {Aux : Type} [DecidableEq Aux]
    (g : LDF F d 1) (auxEncoding : Aux → F) (v : LinearActiveVar F d Aux) :
    (linearActiveSubst (F := F) (Aux := Aux) v).eval
        (linearCoeffEncoding g auxEncoding) =
      linearActiveEncoding g auxEncoding v := by
  cases v with
  | inl u =>
      exact linearCoeffReadForm_eval_encoding g auxEncoding u
  | inr v =>
      simp [linearActiveSubst, linearActiveEncoding, linearCoeffEncoding,
        LinearCoeffVar.aux]

omit [Fintype F] [DecidableEq F] in
/-- The final CR coefficient replacement preserves the value of every finite
linear local-test or evaluator under the corresponding encoding assignment. -/
theorem LinearForm.subst_linearActiveSubst_eval_encoding {d : ℕ} {Aux : Type}
    [DecidableEq Aux] (g : LDF F d 1) (auxEncoding : Aux → F)
    (L : LinearForm F (LinearActiveVar F d Aux)) :
    (L.subst (linearActiveSubst (F := F) (Aux := Aux))).eval
        (linearCoeffEncoding g auxEncoding) =
      L.eval (linearActiveEncoding g auxEncoding) := by
  rw [LinearForm.subst_eval]
  congr 1
  funext v
  exact linearActiveSubst_eval_encoding g auxEncoding v

omit [Fintype F] in
/-- A coded version of `LinearActiveVar` living in `Type`: active read variables
are represented by a code type `Read`, interpreted by `readPoint : Read → F^d`,
and auxiliary variables are on the right. `LinearActiveReadTupleData` uses this variable
type. -/
abbrev LinearActiveReadVar (Read Aux : Type) : Type :=
  Read ⊕ Aux

namespace LinearActiveReadVar

omit [Fintype F] in
/-- A coded active point-read variable. -/
def read {Read Aux : Type} (r : Read) : LinearActiveReadVar Read Aux :=
  Sum.inl r

omit [Fintype F] in
/-- An auxiliary representation variable, left unchanged by the coefficient replacement. -/
def aux {Read Aux : Type} (v : Aux) : LinearActiveReadVar Read Aux :=
  Sum.inr v

end LinearActiveReadVar

omit [Fintype F] in
/-- Encoding assignment for coded active reads before final coefficient
replacement. -/
def linearActiveReadEncoding {d : ℕ} {Read Aux : Type}
    (readPoint : Read → Fin d → F) (g : LDF F d 1)
    (auxEncoding : Aux → F) : LinearActiveReadVar Read Aux → F
  | Sum.inl r => g.eval (readPoint r)
  | Sum.inr v => auxEncoding v

omit [Fintype F] in
/-- Final substitution for coded active reads:
`G[readPoint r] ↦ G⁰ + ∑ᵢ Gⁱ (readPoint r)ᵢ`, with auxiliaries retained. -/
noncomputable def linearActiveReadSubst {d : ℕ} {Read Aux : Type}
    [DecidableEq Aux] (readPoint : Read → Fin d → F) :
    LinearActiveReadVar Read Aux → LinearForm F (LinearCoeffVar d Aux)
  | Sum.inl r => linearCoeffReadForm (Aux := Aux) (readPoint r)
  | Sum.inr v => LinearForm.varForm (F := F) (LinearCoeffVar.aux (d := d) v)

omit [Fintype F] [DecidableEq F] in
/-- The coded active-read final substitution is correct on encoding assignments
for each variable. -/
theorem linearActiveReadSubst_eval_encoding {d : ℕ} {Read Aux : Type}
    [DecidableEq Aux] (readPoint : Read → Fin d → F)
    (g : LDF F d 1) (auxEncoding : Aux → F)
    (v : LinearActiveReadVar Read Aux) :
    (linearActiveReadSubst (F := F) (Aux := Aux) readPoint v).eval
        (linearCoeffEncoding g auxEncoding) =
      linearActiveReadEncoding readPoint g auxEncoding v := by
  cases v with
  | inl r =>
      exact linearCoeffReadForm_eval_encoding g auxEncoding (readPoint r)
  | inr v =>
      simp [linearActiveReadSubst, linearActiveReadEncoding, linearCoeffEncoding,
        LinearCoeffVar.aux]

omit [Fintype F] [DecidableEq F] in
/-- The coded active-read final coefficient replacement preserves every finite
linear local-test/evaluator under the corresponding encoding assignment. -/
theorem LinearForm.subst_linearActiveReadSubst_eval_encoding {d : ℕ}
    {Read Aux : Type} [DecidableEq Aux] (readPoint : Read → Fin d → F)
    (g : LDF F d 1) (auxEncoding : Aux → F)
    (L : LinearForm F (LinearActiveReadVar Read Aux)) :
    (L.subst (linearActiveReadSubst (F := F) (Aux := Aux) readPoint)).eval
        (linearCoeffEncoding g auxEncoding) =
      L.eval (linearActiveReadEncoding readPoint g auxEncoding) := by
  rw [LinearForm.subst_eval]
  congr 1
  funext v
  exact linearActiveReadSubst_eval_encoding readPoint g auxEncoding v

omit [Fintype F] [DecidableEq F] in
/-- Replacing one coded active read by coefficient variables touches at most
`d + 1` final variables; replacing an auxiliary variable touches just that one
auxiliary variable. -/
theorem linearActiveReadSubst_support_card_le {d : ℕ} {Read Aux : Type}
    [DecidableEq Aux] (readPoint : Read → Fin d → F)
    (v : LinearActiveReadVar Read Aux) :
    (linearActiveReadSubst (F := F) (Aux := Aux) readPoint v).support.card ≤
      d + 1 := by
  cases v with
  | inl r =>
      exact linearCoeffReadForm_support_card_le (F := F) (Aux := Aux) (readPoint r)
  | inr v =>
      simp [linearActiveReadSubst, LinearCoeffVar.aux, LinearForm.varForm]

omit [Fintype F] [DecidableEq F] in
/-- Final active-read coefficient replacement expands the support of any
linear form by at most a factor of `d + 1`. This bounds the number of variables read by each
local-test and evaluator after the replacement of §4.6. -/
theorem LinearForm.subst_linearActiveReadSubst_support_card_le {d : ℕ}
    {Read Aux : Type} [DecidableEq Read] [DecidableEq Aux]
    (readPoint : Read → Fin d → F)
    (L : LinearForm F (LinearActiveReadVar Read Aux)) :
    (L.subst (linearActiveReadSubst (F := F) (Aux := Aux) readPoint)).support.card ≤
      L.support.card * (d + 1) :=
  L.subst_support_card_le
    (linearActiveReadSubst (F := F) (Aux := Aux) readPoint)
    (fun v _hv => linearActiveReadSubst_support_card_le readPoint v)

omit [Fintype F] [DecidableEq F] in
/-- The coordinate LDF `x ↦ xᵢ`, an LDF of degree at most `r` whenever `1 ≤ r`. -/
def LDF.coord {d r : ℕ} (hr : 1 ≤ r) (i : Fin d) : LDF F d r where
  poly := MvPolynomial.X i
  total_degree_le := by
    rw [MvPolynomial.totalDegree_X]
    exact hr

omit [Fintype F] [DecidableEq F] in
@[simp] theorem LDF.coord_eval {d r : ℕ} (hr : 1 ≤ r) (i : Fin d)
    (x : Fin d → F) :
    (LDF.coord (F := F) hr i).eval x = x i := by
  unfold LDF.coord LDF.eval
  simp

/-- A linear-form presentation of a DFKRS Definition 2.8 tuple reader. Its local tests and
evaluators are finite linear forms over an explicit representation-variable type `Var`.

The fields `encoding`, `encoding_accepts` and `encoding_evaluator` express completeness: every
LDF of degree at most `D.lowerDeg` on the base domain extends to an assignment of the
representation variables that every local reader accepts, and on which every evaluator returns
the value of the LDF at its target point. -/
structure ConcreteTupleReader (D : Domain F) (Rand : Type) (k : ℕ) where
  /-- Representation-variable type. -/
  Var : Type
  [varDecidableEq : DecidableEq Var]
  /-- The evaluated `k`-tuple of points in the base domain. -/
  xs : Fin k → (Fin D.dim → F)
  /-- The representation variable corresponding to an original domain-table
  point. Auxiliary representation variables are the remaining elements of `Var`. -/
  domainVar : (Fin D.dim → F) → Var
  /-- The local-test equations for a local reader. Each must evaluate to zero. -/
  localTests : Rand → List (LinearForm F Var)
  /-- The linear evaluator for each requested tuple coordinate. -/
  evaluators : Rand → Fin k → LinearForm F Var
  /-- Encoding assignment for a good low-degree function on the base domain. -/
  encoding : LDF F D.dim D.lowerDeg → Var → F
  /-- The encoding agrees with the encoded LDF on original domain variables. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      encoding f (domainVar x) = f.eval x
  /-- Every local test accepts an encoding assignment. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand),
      ∀ L ∈ localTests ω, L.eval (encoding f) = 0
  /-- Every evaluator returns the encoded LDF value at its target point. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k),
      (evaluators ω i).eval (encoding f) = f.eval (xs i)

attribute [instance] ConcreteTupleReader.varDecidableEq

namespace ConcreteTupleReader

variable {D : Domain F} {Rand : Type} {k : ℕ}

/-- The base-domain table induced by a representation assignment. -/
def domainAssignment (R : ConcreteTupleReader D Rand k) (A : R.Var → F) :
    D.Assignment :=
  fun x => A (R.domainVar x)

/-- A concrete local reader accepts when all of its linear local-test equations
vanish. -/
def accepts (R : ConcreteTupleReader D Rand k) (ω : Rand) (A : R.Var → F) : Prop :=
  ∀ L ∈ R.localTests ω, L.eval A = 0

/-- The value of the `i`th concrete evaluator. -/
def evaluator (R : ConcreteTupleReader D Rand k) (ω : Rand) (A : R.Var → F)
    (i : Fin k) : F :=
  (R.evaluators ω i).eval A

/-- Concrete Definition-2.8 erroneous local reader: it accepts the representation
assignment but its evaluator tuple is not realized by any `ρ`-permissible
upper-degree LDF for the induced base-domain table. -/
def isErroneous (R : ConcreteTupleReader D Rand k) (ω : Rand) (ρ : ℝ)
    (A : R.Var → F) : Prop :=
  R.accepts ω A ∧
    ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ (R.domainAssignment A) f →
      ∃ i, R.evaluator ω A i ≠ f.eval (R.xs i)

/-- Concrete `(ρ, ε)` soundness over representation assignments. -/
def isSound [Fintype Rand] (R : ConcreteTupleReader D Rand k) (ρ ε : ℝ) : Prop :=
  ∀ A : R.Var → F, Probability.eventProb (fun ω => R.isErroneous ω ρ A) ≤ ε

omit [Fintype F] in
/-- Encoding assignments satisfy every concrete local test. -/
theorem accepts_encoding (R : ConcreteTupleReader D Rand k)
    (f : LDF F D.dim D.lowerDeg) (ω : Rand) :
    R.accepts ω (R.encoding f) := by
  exact R.encoding_accepts f ω

omit [Fintype F] in
/-- Evaluators on an encoding assignment return the requested LDF values. -/
theorem evaluator_encoding (R : ConcreteTupleReader D Rand k)
    (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k) :
    R.evaluator ω (R.encoding f) i = f.eval (R.xs i) := by
  exact R.encoding_evaluator f ω i

omit [Fintype F] in
/-- The representation variables touched by one concrete fixed-tuple local
reader: all variables in its local-test equations and all variables in its
evaluator forms. -/
def localReaderSupport (R : ConcreteTupleReader D Rand k) (ω : Rand) : Finset R.Var :=
  LinearForm.listSupport (R.localTests ω) ∪
    (Finset.univ : Finset (Fin k)).biUnion fun i => (R.evaluators ω i).support

omit [Fintype F] in
/-- A concrete fixed-tuple local reader touches at most
`(test-count + tuple-width) * support-bound` representation variables. -/
theorem localReaderSupport_card_le (R : ConcreteTupleReader D Rand k)
    (ω : Rand) {testCount supportBound : ℕ}
    (hcount : (R.localTests ω).length ≤ testCount)
    (htests : ∀ L, L ∈ R.localTests ω → L.support.card ≤ supportBound)
    (hevals : ∀ i : Fin k, (R.evaluators ω i).support.card ≤ supportBound) :
    (R.localReaderSupport ω).card ≤ (testCount + k) * supportBound := by
  unfold localReaderSupport
  have htestUnion :
      (LinearForm.listSupport (R.localTests ω)).card ≤
        testCount * supportBound := by
    exact (LinearForm.listSupport_card_le_length_mul (R.localTests ω) htests).trans
      (Nat.mul_le_mul_right supportBound hcount)
  have hevalUnion :
      ((Finset.univ : Finset (Fin k)).biUnion
        (fun i => (R.evaluators ω i).support)).card ≤ k * supportBound := by
    calc
      ((Finset.univ : Finset (Fin k)).biUnion
          (fun i => (R.evaluators ω i).support)).card
          ≤ (Finset.univ : Finset (Fin k)).card * supportBound := by
            exact Finset.card_biUnion_le_card_mul
              (Finset.univ : Finset (Fin k))
              (fun i => (R.evaluators ω i).support)
              supportBound
              (fun i _hi => hevals i)
      _ = k * supportBound := by
            simp
  calc
    (LinearForm.listSupport (R.localTests ω) ∪
        (Finset.univ : Finset (Fin k)).biUnion
          (fun i => (R.evaluators ω i).support)).card
        ≤ (LinearForm.listSupport (R.localTests ω)).card +
            ((Finset.univ : Finset (Fin k)).biUnion
              (fun i => (R.evaluators ω i).support)).card := by
          exact Finset.card_union_le _ _
    _ ≤ testCount * supportBound + k * supportBound := by
          exact Nat.add_le_add htestUnion hevalUnion
    _ = (testCount + k) * supportBound := by
          rw [Nat.add_mul]

omit [Fintype F] in
/-- If the lower degree bound of the domain is at least one, the map from base-domain points to
representation variables is injective. This follows from the encoding guarantee applied to the
coordinate LDFs `LDF.coord`. -/
theorem domainVar_injective_of_one_le_lowerDeg (R : ConcreteTupleReader D Rand k)
    (hD : 1 ≤ D.lowerDeg) :
    Function.Injective R.domainVar := by
  intro x y hxy
  funext i
  calc
    x i = (LDF.coord (F := F) hD i).eval x := by
      rw [LDF.coord_eval]
    _ = R.encoding (LDF.coord (F := F) hD i) (R.domainVar x) := by
      rw [R.encoding_domain]
    _ = R.encoding (LDF.coord (F := F) hD i) (R.domainVar y) := by
      rw [hxy]
    _ = (LDF.coord (F := F) hD i).eval y := by
      rw [R.encoding_domain]
    _ = y i := by
      rw [LDF.coord_eval]

end ConcreteTupleReader

/-! ### Concrete readers whose target tuple depends on the generated conjunction

In Definition 2.8 a single LDF-reader evaluates one fixed tuple of points. In
Claim 3.4 the final plugged system ranges over many original equations; each
generated conjunction has its own tuple of domain points. `ConcreteTargetReader` has the same
linear-form presentation as `ConcreteTupleReader`, but its target tuple depends on the
conjunction (randomness) index.
-/

/-- A concrete tuple reader family whose queried tuple may depend on the
randomness/conjunction index. This is the paper's shape for the union of
all plugged Claim-3.4 conjunctions: each index `ω` carries its own local tests,
evaluators, and target points. -/
structure ConcreteTargetReader (D : Domain F) (Rand : Type) (k : ℕ) where
  /-- Representation-variable type. -/
  Var : Type
  [varDecidableEq : DecidableEq Var]
  /-- The evaluated `k`-tuple of points for this generated conjunction. -/
  xs : Rand → Fin k → (Fin D.dim → F)
  /-- The representation variable corresponding to an original domain-table
  point. Auxiliary representation variables are the remaining elements of `Var`. -/
  domainVar : (Fin D.dim → F) → Var
  /-- The local-test equations for a generated conjunction. -/
  localTests : Rand → List (LinearForm F Var)
  /-- The linear evaluator for each requested tuple coordinate. -/
  evaluators : Rand → Fin k → LinearForm F Var
  /-- Encoding assignment for a good low-degree function on the base domain. -/
  encoding : LDF F D.dim D.lowerDeg → Var → F
  /-- The encoding agrees with the encoded LDF on original domain variables. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      encoding f (domainVar x) = f.eval x
  /-- Every local test accepts an encoding assignment. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand),
      ∀ L ∈ localTests ω, L.eval (encoding f) = 0
  /-- Every evaluator returns the encoded LDF value at its target point. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k),
      (evaluators ω i).eval (encoding f) = f.eval (xs ω i)

attribute [instance] ConcreteTargetReader.varDecidableEq

namespace ConcreteTargetReader

variable {D : Domain F} {Rand : Type} {k : ℕ}

/-- The base-domain table induced by a representation assignment. -/
def domainAssignment (R : ConcreteTargetReader D Rand k) (A : R.Var → F) :
    D.Assignment :=
  fun x => A (R.domainVar x)

/-- A generated conjunction accepts when all of its linear local-test equations
vanish. -/
def accepts (R : ConcreteTargetReader D Rand k) (ω : Rand) (A : R.Var → F) : Prop :=
  ∀ L ∈ R.localTests ω, L.eval A = 0

/-- The value of the `i`th concrete evaluator for a generated conjunction. -/
def evaluator (R : ConcreteTargetReader D Rand k) (ω : Rand) (A : R.Var → F)
    (i : Fin k) : F :=
  (R.evaluators ω i).eval A

/-- Concrete Definition-2.8 erroneous local reader, with the target tuple
depending on `ω`. -/
def isErroneous (R : ConcreteTargetReader D Rand k) (ω : Rand) (ρ : ℝ)
    (A : R.Var → F) : Prop :=
  R.accepts ω A ∧
    ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ (R.domainAssignment A) f →
      ∃ i, R.evaluator ω A i ≠ f.eval (R.xs ω i)

/-- Concrete `(ρ, ε)` soundness over representation assignments for a
variable-target reader family. -/
def isSound [Fintype Rand] (R : ConcreteTargetReader D Rand k) (ρ ε : ℝ) : Prop :=
  ∀ A : R.Var → F, Probability.eventProb (fun ω => R.isErroneous ω ρ A) ≤ ε

omit [Fintype F] in
/-- Encoding assignments satisfy every concrete local test. -/
theorem accepts_encoding (R : ConcreteTargetReader D Rand k)
    (f : LDF F D.dim D.lowerDeg) (ω : Rand) :
    R.accepts ω (R.encoding f) := by
  exact R.encoding_accepts f ω

omit [Fintype F] in
/-- Evaluators on an encoding assignment return the requested LDF values. -/
theorem evaluator_encoding (R : ConcreteTargetReader D Rand k)
    (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k) :
    R.evaluator ω (R.encoding f) i = f.eval (R.xs ω i) := by
  exact R.encoding_evaluator f ω i

omit [Fintype F] in
/-- The representation variables touched by one variable-target local reader:
all variables in its local-test equations and all variables in its evaluator
forms. -/
def localReaderSupport (R : ConcreteTargetReader D Rand k) (ω : Rand) : Finset R.Var :=
  LinearForm.listSupport (R.localTests ω) ∪
    (Finset.univ : Finset (Fin k)).biUnion fun i => (R.evaluators ω i).support

omit [Fintype F] in
/-- A variable-target local reader touches at most
`(test-count + tuple-width) * support-bound` representation variables. -/
theorem localReaderSupport_card_le (R : ConcreteTargetReader D Rand k)
    (ω : Rand) {testCount supportBound : ℕ}
    (hcount : (R.localTests ω).length ≤ testCount)
    (htests : ∀ L, L ∈ R.localTests ω → L.support.card ≤ supportBound)
    (hevals : ∀ i : Fin k, (R.evaluators ω i).support.card ≤ supportBound) :
    (R.localReaderSupport ω).card ≤ (testCount + k) * supportBound := by
  unfold localReaderSupport
  have htestUnion :
      (LinearForm.listSupport (R.localTests ω)).card ≤
        testCount * supportBound := by
    exact (LinearForm.listSupport_card_le_length_mul (R.localTests ω) htests).trans
      (Nat.mul_le_mul_right supportBound hcount)
  have hevalUnion :
      ((Finset.univ : Finset (Fin k)).biUnion
        (fun i => (R.evaluators ω i).support)).card ≤ k * supportBound := by
    calc
      ((Finset.univ : Finset (Fin k)).biUnion
          (fun i => (R.evaluators ω i).support)).card
          ≤ (Finset.univ : Finset (Fin k)).card * supportBound := by
            exact Finset.card_biUnion_le_card_mul
              (Finset.univ : Finset (Fin k))
              (fun i => (R.evaluators ω i).support)
              supportBound
              (fun i _hi => hevals i)
      _ = k * supportBound := by
            simp
  calc
    (LinearForm.listSupport (R.localTests ω) ∪
        (Finset.univ : Finset (Fin k)).biUnion
          (fun i => (R.evaluators ω i).support)).card
        ≤ (LinearForm.listSupport (R.localTests ω)).card +
            ((Finset.univ : Finset (Fin k)).biUnion
              (fun i => (R.evaluators ω i).support)).card := by
          exact Finset.card_union_le _ _
    _ ≤ testCount * supportBound + k * supportBound := by
          exact Nat.add_le_add htestUnion hevalUnion
    _ = (testCount + k) * supportBound := by
          rw [Nat.add_mul]

end ConcreteTargetReader

namespace ConcreteTupleReader

variable {D : Domain F} {Rand : Type} {k : ℕ}

omit [Fintype F] in
/-- A fixed-tuple concrete reader, viewed as a variable-target concrete reader whose
target tuple is constant in the randomness. This turns the LDF-reader of Definition 3.2 for one
tuple into a reader of the form used in Claim 3.4. -/
def toTarget (R : ConcreteTupleReader D Rand k) :
    ConcreteTargetReader D Rand k where
  Var := R.Var
  varDecidableEq := inferInstanceAs (DecidableEq R.Var)
  xs := fun _ => R.xs
  domainVar := R.domainVar
  localTests := R.localTests
  evaluators := R.evaluators
  encoding := R.encoding
  encoding_domain := R.encoding_domain
  encoding_accepts := R.encoding_accepts
  encoding_evaluator := R.encoding_evaluator

omit [Fintype F] in
@[simp] theorem toTarget_xs (R : ConcreteTupleReader D Rand k) (ω : Rand) (i : Fin k) :
    R.toTarget.xs ω i = R.xs i := rfl

omit [Fintype F] in
@[simp] theorem toTarget_accepts (R : ConcreteTupleReader D Rand k)
    (ω : Rand) (A : R.Var → F) :
    R.toTarget.accepts ω A ↔ R.accepts ω A := by
  rfl

omit [Fintype F] in
@[simp] theorem toTarget_evaluator (R : ConcreteTupleReader D Rand k)
    (ω : Rand) (A : R.Var → F) (i : Fin k) :
    R.toTarget.evaluator ω A i = R.evaluator ω A i := rfl

omit [Fintype F] in
@[simp] theorem toTarget_domainAssignment (R : ConcreteTupleReader D Rand k)
    (A : R.Var → F) :
    R.toTarget.domainAssignment A = R.domainAssignment A := rfl

omit [Fintype F] in
@[simp] theorem toTarget_isErroneous (R : ConcreteTupleReader D Rand k)
    (ω : Rand) (ρ : ℝ) (A : R.Var → F) :
    R.toTarget.isErroneous ω ρ A ↔ R.isErroneous ω ρ A := by
  rfl

omit [Fintype F] in
/-- The fixed-tuple-to-target conversion preserves `(ρ, ε)`-soundness. -/
theorem toTarget_isSound [Fintype Rand] (R : ConcreteTupleReader D Rand k)
    {ρ ε : ℝ} (h : R.isSound ρ ε) :
    R.toTarget.isSound ρ ε := by
  intro A
  exact h A

omit [Fintype F] in
/-- Substitute the representation variables of a concrete tuple reader by
finite linear forms over a new representation-variable space.

The CR constructor uses this operation twice: composition replaces active-domain reads by inner
evaluator linear forms, and the final CR step replaces active linear-domain variables by
coefficient variables. The two hypotheses say that each original-domain variable is replaced by
the new original-domain variable, and that the encoding commutes with the substitution. -/
noncomputable def substVars
    {Var' : Type} [DecidableEq Var']
    (R : ConcreteTupleReader D Rand k)
    (domainVar' : (Fin D.dim → F) → Var')
    (σ : R.Var → LinearForm F Var')
    (hdomain : ∀ (A : Var' → F) (x : Fin D.dim → F),
      (σ (R.domainVar x)).eval A = A (domainVar' x))
    (encoding' : LDF F D.dim D.lowerDeg → Var' → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (v : R.Var),
      (σ v).eval (encoding' f) = R.encoding f v) :
    ConcreteTupleReader D Rand k where
  Var := Var'
  varDecidableEq := inferInstance
  xs := R.xs
  domainVar := domainVar'
  localTests := fun ω => (R.localTests ω).map fun L => L.subst σ
  evaluators := fun ω i => (R.evaluators ω i).subst σ
  encoding := encoding'
  encoding_domain := by
    intro f x
    rw [← hdomain (encoding' f) x, hencoding f (R.domainVar x)]
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ω L hL
    rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
    rw [LinearForm.subst_eval]
    have hA :
        (fun v : R.Var => (σ v).eval (encoding' f)) = R.encoding f := by
      funext v
      exact hencoding f v
    rw [hA]
    exact R.encoding_accepts f ω L₀ hL₀
  encoding_evaluator := by
    intro f ω i
    rw [LinearForm.subst_eval]
    have hA :
        (fun v : R.Var => (σ v).eval (encoding' f)) = R.encoding f := by
      funext v
      exact hencoding f v
    rw [hA]
    exact R.encoding_evaluator f ω i

omit [Fintype F] in
theorem substVars_domainAssignment
    {Var' : Type} [DecidableEq Var']
    (R : ConcreteTupleReader D Rand k)
    (domainVar' : (Fin D.dim → F) → Var')
    (σ : R.Var → LinearForm F Var')
    (hdomain : ∀ (A : Var' → F) (x : Fin D.dim → F),
      (σ (R.domainVar x)).eval A = A (domainVar' x))
    (encoding' : LDF F D.dim D.lowerDeg → Var' → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (v : R.Var),
      (σ v).eval (encoding' f) = R.encoding f v)
    (A : Var' → F) :
    R.domainAssignment (fun v => (σ v).eval A) =
      (R.substVars domainVar' σ hdomain encoding' hencoding).domainAssignment A := by
  funext x
  unfold ConcreteTupleReader.domainAssignment substVars
  exact hdomain A x

omit [Fintype F] in
/-- Erroneous substituted local readers pull back to erroneous original local
readers under the induced representation assignment. -/
theorem substVars_isErroneous_imp
    {Var' : Type} [DecidableEq Var']
    (R : ConcreteTupleReader D Rand k)
    (domainVar' : (Fin D.dim → F) → Var')
    (σ : R.Var → LinearForm F Var')
    (hdomain : ∀ (A : Var' → F) (x : Fin D.dim → F),
      (σ (R.domainVar x)).eval A = A (domainVar' x))
    (encoding' : LDF F D.dim D.lowerDeg → Var' → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (v : R.Var),
      (σ v).eval (encoding' f) = R.encoding f v)
    (A : Var' → F) (ω : Rand) (ρ : ℝ) :
    (R.substVars domainVar' σ hdomain encoding' hencoding).isErroneous ω ρ A →
      R.isErroneous ω ρ (fun v => (σ v).eval A) := by
  classical
  intro herr
  let RS := R.substVars domainVar' σ hdomain encoding' hencoding
  have hdom :
      R.domainAssignment (fun v => (σ v).eval A) = RS.domainAssignment A :=
    R.substVars_domainAssignment domainVar' σ hdomain encoding' hencoding A
  refine ⟨?_, ?_⟩
  · intro L hL
    have hsubst : L.subst σ ∈ RS.localTests ω := by
      unfold RS substVars
      exact List.mem_map.mpr ⟨L, hL, rfl⟩
    have hzero := herr.1 (L.subst σ) hsubst
    exact (LinearForm.subst_eval L σ A).symm.trans hzero
  · intro f hperm
    have hperm' : D.IsPermissible ρ (RS.domainAssignment A) f := by
      rw [← hdom]
      exact hperm
    obtain ⟨i, hi⟩ := herr.2 f hperm'
    refine ⟨i, ?_⟩
    intro hmatch
    apply hi
    simpa [RS, substVars, ConcreteTupleReader.evaluator, LinearForm.subst_eval] using hmatch

omit [Fintype F] in
/-- Concrete reader soundness is preserved by representation-variable
substitution. -/
theorem substVars_isSound
    {Var' : Type} [DecidableEq Var'] [Fintype Rand]
    (R : ConcreteTupleReader D Rand k)
    (domainVar' : (Fin D.dim → F) → Var')
    (σ : R.Var → LinearForm F Var')
    (hdomain : ∀ (A : Var' → F) (x : Fin D.dim → F),
      (σ (R.domainVar x)).eval A = A (domainVar' x))
    (encoding' : LDF F D.dim D.lowerDeg → Var' → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (v : R.Var),
      (σ v).eval (encoding' f) = R.encoding f v)
    {ρ ε : ℝ} (hsound : R.isSound ρ ε) :
    (R.substVars domainVar' σ hdomain encoding' hencoding).isSound ρ ε := by
  intro A
  exact (Probability.eventProb_mono
    (fun ω h =>
      R.substVars_isErroneous_imp
        domainVar' σ hdomain encoding' hencoding A ω ρ h)).trans
    (hsound (fun v => (σ v).eval A))

/-! ### Final CR coefficient replacement for active linear reads

The last step of the composition-recursion constructor, DFKRS Section 4.6,
replaces the remaining active linear domain `G` by its coefficient variables.
The local readers before this step contain active point reads `G[u]` and
auxiliary representation variables. The definitions below give that
pre-final reader syntax and finalize it using `substVars`.
-/

/-- Linear-form syntax of a CR reader for one active linear domain, before the final coefficient
replacement. The active-read variables are coded by `Read` and interpreted as points
`readPoint r : F^d`; the auxiliary variables hold the original base-domain table and the other
representation variables produced earlier in the CR construction.

The encoding fields express completeness for this syntax. `finalize` turns it into a
`ConcreteTupleReader` over the variables `G⁰, G¹, ..., Gᵈ` plus the same auxiliary
variables. -/
structure LinearActiveReadTupleData (D : Domain F) (Rand : Type) (k d : ℕ)
    (Read Aux : Type) where
  /-- The tuple of base-domain points evaluated by this reader. -/
  xs : Fin k → (Fin D.dim → F)
  /-- Interpretation of an active read code as a point of the linear active
  domain. -/
  readPoint : Read → Fin d → F
  /-- Original base-domain table variables are represented among the auxiliary
  variables. -/
  domainVarAux : (Fin D.dim → F) → Aux
  /-- Local-test equations before coefficient replacement. -/
  localTests : Rand → List (LinearForm F (LinearActiveReadVar Read Aux))
  /-- Evaluator forms before coefficient replacement. -/
  evaluators : Rand → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  /-- The good-assignment encoding of the active linear domain. -/
  activeEncoding : LDF F D.dim D.lowerDeg → LDF F d 1
  /-- The good-assignment encoding of the auxiliary representation variables. -/
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  /-- Auxiliary domain-table variables agree with the encoded base LDF. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  /-- Every pre-final local test accepts the active/auxiliary encoding. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand),
      ∀ L ∈ localTests ω,
        L.eval (linearActiveReadEncoding readPoint (activeEncoding f) (auxEncoding f)) = 0
  /-- Every pre-final evaluator returns the requested base-domain value under
  the active/auxiliary encoding. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k),
      (evaluators ω i).eval
          (linearActiveReadEncoding readPoint (activeEncoding f) (auxEncoding f)) =
        f.eval (xs i)

namespace LinearActiveReadTupleData

variable {d : ℕ} {Read Aux : Type} [DecidableEq Read] [DecidableEq Aux]

omit [Fintype F] in
/-- View a pre-final active-read CR reader as an ordinary concrete tuple reader
whose variables are active point-read variables plus auxiliaries. -/
def toActiveReader
    (R : LinearActiveReadTupleData D Rand k d Read Aux) :
    ConcreteTupleReader D Rand k where
  Var := LinearActiveReadVar Read Aux
  varDecidableEq := inferInstance
  xs := R.xs
  domainVar := fun x => LinearActiveReadVar.aux (Read := Read) (R.domainVarAux x)
  localTests := R.localTests
  evaluators := R.evaluators
  encoding := fun f =>
    linearActiveReadEncoding R.readPoint (R.activeEncoding f) (R.auxEncoding f)
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f ω i

omit [Fintype F] in
/-- The assignments on which the pre-final active reader is required to be sound: the active-read
variables are the values `g (readPoint r)` of one degree-`≤ 1` LDF `g`, while the auxiliary
variables are arbitrary. -/
def ActiveAssignment
    (R : LinearActiveReadTupleData D Rand k d Read Aux)
    (A : LinearActiveReadVar Read Aux → F) : Prop :=
  ∃ (g : LDF F d 1) (aux : Aux → F),
    ∀ v, A v = linearActiveReadEncoding R.readPoint g aux v

omit [Fintype F] in
/-- Restricted pre-final soundness for the active-reader syntax of §4:
soundness is required only on assignments whose active table is a linear LDF. -/
def ActiveSound [Fintype Rand]
    (R : LinearActiveReadTupleData D Rand k d Read Aux) (ρ ε : ℝ) : Prop :=
  ∀ A : LinearActiveReadVar Read Aux → F,
    R.ActiveAssignment A →
      Probability.eventProb (fun ω => R.toActiveReader.isErroneous ω ρ A) ≤ ε

omit [Fintype F] in
/-- Finalize a pre-final active-read CR reader by replacing every active read
`G[u]` with the coefficient-reader form
`G⁰ + ∑ᵢ Gⁱ uᵢ`. The resulting reader has only coefficient variables for the
final linear active domain, plus the auxiliary representation variables. -/
noncomputable def finalize
    (R : LinearActiveReadTupleData D Rand k d Read Aux) :
    ConcreteTupleReader D Rand k :=
  R.toActiveReader.substVars
    (fun x => LinearCoeffVar.aux (d := d) (R.domainVarAux x))
    (linearActiveReadSubst (F := F) (Aux := Aux) R.readPoint)
    (by
      intro A x
      simp [toActiveReader, linearActiveReadSubst, LinearActiveReadVar.aux,
        LinearCoeffVar.aux])
    (fun f => linearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
    (by
      intro f v
      exact linearActiveReadSubst_eval_encoding R.readPoint
        (R.activeEncoding f) (R.auxEncoding f) v)

omit [Fintype F] in
/-- The finalized reader has the same target tuple as the pre-final active-read
reader. -/
@[simp] theorem finalize_xs
    (R : LinearActiveReadTupleData D Rand k d Read Aux) (i : Fin k) :
    R.finalize.xs i = R.xs i := rfl

omit [Fintype F] in
/-- The final §4.6 coefficient replacement does not change how many
local-test equations each local reader carries. -/
@[simp] theorem finalize_localTests_length
    (R : LinearActiveReadTupleData D Rand k d Read Aux) (ω : Rand) :
    (R.finalize.localTests ω).length = (R.localTests ω).length := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader
  simp

omit [Fintype F] in
/-- Final coefficient replacement preserves `(ρ, ε)`-soundness: if the pre-final reader
`R.toActiveReader` is sound, so is `R.finalize`. This is the soundness step at the end of the CR
construction of Section 4.6. -/
theorem finalize_isSound [Fintype Rand]
    (R : LinearActiveReadTupleData D Rand k d Read Aux)
    {ρ ε : ℝ} (hsound : R.toActiveReader.isSound ρ ε) :
    R.finalize.isSound ρ ε := by
  unfold finalize
  exact R.toActiveReader.substVars_isSound
    (fun x => LinearCoeffVar.aux (d := d) (R.domainVarAux x))
    (linearActiveReadSubst (F := F) (Aux := Aux) R.readPoint)
    (by
      intro A x
      simp [toActiveReader, linearActiveReadSubst, LinearActiveReadVar.aux,
        LinearCoeffVar.aux])
    (fun f => linearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
    (by
      intro f v
      exact linearActiveReadSubst_eval_encoding R.readPoint
        (R.activeEncoding f) (R.auxEncoding f) v)
    hsound

omit [Fintype F] [DecidableEq Read] in
/-- Every final coefficient assignment induces an allowed pre-final active
assignment: the coefficient block is interpreted as the corresponding affine
linear LDF. -/
theorem activeAssignment_of_coeffAssignment
    (R : LinearActiveReadTupleData D Rand k d Read Aux)
    (A : LinearCoeffVar d Aux → F) :
    R.ActiveAssignment
      (fun v => (linearActiveReadSubst (F := F) (Aux := Aux) R.readPoint v).eval A) := by
  refine ⟨affineLinearLDF (fun oi => A (LinearCoeffVar.coeff (Aux := Aux) oi)),
    fun v => A (LinearCoeffVar.aux (d := d) v), ?_⟩
  intro v
  cases v with
  | inl r =>
      exact
        (LinearForm.coeffReadForm_eval_affineLinearLDF
          (LinearCoeffVar.coeff (Aux := Aux)) (R.readPoint r) A)
  | inr v =>
      simp [linearActiveReadSubst, linearActiveReadEncoding, LinearCoeffVar.aux]

omit [Fintype F] in
/-- The final §4.6 coefficient replacement turns restricted pre-final active
soundness into ordinary concrete-reader soundness. As in the paper,
arbitrary coefficient assignments become linear active-domain
assignments before applying the pre-final soundness theorem. -/
theorem finalize_isSound_of_activeSound [Fintype Rand]
    (R : LinearActiveReadTupleData D Rand k d Read Aux)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε) :
    R.finalize.isSound ρ ε := by
  unfold finalize
  intro A
  exact (Probability.eventProb_mono
    (fun ω h =>
      R.toActiveReader.substVars_isErroneous_imp
        (fun x => LinearCoeffVar.aux (d := d) (R.domainVarAux x))
        (linearActiveReadSubst (F := F) (Aux := Aux) R.readPoint)
        (by
          intro A x
          simp [toActiveReader, linearActiveReadSubst, LinearActiveReadVar.aux,
            LinearCoeffVar.aux])
        (fun f => linearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
        (by
          intro f v
          exact linearActiveReadSubst_eval_encoding R.readPoint
            (R.activeEncoding f) (R.auxEncoding f) v)
        A ω ρ h)).trans
    (hsound
      (fun v => (linearActiveReadSubst (F := F) (Aux := Aux) R.readPoint v).eval A)
      (R.activeAssignment_of_coeffAssignment A))

omit [Fintype F] in
/-- If every pre-final local-test equation touches at most `a` active/auxiliary
variables, then after the final §4.6 coefficient replacement it touches at most
`a * (d + 1)` final variables. -/
theorem finalize_localTest_support_card_le
    (R : LinearActiveReadTupleData D Rand k d Read Aux) {a : ℕ}
    (hpre : ∀ (ω : Rand) (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests ω → L.support.card ≤ a)
    {ω : Rand} {L : LinearForm F (LinearCoeffVar d Aux)}
    (hL : L ∈ R.finalize.localTests ω) :
    L.support.card ≤ a * (d + 1) := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader at hL
  rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
  exact (LinearForm.subst_linearActiveReadSubst_support_card_le R.readPoint L₀).trans
    (Nat.mul_le_mul_right (d + 1) (hpre ω L₀ hL₀))

omit [Fintype F] in
/-- If every pre-final evaluator touches at most `a` active/auxiliary
variables, then after the final §4.6 coefficient replacement it touches at most
`a * (d + 1)` final variables. -/
theorem finalize_evaluator_support_card_le
    (R : LinearActiveReadTupleData D Rand k d Read Aux) {a : ℕ}
    (hpre : ∀ (ω : Rand) (i : Fin k),
      (R.evaluators ω i).support.card ≤ a)
    (ω : Rand) (i : Fin k) :
    (R.finalize.evaluators ω i).support.card ≤ a * (d + 1) := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader
  exact (LinearForm.subst_linearActiveReadSubst_support_card_le R.readPoint
    (R.evaluators ω i)).trans
    (Nat.mul_le_mul_right (d + 1) (hpre ω i))

end LinearActiveReadTupleData

/-! ### Shared families of final active-read readers

For Claim 3.4 the CR constructor is run for many tuples, one per generated
equation, but these readers are assembled into a single representation space.
The final §4.6 coefficient replacement has a particularly simple shared space:
the variables are the coefficient variables of the final active linear domain
plus shared auxiliary variables.
-/

/-- A family, indexed by equations `Eq`, of pre-final active-read tuple readers sharing the same
auxiliary variables, active-linear encoding, and base-domain table variables. The equation
index chooses the target tuple, active-read chart, local tests, and evaluators.

This is the form of the reader family of Claim 3.4 just before the final §4.6 coefficient
replacement. -/
structure SharedLinearActiveReadTupleFamily (D : Domain F) (Eq Local : Type)
    (k d : ℕ) (Read Aux : Type) where
  /-- The tuple of base-domain points evaluated by the reader for an equation. -/
  xs : Eq → Fin k → (Fin D.dim → F)
  /-- Interpretation of active read codes for each equation. -/
  readPoint : Eq → Read → Fin d → F
  /-- Shared original base-domain table variables among the auxiliary variables. -/
  domainVarAux : (Fin D.dim → F) → Aux
  /-- Pre-final local-test equations. -/
  localTests : Eq → Local → List (LinearForm F (LinearActiveReadVar Read Aux))
  /-- Pre-final evaluator forms. -/
  evaluators : Eq → Local → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  /-- Shared encoding of the active linear domain for a good assignment. -/
  activeEncoding : LDF F D.dim D.lowerDeg → LDF F d 1
  /-- Shared encoding of the auxiliary variables for a good assignment. -/
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  /-- Shared auxiliary domain-table variables agree with the encoded base LDF. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  /-- Every pre-final local test accepts the shared active/auxiliary encoding. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local),
      ∀ L ∈ localTests e ω,
        L.eval
          (linearActiveReadEncoding (readPoint e) (activeEncoding f) (auxEncoding f)) = 0
  /-- Every pre-final evaluator returns the requested base-domain value under
  the shared active/auxiliary encoding. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local) (i : Fin k),
      (evaluators e ω i).eval
          (linearActiveReadEncoding (readPoint e) (activeEncoding f) (auxEncoding f)) =
        f.eval (xs e i)

namespace SharedLinearActiveReadTupleFamily

variable {Eq Local : Type} {d : ℕ} {Read Aux : Type}
variable [DecidableEq Read] [DecidableEq Aux]

omit [Fintype F] in
/-- Extract the fixed-tuple pre-final active reader for one equation. -/
def toData (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) : LinearActiveReadTupleData D Local k d Read Aux where
  xs := R.xs e
  readPoint := R.readPoint e
  domainVarAux := R.domainVarAux
  localTests := R.localTests e
  evaluators := R.evaluators e
  activeEncoding := R.activeEncoding
  auxEncoding := R.auxEncoding
  encoding_domain := R.encoding_domain
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f e ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f e ω i

omit [Fintype F] in
/-- Finalized concrete reader for one equation in a shared active-read family. -/
noncomputable def finalizedReader
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) : ConcreteTupleReader D Local k :=
  (R.toData e).finalize

omit [Fintype F] in
/-- The finalized reader preserves the equation's target tuple. -/
@[simp] theorem finalizedReader_xs
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) (i : Fin k) :
    (R.finalizedReader e).xs i = R.xs e i := rfl

omit [Fintype F] in
/-- Shared-family version of local-test count preservation under the final
§4.6 coefficient replacement. -/
@[simp] theorem finalizedReader_localTests_length
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) (ω : Local) :
    ((R.finalizedReader e).localTests ω).length =
      (R.localTests e ω).length := by
  exact (R.toData e).finalize_localTests_length ω

omit [Fintype F] in
/-- Finalized readers in a shared active-read family use the shared auxiliary
domain-table variable embedded into the final coefficient-variable space. -/
@[simp] theorem finalizedReader_domainVar
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) (x : Fin D.dim → F) :
    (R.finalizedReader e).domainVar x =
      LinearCoeffVar.aux (d := d) (R.domainVarAux x) := rfl

omit [Fintype F] in
/-- The finalized reader's encoding is the shared final coefficient
encoding. -/
@[simp] theorem finalizedReader_encoding
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    (e : Eq) (f : LDF F D.dim D.lowerDeg) :
    (R.finalizedReader e).encoding f =
      linearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f) := rfl

omit [Fintype F] in
/-- Final coefficient replacement preserves soundness for each reader in a
shared active-read family. -/
theorem finalizedReader_isSound [Fintype Local]
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    {ρ ε : ℝ}
    (hsound : ∀ e : Eq, (R.toData e).toActiveReader.isSound ρ ε)
    (e : Eq) :
    (R.finalizedReader e).isSound ρ ε :=
  (R.toData e).finalize_isSound (hsound e)

omit [Fintype F] in
/-- Shared-family version of the final §4.6 soundness transfer:
restricted pre-final active soundness suffices for ordinary finalized
soundness. -/
theorem finalizedReader_isSound_of_activeSound [Fintype Local]
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux)
    {ρ ε : ℝ}
    (hsound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε)
    (e : Eq) :
    (R.finalizedReader e).isSound ρ ε :=
  (R.toData e).finalize_isSound_of_activeSound (hsound e)

omit [Fintype F] in
/-- Shared-family version of the final §4.6 local-test access bound. -/
theorem finalizedReader_localTest_support_card_le
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux) {a : ℕ}
    (hpre : ∀ (e : Eq) (ω : Local)
      (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests e ω → L.support.card ≤ a)
    {e : Eq} {ω : Local} {L : LinearForm F (LinearCoeffVar d Aux)}
    (hL : L ∈ (R.finalizedReader e).localTests ω) :
    L.support.card ≤ a * (d + 1) :=
  (R.toData e).finalize_localTest_support_card_le
    (fun ω L hL => hpre e ω L hL) hL

omit [Fintype F] in
/-- Shared-family version of the final §4.6 evaluator access bound. -/
theorem finalizedReader_evaluator_support_card_le
    (R : SharedLinearActiveReadTupleFamily D Eq Local k d Read Aux) {a : ℕ}
    (hpre : ∀ (e : Eq) (ω : Local) (i : Fin k),
      (R.evaluators e ω i).support.card ≤ a)
    (e : Eq) (ω : Local) (i : Fin k) :
    ((R.finalizedReader e).evaluators ω i).support.card ≤ a * (d + 1) :=
  (R.toData e).finalize_evaluator_support_card_le
    (fun ω i => hpre e ω i) ω i

end SharedLinearActiveReadTupleFamily

/-! ### Final CR coefficient replacement for many active linear domains

In the CR constructor the last restricted reader generally still has
many active linear domains. Section 4.6 introduces coefficient variables
`G⁰, G¹, ..., Gᵈ` for each active domain `G`. The single-active-domain
version above serves small local readers; the CR constructor of the paper
uses the multi-active-domain syntax below.
-/

/-- Final coefficient variables for many active linear domains: either a
coefficient of an active domain `G`, indexed by `Option (Fin d)`, or a shared
auxiliary representation variable. -/
abbrev MultiLinearCoeffVar (d : ℕ) (Act Aux : Type) : Type :=
  (Act × Option (Fin d)) ⊕ Aux

namespace MultiLinearCoeffVar

omit [Fintype F] in
/-- The coefficient variable `G^oi` for active domain `G`. -/
def coeff {d : ℕ} {Act Aux : Type} (G : Act) (oi : Option (Fin d)) :
    MultiLinearCoeffVar d Act Aux :=
  Sum.inl (G, oi)

omit [Fintype F] in
/-- Shared auxiliary representation variable. -/
def aux {d : ℕ} {Act Aux : Type} (v : Aux) :
    MultiLinearCoeffVar d Act Aux :=
  Sum.inr v

end MultiLinearCoeffVar

omit [Fintype F] [DecidableEq F] in
/-- Encoding assignment after final coefficient replacement for many active
linear domains. The coefficient variables of each active domain are filled with
the coefficients of its degree-`≤ 1` LDF. -/
def multiLinearCoeffEncoding {d : ℕ} {Act Aux : Type}
    (activeEncoding : Act → LDF F d 1) (auxEncoding : Aux → F) :
    MultiLinearCoeffVar d Act Aux → F
  | Sum.inl (G, oi) => linearLDFCoeff (activeEncoding G) oi
  | Sum.inr v => auxEncoding v

/-- Pre-final active-read assignment for many active linear domains. Each read
code chooses an active domain and a point in that domain. -/
def multiLinearActiveReadEncoding {d : ℕ} {Act Read Aux : Type}
    (readAct : Read → Act) (readPoint : Read → Fin d → F)
    (activeEncoding : Act → LDF F d 1) (auxEncoding : Aux → F) :
    LinearActiveReadVar Read Aux → F
  | Sum.inl r => (activeEncoding (readAct r)).eval (readPoint r)
  | Sum.inr v => auxEncoding v

/-- Final §4.6 substitution for many active linear domains: the active read
`G[u]` is replaced by `G⁰ + ∑ᵢ Gⁱ uᵢ`, with coefficient variables belonging to
the read's active domain. -/
noncomputable def multiLinearActiveReadSubst {d : ℕ} {Act Read Aux : Type}
    [DecidableEq Act] [DecidableEq Aux]
    (readAct : Read → Act) (readPoint : Read → Fin d → F) :
    LinearActiveReadVar Read Aux →
      LinearForm F (MultiLinearCoeffVar d Act Aux)
  | Sum.inl r =>
      LinearForm.coeffReadForm
        (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (readAct r) oi)
        (readPoint r)
  | Sum.inr v =>
      LinearForm.varForm (F := F) (MultiLinearCoeffVar.aux (d := d) (Act := Act) v)

omit [Fintype F] [DecidableEq F] in
/-- The multi-active-domain final substitution evaluates to the pre-final
active-read assignment under the corresponding coefficient encoding. -/
theorem multiLinearActiveReadSubst_eval_encoding {d : ℕ}
    {Act Read Aux : Type} [DecidableEq Act] [DecidableEq Aux]
    (readAct : Read → Act) (readPoint : Read → Fin d → F)
    (activeEncoding : Act → LDF F d 1) (auxEncoding : Aux → F)
    (v : LinearActiveReadVar Read Aux) :
    (multiLinearActiveReadSubst (F := F) readAct readPoint v).eval
        (multiLinearCoeffEncoding activeEncoding auxEncoding) =
      multiLinearActiveReadEncoding readAct readPoint activeEncoding auxEncoding v := by
  cases v with
  | inl r =>
      change
        (LinearForm.coeffReadForm
          (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (readAct r) oi)
          (readPoint r)).eval (multiLinearCoeffEncoding activeEncoding auxEncoding) =
            (activeEncoding (readAct r)).eval (readPoint r)
      exact LinearForm.coeffReadForm_eval_linearLDF_coeffs
        (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (readAct r) oi)
        (activeEncoding (readAct r)) (readPoint r)
        (multiLinearCoeffEncoding activeEncoding auxEncoding)
        (by intro oi; rfl)
  | inr v =>
      change
        (LinearForm.varForm (F := F)
          (MultiLinearCoeffVar.aux (d := d) (Act := Act) v)).eval
            (multiLinearCoeffEncoding activeEncoding auxEncoding) = auxEncoding v
      rw [LinearForm.varForm_eval]
      rfl

omit [Fintype F] [DecidableEq F] in
/-- Each variable substituted in the multi-active-domain final §4.6 step
touches at most `d + 1` final variables. -/
theorem multiLinearActiveReadSubst_support_card_le {d : ℕ}
    {Act Read Aux : Type} [DecidableEq Act] [DecidableEq Aux]
    (readAct : Read → Act) (readPoint : Read → Fin d → F)
    (v : LinearActiveReadVar Read Aux) :
    (multiLinearActiveReadSubst (F := F) (Aux := Aux) readAct readPoint v).support.card ≤
      d + 1 := by
  cases v with
  | inl r =>
      change
        (LinearForm.coeffReadForm
          (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (readAct r) oi)
          (readPoint r)).support.card ≤ d + 1
      exact LinearForm.coeffReadForm_support_card_le
        (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (readAct r) oi)
        (readPoint r)
  | inr v =>
      change
        (LinearForm.varForm (F := F)
          (MultiLinearCoeffVar.aux (d := d) (Act := Act) v)).support.card ≤ d + 1
      simp [LinearForm.varForm]

omit [Fintype F] [DecidableEq F] in
/-- Support growth bound for substituting many-active-domain linear reads. -/
theorem LinearForm.subst_multiLinearActiveReadSubst_support_card_le {d : ℕ}
    {Act Read Aux : Type} [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux]
    (readAct : Read → Act) (readPoint : Read → Fin d → F)
    (L : LinearForm F (LinearActiveReadVar Read Aux)) :
    (L.subst (multiLinearActiveReadSubst (F := F) (Aux := Aux) readAct readPoint)).support.card ≤
      L.support.card * (d + 1) :=
  L.subst_support_card_le
    (multiLinearActiveReadSubst (F := F) (Aux := Aux) readAct readPoint)
    (fun v _hv => multiLinearActiveReadSubst_support_card_le readAct readPoint v)

/-! #### Pre-final readers with many active linear domains -/

/-- Linear-form syntax of a pre-final CR reader with many active linear domains. The
read code identifies both the active domain and the point read in that domain;
the final §4.6 step introduces one coefficient vector for each active domain. -/
structure MultiLinearActiveReadTupleData (D : Domain F) (Rand : Type)
    (k d : ℕ) (Act Read Aux : Type) where
  /-- The tuple of base-domain points evaluated by this reader. -/
  xs : Fin k → (Fin D.dim → F)
  /-- The active domain used by a pre-final read code. -/
  readAct : Read → Act
  /-- The point of that active domain read by the code. -/
  readPoint : Read → Fin d → F
  /-- Original base-domain table variables are represented among auxiliaries. -/
  domainVarAux : (Fin D.dim → F) → Aux
  /-- Local-test equations before coefficient replacement. -/
  localTests : Rand → List (LinearForm F (LinearActiveReadVar Read Aux))
  /-- Evaluator forms before coefficient replacement. -/
  evaluators : Rand → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  /-- Encoding of every active linear domain for a good assignment. -/
  activeEncoding : LDF F D.dim D.lowerDeg → Act → LDF F d 1
  /-- Encoding of the auxiliary variables for a good assignment. -/
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  /-- Auxiliary domain-table variables agree with the encoded base LDF. -/
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  /-- Every pre-final local test accepts the active/auxiliary encoding. -/
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand),
      ∀ L ∈ localTests ω,
        L.eval
          (multiLinearActiveReadEncoding readAct readPoint (activeEncoding f) (auxEncoding f)) = 0
  /-- Every pre-final evaluator returns the requested base-domain value. -/
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (ω : Rand) (i : Fin k),
      (evaluators ω i).eval
          (multiLinearActiveReadEncoding readAct readPoint (activeEncoding f) (auxEncoding f)) =
        f.eval (xs i)

namespace MultiLinearActiveReadTupleData

variable {d : ℕ} {Act Read Aux : Type}
variable [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux]

/-- View a pre-final many-active-domain CR reader as an ordinary concrete
tuple reader over active-read variables plus auxiliaries. -/
def toActiveReader
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) :
    ConcreteTupleReader D Rand k where
  Var := LinearActiveReadVar Read Aux
  varDecidableEq := inferInstance
  xs := R.xs
  domainVar := fun x => LinearActiveReadVar.aux (Read := Read) (R.domainVarAux x)
  localTests := R.localTests
  evaluators := R.evaluators
  encoding := fun f =>
    multiLinearActiveReadEncoding R.readAct R.readPoint (R.activeEncoding f) (R.auxEncoding f)
  encoding_domain := by
    intro f x
    exact R.encoding_domain f x
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f ω i

omit [Fintype F] in
/-- The assignments on which the pre-final many-active reader is required to be sound: on the
reads of each active domain the assignment is the table of one degree-`≤ 1` LDF, while auxiliary
variables are arbitrary. -/
def ActiveAssignment
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux)
    (A : LinearActiveReadVar Read Aux → F) : Prop :=
  ∃ (active : Act → LDF F d 1) (aux : Aux → F),
    ∀ v, A v = multiLinearActiveReadEncoding R.readAct R.readPoint active aux v

omit [Fintype F] in
/-- Restricted pre-final soundness for the many-active-domain syntax used by
the CR constructor. -/
def ActiveSound [Fintype Rand]
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) (ρ ε : ℝ) : Prop :=
  ∀ A : LinearActiveReadVar Read Aux → F,
    R.ActiveAssignment A →
      Probability.eventProb (fun ω => R.toActiveReader.isErroneous ω ρ A) ≤ ε

/-- Finalize a many-active-domain pre-final CR reader by replacing each active
read `G[u]` with the coefficient-reader form for that active domain. -/
noncomputable def finalize
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) :
    ConcreteTupleReader D Rand k :=
  R.toActiveReader.substVars
    (fun x => MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
    (multiLinearActiveReadSubst (F := F) (Aux := Aux) R.readAct R.readPoint)
    (by
      intro A x
      change
        (LinearForm.varForm (F := F)
          (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))).eval A =
            A (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
      rw [LinearForm.varForm_eval])
    (fun f => multiLinearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
    (by
      intro f v
      exact multiLinearActiveReadSubst_eval_encoding R.readAct R.readPoint
        (R.activeEncoding f) (R.auxEncoding f) v)

omit [Fintype F] in
@[simp] theorem finalize_xs
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) (i : Fin k) :
    R.finalize.xs i = R.xs i := rfl

omit [Fintype F] in
@[simp] theorem finalize_localTests_length
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) (ω : Rand) :
    (R.finalize.localTests ω).length = (R.localTests ω).length := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader
  simp

omit [Fintype F] in
/-- Final coefficient replacement preserves concrete reader soundness for
many active linear domains. -/
theorem finalize_isSound [Fintype Rand]
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux)
    {ρ ε : ℝ} (hsound : R.toActiveReader.isSound ρ ε) :
    R.finalize.isSound ρ ε := by
  unfold finalize
  exact R.toActiveReader.substVars_isSound
    (fun x => MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
    (multiLinearActiveReadSubst (F := F) (Aux := Aux) R.readAct R.readPoint)
    (by
      intro A x
      change
        (LinearForm.varForm (F := F)
          (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))).eval A =
            A (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
      rw [LinearForm.varForm_eval])
    (fun f => multiLinearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
    (by
      intro f v
      exact multiLinearActiveReadSubst_eval_encoding R.readAct R.readPoint
        (R.activeEncoding f) (R.auxEncoding f) v)
    hsound

omit [Fintype F] [DecidableEq Read] in
/-- Every final coefficient assignment induces an allowed pre-final
many-active-domain assignment by interpreting each coefficient block as its
affine linear LDF. -/
theorem activeAssignment_of_coeffAssignment
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux)
    (A : MultiLinearCoeffVar d Act Aux → F) :
    R.ActiveAssignment
      (fun v =>
        (multiLinearActiveReadSubst (F := F) (Aux := Aux) R.readAct R.readPoint v).eval A) := by
  refine ⟨fun G =>
      affineLinearLDF (fun oi => A (MultiLinearCoeffVar.coeff (Aux := Aux) G oi)),
    fun v => A (MultiLinearCoeffVar.aux (d := d) (Act := Act) v), ?_⟩
  intro v
  cases v with
  | inl r =>
      exact
        LinearForm.coeffReadForm_eval_affineLinearLDF
          (fun oi => MultiLinearCoeffVar.coeff (Aux := Aux) (R.readAct r) oi)
          (R.readPoint r) A
  | inr v =>
      simp [multiLinearActiveReadSubst, multiLinearActiveReadEncoding,
        MultiLinearCoeffVar.aux]

omit [Fintype F] in
/-- The final §4.6 coefficient replacement turns restricted many-active
pre-final soundness into ordinary concrete-reader soundness. -/
theorem finalize_isSound_of_activeSound [Fintype Rand]
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux)
    {ρ ε : ℝ} (hsound : R.ActiveSound ρ ε) :
    R.finalize.isSound ρ ε := by
  unfold finalize
  intro A
  exact (Probability.eventProb_mono
    (fun ω h =>
      R.toActiveReader.substVars_isErroneous_imp
        (fun x => MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
        (multiLinearActiveReadSubst (F := F) (Aux := Aux) R.readAct R.readPoint)
        (by
          intro A x
          change
            (LinearForm.varForm (F := F)
              (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))).eval A =
                A (MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x))
          rw [LinearForm.varForm_eval])
        (fun f => multiLinearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
        (by
          intro f v
          exact multiLinearActiveReadSubst_eval_encoding R.readAct R.readPoint
            (R.activeEncoding f) (R.auxEncoding f) v)
        A ω ρ h)).trans
    (hsound
      (fun v =>
        (multiLinearActiveReadSubst (F := F) (Aux := Aux) R.readAct R.readPoint v).eval A)
      (R.activeAssignment_of_coeffAssignment A))

omit [Fintype F] in
theorem finalize_localTest_support_card_le
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) {a : ℕ}
    (hpre : ∀ (ω : Rand) (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests ω → L.support.card ≤ a)
    {ω : Rand} {L : LinearForm F (MultiLinearCoeffVar d Act Aux)}
    (hL : L ∈ R.finalize.localTests ω) :
    L.support.card ≤ a * (d + 1) := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader at hL
  rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
  exact
    (LinearForm.subst_multiLinearActiveReadSubst_support_card_le
      R.readAct R.readPoint L₀).trans
      (Nat.mul_le_mul_right (d + 1) (hpre ω L₀ hL₀))

omit [Fintype F] in
theorem finalize_evaluator_support_card_le
    (R : MultiLinearActiveReadTupleData D Rand k d Act Read Aux) {a : ℕ}
    (hpre : ∀ (ω : Rand) (i : Fin k),
      (R.evaluators ω i).support.card ≤ a)
    (ω : Rand) (i : Fin k) :
    (R.finalize.evaluators ω i).support.card ≤ a * (d + 1) := by
  unfold finalize ConcreteTupleReader.substVars toActiveReader
  exact
    (LinearForm.subst_multiLinearActiveReadSubst_support_card_le
      R.readAct R.readPoint (R.evaluators ω i)).trans
      (Nat.mul_le_mul_right (d + 1) (hpre ω i))

end MultiLinearActiveReadTupleData

/-- A family, indexed by equations `Eq`, of pre-final many-active-domain tuple readers sharing the
same auxiliary variables, active-domain encoding, and base-domain table variables. The fields are
those of `MultiLinearActiveReadTupleData`, with the target tuple, read charts, local tests and
evaluators depending on the equation. -/
structure SharedMultiLinearActiveReadTupleFamily (D : Domain F) (Eq Local : Type)
    (k d : ℕ) (Act Read Aux : Type) where
  xs : Eq → Fin k → (Fin D.dim → F)
  readAct : Eq → Read → Act
  readPoint : Eq → Read → Fin d → F
  domainVarAux : (Fin D.dim → F) → Aux
  localTests : Eq → Local → List (LinearForm F (LinearActiveReadVar Read Aux))
  evaluators : Eq → Local → Fin k → LinearForm F (LinearActiveReadVar Read Aux)
  activeEncoding : LDF F D.dim D.lowerDeg → Act → LDF F d 1
  auxEncoding : LDF F D.dim D.lowerDeg → Aux → F
  encoding_domain :
    ∀ (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F),
      auxEncoding f (domainVarAux x) = f.eval x
  encoding_accepts :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local),
      ∀ L ∈ localTests e ω,
        L.eval
          (multiLinearActiveReadEncoding (readAct e) (readPoint e)
            (activeEncoding f) (auxEncoding f)) = 0
  encoding_evaluator :
    ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (ω : Local) (i : Fin k),
      (evaluators e ω i).eval
          (multiLinearActiveReadEncoding (readAct e) (readPoint e)
            (activeEncoding f) (auxEncoding f)) =
        f.eval (xs e i)

namespace SharedMultiLinearActiveReadTupleFamily

variable {Eq Local : Type} {d : ℕ} {Act Read Aux : Type}
variable [DecidableEq Read] [DecidableEq Act] [DecidableEq Aux]

/-- Extract the fixed-tuple pre-final many-active-domain reader for one
equation. -/
def toData (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) : MultiLinearActiveReadTupleData D Local k d Act Read Aux where
  xs := R.xs e
  readAct := R.readAct e
  readPoint := R.readPoint e
  domainVarAux := R.domainVarAux
  localTests := R.localTests e
  evaluators := R.evaluators e
  activeEncoding := R.activeEncoding
  auxEncoding := R.auxEncoding
  encoding_domain := R.encoding_domain
  encoding_accepts := by
    intro f ω L hL
    exact R.encoding_accepts f e ω L hL
  encoding_evaluator := by
    intro f ω i
    exact R.encoding_evaluator f e ω i

/-- Finalized concrete reader for one equation in a shared many-active-domain
family. -/
noncomputable def finalizedReader
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) : ConcreteTupleReader D Local k :=
  (R.toData e).finalize

omit [Fintype F] in
@[simp] theorem finalizedReader_xs
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) (i : Fin k) :
    (R.finalizedReader e).xs i = R.xs e i := rfl

omit [Fintype F] in
@[simp] theorem finalizedReader_localTests_length
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) (ω : Local) :
    ((R.finalizedReader e).localTests ω).length =
      (R.localTests e ω).length := by
  exact (R.toData e).finalize_localTests_length ω

omit [Fintype F] in
@[simp] theorem finalizedReader_domainVar
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) (x : Fin D.dim → F) :
    (R.finalizedReader e).domainVar x =
      MultiLinearCoeffVar.aux (d := d) (Act := Act) (R.domainVarAux x) := rfl

omit [Fintype F] in
@[simp] theorem finalizedReader_encoding
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    (e : Eq) (f : LDF F D.dim D.lowerDeg) :
    (R.finalizedReader e).encoding f =
      multiLinearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f) := rfl

omit [Fintype F] in
theorem finalizedReader_isSound [Fintype Local]
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    {ρ ε : ℝ}
    (hsound : ∀ e : Eq, (R.toData e).toActiveReader.isSound ρ ε)
    (e : Eq) :
    (R.finalizedReader e).isSound ρ ε :=
  (R.toData e).finalize_isSound (hsound e)

omit [Fintype F] in
/-- Shared-family version of the final §4.6 soundness transfer:
restricted many-active pre-final soundness suffices for ordinary finalized
soundness. -/
theorem finalizedReader_isSound_of_activeSound [Fintype Local]
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux)
    {ρ ε : ℝ}
    (hsound : ∀ e : Eq, (R.toData e).ActiveSound ρ ε)
    (e : Eq) :
    (R.finalizedReader e).isSound ρ ε :=
  (R.toData e).finalize_isSound_of_activeSound (hsound e)

omit [Fintype F] in
theorem finalizedReader_localTest_support_card_le
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux) {a : ℕ}
    (hpre : ∀ (e : Eq) (ω : Local)
      (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests e ω → L.support.card ≤ a)
    {e : Eq} {ω : Local} {L : LinearForm F (MultiLinearCoeffVar d Act Aux)}
    (hL : L ∈ (R.finalizedReader e).localTests ω) :
    L.support.card ≤ a * (d + 1) :=
  (R.toData e).finalize_localTest_support_card_le
    (fun ω L hL => hpre e ω L hL) hL

omit [Fintype F] in
theorem finalizedReader_evaluator_support_card_le
    (R : SharedMultiLinearActiveReadTupleFamily D Eq Local k d Act Read Aux) {a : ℕ}
    (hpre : ∀ (e : Eq) (ω : Local) (i : Fin k),
      (R.evaluators e ω i).support.card ≤ a)
    (e : Eq) (ω : Local) (i : Fin k) :
    ((R.finalizedReader e).evaluators ω i).support.card ≤ a * (d + 1) :=
  (R.toData e).finalize_evaluator_support_card_le
    (fun ω i => hpre e ω i) ω i

end SharedMultiLinearActiveReadTupleFamily

omit [Fintype F] in
/-- Assemble a variable-target concrete reader from a family of fixed-tuple
concrete readers whose variables are embedded into one shared representation
space. The `domainVar` and `encoding` fields are shared; the hypotheses say
that each fixed reader's domain variables and encoding assignment agree with
those shared choices after embedding. -/
noncomputable def targetOfTupleFamily
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v) :
    ConcreteTargetReader D (Eq × Local) k where
  Var := Var
  varDecidableEq := inferInstance
  xs := fun sample => (R sample.1).xs
  domainVar := domainVar
  localTests := fun sample =>
    ((R sample.1).localTests sample.2).map
      (fun L => L.mapEmbedding (emb sample.1))
  evaluators := fun sample i =>
    ((R sample.1).evaluators sample.2 i).mapEmbedding (emb sample.1)
  encoding := encoding
  encoding_domain := by
    intro f x
    obtain ⟨e⟩ := ‹Nonempty Eq›
    have h := hencoding f e ((R e).domainVar x)
    rw [hemb e x] at h
    exact h.trans ((R e).encoding_domain f x)
  encoding_accepts := by
    intro f sample L hL
    rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
    rw [LinearForm.mapEmbedding_eval]
    have hA :
        (fun v : (R sample.1).Var => encoding f (emb sample.1 v)) =
          (R sample.1).encoding f := by
      funext v
      exact hencoding f sample.1 v
    rw [hA]
    exact (R sample.1).encoding_accepts f sample.2 L₀ hL₀
  encoding_evaluator := by
    intro f sample i
    rw [LinearForm.mapEmbedding_eval]
    have hA :
        (fun v : (R sample.1).Var => encoding f (emb sample.1 v)) =
          (R sample.1).encoding f := by
      funext v
      exact hencoding f sample.1 v
    rw [hA]
    exact (R sample.1).encoding_evaluator f sample.2 i

omit [Fintype F] in
/-- Aggregating fixed-tuple readers through shared-variable embeddings preserves
the number of local-test equations in each generated local reader. -/
@[simp] theorem targetOfTupleFamily_localTests_length
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    (e : Eq) (l : Local) :
    ((targetOfTupleFamily R domainVar emb hemb encoding hencoding).localTests
      (e, l)).length = ((R e).localTests l).length := by
  unfold targetOfTupleFamily
  simp

omit [Fintype F] in
/-- Aggregating fixed-tuple readers through shared-variable embeddings preserves
uniform local-test support bounds. -/
theorem targetOfTupleFamily_localTest_support_card_le
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    {a : ℕ}
    (hpre : ∀ (e : Eq) (l : Local) (L : LinearForm F (R e).Var),
      L ∈ (R e).localTests l → L.support.card ≤ a)
    {e : Eq} {l : Local} {L : LinearForm F Var}
    (hL : L ∈ (targetOfTupleFamily R domainVar emb hemb encoding hencoding).localTests
      (e, l)) :
    L.support.card ≤ a := by
  classical
  unfold targetOfTupleFamily at hL
  rcases List.mem_map.mp hL with ⟨L₀, hL₀, rfl⟩
  rw [LinearForm.mapEmbedding_support_card]
  exact hpre e l L₀ hL₀

omit [Fintype F] in
/-- Aggregating fixed-tuple readers through shared-variable embeddings preserves
uniform evaluator support bounds. -/
theorem targetOfTupleFamily_evaluator_support_card_le
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    {a : ℕ}
    (hpre : ∀ (e : Eq) (l : Local) (i : Fin k),
      ((R e).evaluators l i).support.card ≤ a)
    (e : Eq) (l : Local) (i : Fin k) :
    (((targetOfTupleFamily R domainVar emb hemb encoding hencoding).evaluators
      (e, l) i).support.card ≤ a) := by
  unfold targetOfTupleFamily
  rw [LinearForm.mapEmbedding_support_card]
  exact hpre e l i

omit [Fintype F] in
theorem targetOfTupleFamily_domainAssignment
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    (A : Var → F) (e : Eq) :
    (R e).domainAssignment (fun v => A (emb e v)) =
      (targetOfTupleFamily R domainVar emb hemb encoding hencoding).domainAssignment A := by
  funext x
  unfold ConcreteTupleReader.domainAssignment ConcreteTargetReader.domainAssignment
  change A (emb e ((R e).domainVar x)) = A (domainVar x)
  rw [hemb e x]

omit [Fintype F] in
/-- For an aggregate reader assembled from fixed-tuple readers with shared
variables, the aggregate erroneous event in each equation fiber is contained in
the corresponding fixed-reader erroneous event under the restricted assignment. -/
theorem targetOfTupleFamily_isErroneous_imp
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    (A : Var → F) (e : Eq) (l : Local) (ρ : ℝ) :
    (targetOfTupleFamily R domainVar emb hemb encoding hencoding).isErroneous (e, l) ρ A →
      (R e).isErroneous l ρ (fun v => A (emb e v)) := by
  classical
  intro herr
  let RT := targetOfTupleFamily R domainVar emb hemb encoding hencoding
  have hdom :
      (R e).domainAssignment (fun v => A (emb e v)) = RT.domainAssignment A :=
    targetOfTupleFamily_domainAssignment R domainVar emb hemb encoding hencoding A e
  refine ⟨?_, ?_⟩
  · intro L hL
    have hmap :
        L.mapEmbedding (emb e) ∈ RT.localTests (e, l) := by
      unfold RT targetOfTupleFamily
      exact List.mem_map.mpr ⟨L, hL, rfl⟩
    have hzero := herr.1 (L.mapEmbedding (emb e)) hmap
    exact (LinearForm.mapEmbedding_eval (emb e) L A).symm.trans hzero
  · intro f hperm
    have hperm' : D.IsPermissible ρ (RT.domainAssignment A) f := by
      rw [← hdom]
      exact hperm
    obtain ⟨i, hi⟩ := herr.2 f hperm'
    refine ⟨i, ?_⟩
    intro hmatch
    apply hi
    simpa [RT, targetOfTupleFamily, ConcreteTargetReader.evaluator,
      ConcreteTupleReader.evaluator, LinearForm.mapEmbedding_eval] using hmatch

omit [Fintype F] in
/-- Soundness on each equation fiber: if every fixed-tuple reader `R e` is `(ρ, ε)`-sound, then
for every assignment `A` of the shared variables and every equation `e`, at most an `ε` fraction
of the local readers `(e, l)` of the aggregate reader are `ρ`-erroneous. -/
theorem targetOfTupleFamily_fiberSound
    {Eq Local Var : Type} [Nonempty Eq] [DecidableEq Var] [Fintype Local]
    (R : Eq → ConcreteTupleReader D Local k)
    (domainVar : (Fin D.dim → F) → Var)
    (emb : ∀ e : Eq, (R e).Var ↪ Var)
    (hemb : ∀ (e : Eq) (x : Fin D.dim → F),
      emb e ((R e).domainVar x) = domainVar x)
    (encoding : LDF F D.dim D.lowerDeg → Var → F)
    (hencoding : ∀ (f : LDF F D.dim D.lowerDeg) (e : Eq) (v : (R e).Var),
      encoding f (emb e v) = (R e).encoding f v)
    {ρ ε : ℝ} (hsound : ∀ e : Eq, (R e).isSound ρ ε) :
    ∀ (A : Var → F) (e : Eq),
      Probability.eventProb
        (fun l : Local =>
          (targetOfTupleFamily R domainVar emb hemb encoding hencoding).isErroneous
            (e, l) ρ A) ≤ ε := by
  intro A e
  exact (Probability.eventProb_mono
    (fun l h =>
      targetOfTupleFamily_isErroneous_imp
        R domainVar emb hemb encoding hencoding A e l ρ h)).trans
    (hsound e (fun v => A (emb e v)))

end ConcreteTupleReader

end

end
end PCP.DFKRS
