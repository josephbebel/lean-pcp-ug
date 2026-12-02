import PCP.HPS.GapAmplification
import PCP.HPS.SatReduction
import PCP.HPS.BiasedSet
import PCP.DFKRS.Sumcheck

/-!
# The HPS-93 gap-`QS_p` NP-hardness baseline and its DFKRS encoding

This file assembles the gap-`QS_p` NP-hardness *baseline* of

> J. Håstad, S. Phillips, S. Safra,
> *A well-characterized approximation problem*,
> Information Processing Letters,

by composing the two pieces formalized in this component:

* **Theorem 4.2** (`PCP.HPS.SatReduction`): from a Boolean circuit `C` one
  constructs an *exact* `QS_p` system `C.toQSystem` which is fully satisfiable
  **iff** `C` is satisfiable; and
* **Theorem 4.1** (`PCP.HPS.GapAmplification`): given an `ε`-biased set
  `B : BiasedSet p s ε`, the *combined* system (the `|A|` linear combinations
  `∑ⱼ aⱼ Qⱼ = 0`) has the gap
  - completeness: an assignment fully satisfying the exact system satisfies the
    *whole* combined system (`combinedSatFrac = 1`), and
  - soundness: an assignment *not* fully satisfying the exact system satisfies at
    most a `(1/p + ε)`-fraction of the combined equations.

Chaining the two gives a **gap-preserving reduction from circuit-SAT to
gap-`QS_p`** (given a small-bias set), the content of this file:

* `circuitGapReduction` packages, for a circuit `C` and a biased set
  `B : BiasedSet p (C.numEqs) ε`, the exact system `C.toQSystem` together with
  `B`;
* `circuitGapReduction_completeness`: if `C` is satisfiable then there is an
  assignment with `combinedSatFrac = 1` (YES-instances are *fully* satisfiable);
* `circuitGapReduction_soundness`: if `C` is **not** satisfiable then *every*
  assignment has `combinedSatFrac ≤ 1/p + ε` (NO-instances are far);
* `GapQSpBaseline`, a structure carrying the small-bias set as the named input
  together with the completeness/soundness gap, and
  `circuitGapReduction_baseline` producing one from a circuit.

## Reduction guarantees and scope

This module formalizes an explicit circuit-to-quadratic-system map and its
completeness and soundness guarantees, with a `BiasedSet` supplied as input.
It does not formalize the polynomial-time complexity of this map, circuit-SAT
NP-completeness, or existence of polynomial-size ε-biased sets.  These are the
additional ingredients needed for the HPS-93 NP-hardness statement.

## Relation to DFKRS

The file also restates the HPS combined system in the vocabulary of DFKRS (Dinur, Fischer,
Kindler, Raz and Safra, *PCP characterizations of NP: towards a polynomially-small
error-probability*). The result is not a `PCP.DFKRS.GapQSBaseline` of
`PCP.DFKRS.MainTheorem`: that structure takes a `ProductCheckInput` after the Section 5
product-check/sum-check preprocessing and the gap amplification that follows it, and its gap is
`2/|F|`, whereas the HPS gap is `1/p + ε`, which is not in general `2/|F|`.

This file provides:

1. the HPS baseline in its native `QSystem` vocabulary (`GapQSpBaseline`), and
2. an encoding of the HPS combined system as a `RestrictedEqSystem (ZMod p)` with
   `ActIdx := Empty` (no LDFs needed — the combined equations are
   multilinear degree-`≤2` polynomials over `GF[p]`), `CoreIdx := Fin (2·C.m)`
   (the `QS_p` variables), `EqIdx := {c // c ∈ B.A}` (combined equations indexed
   by the ε-biased set), and `evalEq c _ core := eval core (combinedPoly _ c)`.
   The resulting `satFrac` equals HPS's `combinedSatFrac` exactly
   (`restrictedEqSystemOfBaseline_satFrac_eq`).

Coefficient extraction gives the DFKRS `ProductCheckInput` `productCheckInputOfBaseline`,
with its raw evaluation, completeness, and soundness with the HPS gap `1/p + ε`. The DFKRS
Section 5 product check and the amplification to the `2/|F|` threshold are not part of this
file.
-/

namespace PCP.HPS

open scoped BigOperators
open MvPolynomial

noncomputable section

/-! ## Positivity of the gadget equation count

The produced system `C.toQSystem` always contains the output equation, hence has
at least one equation. -/

section

variable {n : ℕ} (C : Circuit n)

instance : Nonempty (GadgetIndex C) := ⟨GadgetIndex.output⟩

/-- The gadget system has at least one equation (it always contains the output
equation `X_output - 1 = 0`). -/
theorem _root_.PCP.Circuit.numEqs_pos : 0 < C.numEqs :=
  Fintype.card_pos

end

/-! ## The gap-preserving reduction circuit ↦ gap-`QS_p`

Fix a prime `p`.  Given a circuit `C` and an `ε`-biased set `B` indexed over the
gadget equations of `C` (`s := C.numEqs`), the reduction outputs the exact system
`C.toQSystem` paired with `B`; the combined system is the gap instance. -/

/-- The gap-`QS_p` reduction for a circuit `C` and a biased set `B`.
The "instance" produced is the pair `(C.toQSystem, B)`; satisfaction of the
gap (combined) system is measured by `QSystem.combinedSatFrac`. -/
structure GapQSpReduction (p : ℕ) [Fact p.Prime] {n : ℕ} (C : Circuit n) (ε : ℝ)
    where
  /-- The exact `QS_p` system produced from the circuit by Theorem 4.2. -/
  exactSys : QSystem p (2 * C.m) (C.numEqs)
  /-- The exact system is exactly `C.toQSystem`. -/
  exactSys_eq : exactSys = C.toQSystem
  /-- The `ε`-biased set (the small-bias input of Theorem 4.1) over the
  gadget-equation index `Fin (C.numEqs)`. -/
  biased : BiasedSet p (C.numEqs) ε

/-- The canonical reduction: take `C.toQSystem` and the supplied biased set. -/
def circuitGapReduction (p : ℕ) [Fact p.Prime] {n : ℕ} (C : Circuit n) {ε : ℝ}
    (B : BiasedSet p (C.numEqs) ε) : GapQSpReduction p C ε where
  exactSys := C.toQSystem
  exactSys_eq := rfl
  biased := B

namespace GapQSpReduction

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {C : Circuit n} {ε : ℝ}

/-- **Completeness of the gap reduction (Theorem 4.2 ∘ Theorem 4.1).**
If the circuit `C` is satisfiable, then there is an assignment of the gap
instance satisfying the *whole* combined system: `combinedSatFrac = 1`.

The witness is `assignOfVals (C.value inp)` from the satisfying input `inp`;
Theorem 4.2 (`gadgetFullySat_of_satByInput`) makes it fully satisfy the exact
system, and Theorem 4.1 completeness (`combinedSatFrac_eq_one_of_fullySat`)
lifts that to the whole combined system. -/
theorem completeness (R : GapQSpReduction p C ε) (hC : C.Satisfiable) :
    ∃ a : Fin (2 * C.m) → ZMod p, R.exactSys.combinedSatFrac R.biased a = 1 := by
  obtain ⟨inp, hinp⟩ := hC
  refine ⟨C.assignOfVals (C.value inp), ?_⟩
  have hfull : R.exactSys.fullySat (C.assignOfVals (C.value inp)) := by
    rw [R.exactSys_eq, C.toQSystem_fullySat_iff]
    exact C.gadgetFullySat_of_satByInput inp hinp
  exact QSystem.combinedSatFrac_eq_one_of_fullySat _ _ _ hfull

/-- **Soundness of the gap reduction (Theorem 4.2 ∘ Theorem 4.1).**
If the circuit `C` is **not** satisfiable, then *every* assignment satisfies at
most a `(1/p + ε)`-fraction of the combined system.

Non-satisfiability of `C` means (Theorem 4.2, via `toQSystem_fullySat_iff`)
that no assignment fully satisfies the exact system; Theorem 4.1 soundness
(`combinedSatFrac_le_of_not_fullySat`) then bounds the combined fraction. -/
theorem soundness (R : GapQSpReduction p C ε) (hC : ¬ C.Satisfiable)
    (a : Fin (2 * C.m) → ZMod p) :
    R.exactSys.combinedSatFrac R.biased a ≤ 1 / p + ε := by
  have hnot : ¬ R.exactSys.fullySat a := by
    intro hfull
    apply hC
    rw [R.exactSys_eq, C.toQSystem_fullySat_iff] at hfull
    exact ⟨C.inputOfRoot a, C.satByInput_of_gadgetFullySat hfull⟩
  exact QSystem.combinedSatFrac_le_of_not_fullySat _ _ _ hnot

end GapQSpReduction

/-! ### Completeness and soundness of `circuitGapReduction` -/

/-- Completeness, stated directly on `circuitGapReduction`. -/
theorem circuitGapReduction_completeness {p : ℕ} [Fact p.Prime] {n : ℕ}
    (C : Circuit n) {ε : ℝ} (B : BiasedSet p (C.numEqs) ε) (hC : C.Satisfiable) :
    ∃ a : Fin (2 * C.m) → ZMod p,
      (C.toQSystem).combinedSatFrac B a = 1 :=
  (circuitGapReduction p C B).completeness hC

/-- Soundness, stated directly on `circuitGapReduction`. -/
theorem circuitGapReduction_soundness {p : ℕ} [Fact p.Prime] {n : ℕ}
    (C : Circuit n) {ε : ℝ} (B : BiasedSet p (C.numEqs) ε) (hC : ¬ C.Satisfiable)
    (a : Fin (2 * C.m) → ZMod p) :
    (C.toQSystem).combinedSatFrac B a ≤ 1 / p + ε :=
  (circuitGapReduction p C B).soundness hC a

/-! ## The gap-`QS_p` baseline structure

We bundle the gap-preserving reduction with its two guarantees into a single
structure, carrying the `ε`-biased set as the named small-bias input.  This is
the HPS-93 baseline in its native vocabulary.

Note the YES/NO asymmetry mirrors the paper: YES-instances are *fully*
satisfiable (`combinedSatFrac = 1`), NO-instances are `(1/p + ε)`-far. -/

/-- The HPS-93 **gap-`QS_p` baseline**: a circuit `C`, the gap-preserving
reduction to the combined system, and the ε-biased set carried as the named
small-bias input, together with the completeness/soundness gap.

The data send a circuit to
a gap-`QS_p` instance, with YES-instances fully satisfiable and NO-instances of
satisfied fraction `≤ 1/p + ε`. -/
structure GapQSpBaseline (p : ℕ) [Fact p.Prime] (ε : ℝ) where
  /-- Number of free Boolean inputs of the source circuit. -/
  numInputs : ℕ
  /-- The source Boolean circuit (circuit-SAT instance). -/
  circuit : Circuit numInputs
  /-- The ε-biased set (the small-bias input of Theorem 4.1) over the gadget index. -/
  biased : BiasedSet p (circuit.numEqs) ε
  /-- **Completeness.** If the circuit is satisfiable, some assignment satisfies
  the *whole* combined system. -/
  completeness : circuit.Satisfiable →
    ∃ a : Fin (2 * circuit.m) → ZMod p,
      (circuit.toQSystem).combinedSatFrac biased a = 1
  /-- **Soundness.** If the circuit is unsatisfiable, *every* assignment
  satisfies at most a `(1/p + ε)`-fraction of the combined system. -/
  soundness : ¬ circuit.Satisfiable →
    ∀ a : Fin (2 * circuit.m) → ZMod p,
      (circuit.toQSystem).combinedSatFrac biased a ≤ 1 / p + ε

/-- **Assembly of the HPS-93 baseline.**  Every circuit, together with an
ε-biased set over its gadget equations, yields a `GapQSpBaseline`: this is the
composition of Theorem 4.2 and Theorem 4.1. -/
def circuitGapReduction_baseline (p : ℕ) [Fact p.Prime] {n : ℕ} (C : Circuit n)
    {ε : ℝ} (B : BiasedSet p (C.numEqs) ε) : GapQSpBaseline p ε where
  numInputs := n
  circuit := C
  biased := B
  completeness := circuitGapReduction_completeness C B
  soundness := circuitGapReduction_soundness C B

/-! ## Transport to the DFKRS restricted-system vocabulary

We encode the HPS combined system of a `GapQSpBaseline` as a DFKRS `RestrictedEqSystem`.
This is not the `GapQSBaseline` used by `PCP.DFKRS.MainTheorem`. The coefficient-extraction
map into `ProductCheckInput` is constructed below; the DFKRS product check and gap
amplification applied after it are not part of this file.

The DFKRS `RestrictedEqSystem` reads each equation as a function
`evalEq : EqIdx → (active LDFs) → (core → F) → F`, satisfied when the value is
`0`.  We encode the HPS combined system with
  - `ActIdx := Empty` (no active LDFs are consulted — the combined equations are
    multilinear degree-`≤2` polynomials in the *core* variables, exactly
    the `QS_p` shape of the paper; the LDF/active-domain machinery is not
    used by this baseline: HPS-93 equations are low-degree
    polynomials over `GF[p]` and need no LDF reader),
  - `CoreIdx := Fin (2·C.m)` (the `QS_p` variables),
  - `EqIdx := {c // c ∈ B.A}` (the combined equations indexed by the ε-biased
    set), and
  - `evalEq c _ core := eval core (combinedPoly C.toQSystem c)`.
  An assignment's `core` component is then literally a `QS_p` assignment
  `Fin (2·C.m) → ZMod p`, and `satFrac` equals the HPS `combinedSatFrac` — see
  `restrictedEqSystemOfBaseline_satFrac_eq`.  The `Empty` active component is
  inert (every assignment has the unique empty active map), so no content is
  discarded.
 -/

open PCP.DFKRS

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-! ## Square-free quadratic coefficient extraction

DFKRS Section 5.6 starts from an arbitrary quadratic system and assigns one
domain point to each variable and one domain point to each product.  The HPS
combined equations are already square-free quadratics, so the map into
the DFKRS `ProductCheckInput` uses coefficient extraction:
constant coefficient, linear coefficients, and one oriented coefficient for
each unordered product `{u,v}`.  The orientation is important because the field
may have characteristic two; we must not divide an off-diagonal coefficient by
two.
-/

/-- Constant coefficient of a square-free quadratic polynomial. -/
def squareFreeCst {F : Type} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) : F :=
  P.coeff 0

/-- Linear coefficient of variable `v` in a square-free quadratic polynomial. -/
def squareFreeLin {F : Type} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (v : Fin n) : F :=
  P.coeff (Finsupp.single v 1)

/-- Oriented quadratic coefficient.  Only the `u < v` representative of an
unordered product carries the coefficient; all other ordered pairs are zero. -/
def squareFreeQuad {F : Type} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (u v : Fin n) : F :=
  if (u : ℕ) < (v : ℕ) then
    P.coeff (Finsupp.single u 1 + Finsupp.single v 1)
  else
    0

/-- The polynomial reconstructed from square-free quadratic coefficients. -/
def squareFreeQuadraticExpansion {F : Type} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.monomial 0 (squareFreeCst P) +
    (∑ v : Fin n,
      MvPolynomial.monomial (Finsupp.single v 1) (squareFreeLin P v)) +
    ∑ u : Fin n, ∑ v : Fin n,
      if (u : ℕ) < (v : ℕ) then
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1)
          (P.coeff (Finsupp.single u 1 + Finsupp.single v 1))
      else
        0

/-- The support cardinality of a natural-valued finsupp is bounded by its
total exponent. -/
theorem finsupp_support_card_le_degree {α : Type} (m : α →₀ ℕ) :
    m.support.card ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  omega

/-- A monomial with total exponent at most two and each exponent at most one is
constant, linear, or an oriented square-free quadratic monomial. -/
theorem finsupp_eq_zero_or_single_or_orderedPair_of_degree_le_two_of_coord_le_one
    {n : ℕ} (m : Fin n →₀ ℕ)
    (hdegree : m.sum (fun _ e => e) ≤ 2)
    (hcoord : ∀ i : Fin n, m i ≤ 1) :
    m = 0 ∨
      (∃ i : Fin n, m = Finsupp.single i 1) ∨
      ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧
        m = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hcard : m.support.card ≤ 2 :=
    (finsupp_support_card_le_degree m).trans hdegree
  rcases Nat.eq_zero_or_pos m.support.card with hzero | hpos
  · left
    exact Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hzero)
  have hcard_cases : m.support.card = 1 ∨ m.support.card = 2 := by
    omega
  rcases hcard_cases with hone | htwo
  · right
    left
    obtain ⟨i, hsupp⟩ := Finset.card_eq_one.mp hone
    refine ⟨i, ?_⟩
    apply Finsupp.ext
    intro j
    by_cases hji : j = i
    · subst j
      have hi_mem : i ∈ m.support := by
        rw [hsupp]
        simp
      have hmi_pos : 0 < m i :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
      have hmi_le : m i ≤ 1 := hcoord i
      have hmi : m i = 1 := by omega
      simp [hmi]
    · have hj_not : j ∉ m.support := by
        rw [hsupp]
        simp [hji]
      have hmj : m j = 0 := Finsupp.notMem_support_iff.mp hj_not
      simp [hmj, Finsupp.single_eq_of_ne hji]
  · right
    right
    obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp htwo
    have hi_mem : i ∈ m.support := by
      rw [hsupp]
      simp [hij]
    have hj_mem : j ∈ m.support := by
      rw [hsupp]
      simp
    have hmi_pos : 0 < m i :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
    have hmj_pos : 0 < m j :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem)
    have hmi_le : m i ≤ 1 := hcoord i
    have hmj_le : m j ≤ 1 := hcoord j
    have hmi : m i = 1 := by omega
    have hmj : m j = 1 := by omega
    have hpair : m = Finsupp.single i 1 + Finsupp.single j 1 := by
      apply Finsupp.ext
      intro k
      by_cases hki : k = i
      · subst k
        simp [hmi, Finsupp.single_eq_of_ne hij]
      · by_cases hkj : k = j
        · subst k
          simp [hmj, Finsupp.single_eq_of_ne hij.symm]
        · have hk_not : k ∉ m.support := by
            rw [hsupp]
            simp [hki, hkj]
          have hmk : m k = 0 := Finsupp.notMem_support_iff.mp hk_not
          simp [hmk, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
    have hval_ne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    have hlt_or : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) := by omega
    rcases hlt_or with hlt | hgt
    · exact ⟨i, j, hlt, hpair⟩
    · refine ⟨j, i, hgt, ?_⟩
      rw [hpair, add_comm]

/-- The support of an off-diagonal square-free pair monomial. -/
theorem finsupp_single_add_single_support {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    (Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ).support = {u, v} := by
  ext x
  by_cases xu : x = u
  · subst x
    simp [huv]
  · by_cases xv : x = v
    · subst x
      simp [huv.symm]
    · simp [xu, xv]

/-- The zero monomial is not a degree-one variable monomial. -/
theorem finsupp_zero_ne_single {n : ℕ} (i : Fin n) :
    (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
  intro h
  have hi := DFunLike.congr_fun h i
  simp at hi

/-- The zero monomial is not an off-diagonal square-free pair monomial. -/
theorem finsupp_zero_ne_orderedPair {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
  intro h
  have hsupport := congrArg Finsupp.support h
  have hcard := congrArg Finset.card hsupport
  rw [Finsupp.support_zero, finsupp_single_add_single_support i j hij] at hcard
  simp [hij] at hcard

/-- A degree-one variable monomial is not an off-diagonal square-free pair
monomial. -/
theorem finsupp_single_ne_orderedPair {n : ℕ} (i x y : Fin n)
    (hxy : x ≠ y) :
    Finsupp.single i 1 ≠ Finsupp.single x 1 + Finsupp.single y 1 := by
  intro h
  have hsupport := congrArg Finsupp.support h
  have hcard := congrArg Finset.card hsupport
  rw [Finsupp.support_single i (one_ne_zero : (1 : ℕ) ≠ 0),
    finsupp_single_add_single_support x y hxy] at hcard
  simp [hxy] at hcard

/-- Ordered square-free pair monomials have unique ordered representatives. -/
theorem finsupp_orderedPair_eq_iff {n : ℕ} {a b c d : Fin n}
    (hab : (a : ℕ) < (b : ℕ)) (hcd : (c : ℕ) < (d : ℕ)) :
    (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) =
        Finsupp.single c 1 + Finsupp.single d 1 ↔
      a = c ∧ b = d := by
  constructor
  · intro h
    have hab_ne : a ≠ b := by
      intro heq
      rw [heq] at hab
      exact (lt_irrefl (b : ℕ)) hab
    have hcd_ne : c ≠ d := by
      intro heq
      rw [heq] at hcd
      exact (lt_irrefl (d : ℕ)) hcd
    have ha_mem : a ∈ (Finsupp.single c 1 + Finsupp.single d 1 : Fin n →₀ ℕ).support := by
      rw [← h, finsupp_single_add_single_support a b hab_ne]
      simp
    have hb_mem : b ∈ (Finsupp.single c 1 + Finsupp.single d 1 : Fin n →₀ ℕ).support := by
      rw [← h, finsupp_single_add_single_support a b hab_ne]
      simp
    rw [finsupp_single_add_single_support c d hcd_ne] at ha_mem hb_mem
    simp at ha_mem hb_mem
    rcases ha_mem with hac | had
    · subst a
      rcases hb_mem with hbc | hbd
      · subst b
        omega
      · exact ⟨rfl, hbd⟩
    · subst a
      rcases hb_mem with hbc | hbd
      · subst b
        omega
      · subst b
        omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Evaluating an off-diagonal square-free pair monomial gives the product of
the two assigned values. -/
theorem finsupp_single_add_single_prod_pow {F : Type} [CommMonoid F] {n : ℕ}
    (A : Fin n → F) (u v : Fin n) (huv : u ≠ v) :
    ∏ x ∈ (Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ).support,
        A x ^ ((Finsupp.single u 1 : Fin n →₀ ℕ) x +
          (Finsupp.single v 1 : Fin n →₀ ℕ) x) =
      A u * A v := by
  rw [finsupp_single_add_single_support u v huv]
  simp [huv, huv.symm]

/-- `Finsupp.prod` form of `finsupp_single_add_single_prod_pow`. -/
theorem finsupp_single_add_single_finsupp_prod_pow {F : Type} [CommMonoid F] {n : ℕ}
    (A : Fin n → F) (u v : Fin n) (huv : u ≠ v) :
    (Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ).prod
        (fun x e => A x ^ e) =
      A u * A v := by
  rw [Finsupp.prod]
  exact finsupp_single_add_single_prod_pow A u v huv

/-- Evaluation of the reconstructed square-free quadratic expansion is exactly
the `ProductCheckInput.rawEval` expression built from extracted coefficients. -/
theorem squareFreeQuadraticExpansion_eval {F : Type} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (A : Fin n → F) :
    MvPolynomial.eval A (squareFreeQuadraticExpansion P) =
      squareFreeCst P +
        (∑ v : Fin n, squareFreeLin P v * A v) +
        ∑ u : Fin n, ∑ v : Fin n,
          squareFreeQuad P u v * (A u * A v) := by
  rw [squareFreeQuadraticExpansion]
  simp_rw [MvPolynomial.eval_add, MvPolynomial.eval_sum]
  have hconst : MvPolynomial.eval A (MvPolynomial.monomial 0 (squareFreeCst P)) =
      squareFreeCst P := by
    simp
  have hlin : (∑ v : Fin n,
      MvPolynomial.eval A
        (MvPolynomial.monomial (Finsupp.single v 1) (squareFreeLin P v))) =
      ∑ v : Fin n, squareFreeLin P v * A v := by
    refine Finset.sum_congr rfl ?_
    intro v _
    simp [squareFreeLin, MvPolynomial.eval_monomial, Finsupp.prod]
  have hquad : (∑ u : Fin n, ∑ v : Fin n,
      MvPolynomial.eval A
        (if (u : ℕ) < (v : ℕ) then
          MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1)
            (P.coeff (Finsupp.single u 1 + Finsupp.single v 1))
        else
          0)) =
      ∑ u : Fin n, ∑ v : Fin n, squareFreeQuad P u v * (A u * A v) := by
    refine Finset.sum_congr rfl ?_
    intro u _
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases huv : (u : ℕ) < (v : ℕ)
    · have huv_ne : u ≠ v := by
        intro huv_eq
        rw [huv_eq] at huv
        exact (lt_irrefl (v : ℕ)) huv
      rw [ite_eq_left huv, MvPolynomial.eval_monomial]
      simp only [squareFreeQuad, huv, ite_true]
      rw [finsupp_single_add_single_finsupp_prod_pow A u v huv_ne]
    · simp [huv, squareFreeQuad]
  rw [hconst, hlin, hquad]

theorem squareFreeQuadraticExpansion_coeff_of_not_shape {F : Type}
    [CommRing F] {n : ℕ} (P : MvPolynomial (Fin n) F)
    (m : Fin n →₀ ℕ) (h0 : m ≠ 0)
    (h1 : ∀ i : Fin n, m ≠ Finsupp.single i 1)
    (h2 : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      m ≠ Finsupp.single i 1 + Finsupp.single j 1) :
    ((squareFreeQuadraticExpansion P)).coeff (m) = 0 := by
  rw [squareFreeQuadraticExpansion, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp_rw [MvPolynomial.coeff_sum]
  have hconst : ((MvPolynomial.monomial 0 (squareFreeCst P))).coeff (m) = 0 := by
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (fun h => h0 (Eq.symm h))
  have hlin : (∑ x : Fin n,
      ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff (m)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (fun h => h1 x (Eq.symm h))
  have hquad : (∑ x : Fin n, ∑ x_1 : Fin n,
      ((if (x : ℕ) < (x_1 : ℕ) then
          MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single x_1 1)
            (P.coeff (Finsupp.single x 1 + Finsupp.single x_1 1))
        else
          0)).coeff (m)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    refine Finset.sum_eq_zero ?_
    intro y _
    by_cases hxy : (x : ℕ) < (y : ℕ)
    · rw [ite_eq_left hxy, MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun h => h2 x y hxy (Eq.symm h))
    · simp [hxy]
  rw [hconst, hlin, hquad]
  simp

/-- The reconstructed polynomial has the same constant coefficient. -/
theorem squareFreeQuadraticExpansion_coeff_zero {F : Type}
    [CommRing F] {n : ℕ} (P : MvPolynomial (Fin n) F) :
    ((squareFreeQuadraticExpansion P)).coeff (0) = P.coeff 0 := by
  rw [squareFreeQuadraticExpansion, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp_rw [MvPolynomial.coeff_sum]
  have hlin : (∑ x : Fin n, ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff (0)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (fun h => finsupp_zero_ne_single x (Eq.symm h))
  have hquad : (∑ x : Fin n, ∑ y : Fin n,
      ((if (x : ℕ) < (y : ℕ) then
          MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
            (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
        else
          0)).coeff (0)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    refine Finset.sum_eq_zero ?_
    intro y _
    by_cases hxy : (x : ℕ) < (y : ℕ)
    · have hxy_ne : x ≠ y := by
        intro hxy_eq
        rw [hxy_eq] at hxy
        exact (lt_irrefl (y : ℕ)) hxy
      rw [ite_eq_left hxy, MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun h => finsupp_zero_ne_orderedPair hxy_ne (Eq.symm h))
    · simp [hxy]
  rw [hlin, hquad]
  simp [squareFreeCst]

/-- The reconstructed polynomial has the same coefficient at each degree-one
monomial. -/
theorem squareFreeQuadraticExpansion_coeff_single {F : Type}
    [CommRing F] {n : ℕ} (P : MvPolynomial (Fin n) F) (i : Fin n) :
    ((squareFreeQuadraticExpansion P)).coeff ((Finsupp.single i 1)) =
      P.coeff (Finsupp.single i 1) := by
  rw [squareFreeQuadraticExpansion, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp_rw [MvPolynomial.coeff_sum]
  have hconst : ((MvPolynomial.monomial 0 (squareFreeCst P))).coeff ((Finsupp.single i 1)) = 0 := by
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (fun h => finsupp_zero_ne_single i h)
  have hlin : (∑ x : Fin n,
      ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff ((Finsupp.single i 1))) =
      P.coeff (Finsupp.single i 1) := by
    simpa [squareFreeLin] using
      (Finset.sum_eq_single (s := (Finset.univ : Finset (Fin n)))
        (f := fun x => ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff ((Finsupp.single i 1)))
        i
        (by
          intro x _ hx
          change ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff ((Finsupp.single i 1)) = 0
          rw [MvPolynomial.coeff_monomial]
          have hneq :
              Finsupp.single x 1 ≠ (Finsupp.single i 1 : Fin n →₀ ℕ) := by
            intro h
            exact hx ((Finsupp.single_left_injective
              (one_ne_zero : (1 : ℕ) ≠ 0)) h)
          exact ite_eq_right hneq)
        (by
          intro hi_not
          exact absurd (Finset.mem_univ i) hi_not))
  have hquad : (∑ x : Fin n, ∑ y : Fin n,
      ((if (x : ℕ) < (y : ℕ) then
          MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
            (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
        else
          0)).coeff ((Finsupp.single i 1))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    refine Finset.sum_eq_zero ?_
    intro y _
    by_cases hxy : (x : ℕ) < (y : ℕ)
    · have hxy_ne : x ≠ y := by
        intro hxy_eq
        rw [hxy_eq] at hxy
        exact (lt_irrefl (y : ℕ)) hxy
      rw [ite_eq_left hxy, MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun h =>
        finsupp_single_ne_orderedPair i x y hxy_ne (Eq.symm h))
    · simp [hxy]
  rw [hconst, hlin, hquad]
  simp

/-- The reconstructed polynomial has the same coefficient at each oriented
off-diagonal square-free quadratic monomial. -/
theorem squareFreeQuadraticExpansion_coeff_orderedPair {F : Type}
    [CommRing F] {n : ℕ} (P : MvPolynomial (Fin n) F)
    {i j : Fin n} (hij : (i : ℕ) < (j : ℕ)) :
    ((squareFreeQuadraticExpansion P)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) =
      P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  have hij_ne : i ≠ j := by
    intro hij_eq
    rw [hij_eq] at hij
    exact (lt_irrefl (j : ℕ)) hij
  rw [squareFreeQuadraticExpansion, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  simp_rw [MvPolynomial.coeff_sum]
  have hconst : ((MvPolynomial.monomial 0 (squareFreeCst P))).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) = 0 := by
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (finsupp_zero_ne_orderedPair hij_ne)
  have hlin : (∑ x : Fin n,
      ((MvPolynomial.monomial (Finsupp.single x 1) (squareFreeLin P x))).coeff ((Finsupp.single i 1 + Finsupp.single j 1))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right (finsupp_single_ne_orderedPair x i j hij_ne)
  have hquad : (∑ x : Fin n, ∑ y : Fin n,
      ((if (x : ℕ) < (y : ℕ) then
          MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
            (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
        else
          0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1))) =
      P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
    have hrow : (∑ y : Fin n,
        ((if (i : ℕ) < (y : ℕ) then
            MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single y 1)
              (P.coeff (Finsupp.single i 1 + Finsupp.single y 1))
          else
            0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1))) =
        P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
      calc
        (∑ y : Fin n,
            ((if (i : ℕ) < (y : ℕ) then
                MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single y 1)
                  (P.coeff (Finsupp.single i 1 + Finsupp.single y 1))
              else
                0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1))) =
            ((if (i : ℕ) < (j : ℕ) then
                MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1)
                  (P.coeff (Finsupp.single i 1 + Finsupp.single j 1))
              else
                0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) := by
          simpa using
            (Finset.sum_eq_single (s := (Finset.univ : Finset (Fin n)))
              (f := fun y => ((if (i : ℕ) < (y : ℕ) then
                  MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single y 1)
                    (P.coeff (Finsupp.single i 1 + Finsupp.single y 1))
                else
                  0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)))
              j
              (by
                intro y _ hyj
                by_cases hiy : (i : ℕ) < (y : ℕ)
                · change ((if (i : ℕ) < (y : ℕ) then
                      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single y 1)
                        (P.coeff (Finsupp.single i 1 + Finsupp.single y 1))
                    else
                      0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) = 0
                  rw [ite_eq_left hiy, MvPolynomial.coeff_monomial]
                  exact ite_eq_right (fun h => by
                    have hiy_eq := (finsupp_orderedPair_eq_iff hiy hij).mp h
                    exact hyj hiy_eq.2)
                · simp [hiy])
              (by
                intro hj_not
                exact absurd (Finset.mem_univ j) hj_not))
        _ = P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
          rw [ite_eq_left hij, MvPolynomial.coeff_monomial]
          simp
    calc
      (∑ x : Fin n, ∑ y : Fin n,
          ((if (x : ℕ) < (y : ℕ) then
              MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
                (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
            else
              0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1))) =
          ∑ y : Fin n,
            ((if (i : ℕ) < (y : ℕ) then
                MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single y 1)
                  (P.coeff (Finsupp.single i 1 + Finsupp.single y 1))
              else
                0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) := by
        simpa using
          (Finset.sum_eq_single (s := (Finset.univ : Finset (Fin n)))
            (f := fun x => ∑ y : Fin n,
              ((if (x : ℕ) < (y : ℕ) then
                  MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
                    (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
                else
                  0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)))
            i
            (by
              intro x _ hxi
              refine Finset.sum_eq_zero ?_
              intro y _
              by_cases hxy : (x : ℕ) < (y : ℕ)
              · change ((if (x : ℕ) < (y : ℕ) then
                    MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y 1)
                      (P.coeff (Finsupp.single x 1 + Finsupp.single y 1))
                  else
                    0)).coeff ((Finsupp.single i 1 + Finsupp.single j 1)) = 0
                rw [ite_eq_left hxy, MvPolynomial.coeff_monomial]
                exact ite_eq_right (fun h => by
                  have hxy_eq := (finsupp_orderedPair_eq_iff hxy hij).mp h
                  exact hxi hxy_eq.1)
              · simp [hxy])
            (by
              intro hi_not
              exact absurd (Finset.mem_univ i) hi_not))
      _ = P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := hrow
  rw [hconst, hlin, hquad]
  simp

/-- A square-free quadratic polynomial is recovered from its extracted
constant, linear, and oriented quadratic coefficients. -/
theorem squareFreeQuadraticExpansion_eq {F : Type} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F)
    (hdeg : P.totalDegree ≤ 2)
    (hsq : ∀ i : Fin n, P.degreeOf i ≤ 1) :
    squareFreeQuadraticExpansion P = P := by
  apply MvPolynomial.ext
  intro m
  by_cases hshape : m = 0 ∨
      (∃ i : Fin n, m = Finsupp.single i 1) ∨
        ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧
          m = Finsupp.single i 1 + Finsupp.single j 1
  · rcases hshape with hzero | hrest
    · subst m
      exact squareFreeQuadraticExpansion_coeff_zero P
    · rcases hrest with hsingle | hpair
      · rcases hsingle with ⟨i, hi⟩
        subst m
        exact squareFreeQuadraticExpansion_coeff_single P i
      · rcases hpair with ⟨i, j, hij, hm⟩
        subst m
        exact squareFreeQuadraticExpansion_coeff_orderedPair P hij
  · have hcoeffP : P.coeff m = 0 := by
      by_contra hne
      have hm_support : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hdegree : m.sum (fun _ e => e) ≤ 2 :=
        (MvPolynomial.le_totalDegree hm_support).trans hdeg
      have hcoord : ∀ i : Fin n, m i ≤ 1 := by
        intro i
        exact (MvPolynomial.le_degreeOf_of_mem_support i hm_support).trans (hsq i)
      exact hshape
        (finsupp_eq_zero_or_single_or_orderedPair_of_degree_le_two_of_coord_le_one
          m hdegree hcoord)
    have h0 : m ≠ 0 := by
      intro hm
      exact hshape (Or.inl hm)
    have h1 : ∀ i : Fin n, m ≠ Finsupp.single i 1 := by
      intro i hm
      exact hshape (Or.inr (Or.inl ⟨i, hm⟩))
    have h2 : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
        m ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
      intro i j hij hm
      exact hshape (Or.inr (Or.inr ⟨i, j, hij, hm⟩))
    rw [squareFreeQuadraticExpansion_coeff_of_not_shape P m h0 h1 h2, hcoeffP]

/-- The extracted square-free coefficients evaluate to the original polynomial. -/
theorem squareFree_rawEval_eq_eval {F : Type} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F)
    (hdeg : P.totalDegree ≤ 2)
    (hsq : ∀ i : Fin n, P.degreeOf i ≤ 1)
    (A : Fin n → F) :
    squareFreeCst P +
        (∑ v : Fin n, squareFreeLin P v * A v) +
        ∑ u : Fin n, ∑ v : Fin n,
          squareFreeQuad P u v * (A u * A v) =
      MvPolynomial.eval A P := by
  rw [← squareFreeQuadraticExpansion_eval P A,
    squareFreeQuadraticExpansion_eq P hdeg hsq]

/-! ### HPS combined systems as DFKRS product-check inputs -/

/-- The standard point assigned to a raw variable in the product-check input.
For the HPS system we use the coordinate vector `e_v ∈ F^n`; the distinguished
point `xI` below is `0`.  `productCheckAffineRepresentative` is a degree-`1` LDF
taking prescribed values on these points. -/
def productCheckVariablePoint (F : Type) [Zero F] [One F] {n : ℕ} (v : Fin n) :
    Fin n → F :=
  fun i => if i = v then 1 else 0

/-- The affine LDF representing an arbitrary assignment on the HPS
product-check variable points, while reading `1` at the distinguished point
`0`. Since `x_v` is the coordinate vector `e_v` and `xI = 0`, the polynomial
`1 + ∑_v X_v · (A_v - 1)` has degree `1`, evaluates to `1` at `0`, and
evaluates to `A_v` at `e_v`. -/
def productCheckAffineRepresentative {F : Type} [CommRing F] [Nontrivial F]
    {n : ℕ} (A : Fin n → F) : LDF F n 1 where
  poly := MvPolynomial.C 1 + MvPolynomial.linearComb (fun v => A v - 1)
  total_degree_le := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    exact max_le
      (by rw [MvPolynomial.totalDegree_C]; norm_num)
      (MvPolynomial.linearComb_totalDegree_le _)

@[simp] theorem productCheckAffineRepresentative_eval_zero
    {F : Type} [CommRing F] [Nontrivial F] {n : ℕ} (A : Fin n → F) :
    (productCheckAffineRepresentative A).eval (fun _ => 0) = 1 := by
  unfold productCheckAffineRepresentative LDF.eval
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]
  simp

@[simp] theorem productCheckAffineRepresentative_eval_variablePoint
    {F : Type} [CommRing F] [Nontrivial F] {n : ℕ} (A : Fin n → F) (v : Fin n) :
    (productCheckAffineRepresentative A).eval (productCheckVariablePoint F v) = A v := by
  unfold productCheckAffineRepresentative LDF.eval
  rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.linearComb_eval]
  have hsum :
      (∑ j : Fin n, productCheckVariablePoint F v j * (A j - 1)) = A v - 1 := by
    rw [Finset.sum_eq_single v]
    · simp [productCheckVariablePoint]
    · intro j _ hj
      simp [productCheckVariablePoint, hj]
    · intro hmem
      exact absurd (Finset.mem_univ v) hmem
  rw [hsum]
  ring

/-- The HPS combined square-free quadratic system as a DFKRS
`ProductCheckInput`.  Equations are indexed by the biased-set vectors `c ∈ B.A`;
their coefficients are extracted from the combined polynomial
`∑ j, c_j Q_j`. -/
def productCheckInputOfQSystem {p n s : ℕ} (Q : QSystem p n s) {ε : ℝ}
    (B : BiasedSet p s ε) : ProductCheckInput (ZMod p) n where
  EqIn := {c : Fin s → ZMod p // c ∈ B.A}
  queryArity := n
  d := n
  xPt := productCheckVariablePoint (ZMod p)
  xI := fun _ => 0
  varMap := fun _ v => v
  cst := fun c => squareFreeCst (Q.combinedPoly c.val)
  lin := fun c v => squareFreeLin (Q.combinedPoly c.val) v
  quad := fun c u v => squareFreeQuad (Q.combinedPoly c.val) u v

instance productCheckInputOfQSystem_eqInFintype {p n s : ℕ}
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε) :
    Fintype (productCheckInputOfQSystem Q B).EqIn :=
  inferInstanceAs (Fintype {c : Fin s → ZMod p // c ∈ B.A})

instance productCheckInputOfQSystem_eqInNonempty {p n s : ℕ}
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε) :
    Nonempty (productCheckInputOfQSystem Q B).EqIn := by
  classical
  rcases B.Anonempty with ⟨c, hc⟩
  exact ⟨⟨c, hc⟩⟩

/-- Coefficient extraction agrees with the HPS combined polynomial at every
assignment. -/
theorem productCheckInputOfQSystem_rawEval_eq_combinedPoly_eval {p n s : ℕ}
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (c : (productCheckInputOfQSystem Q B).EqIn) (A : Fin n → ZMod p) :
    (productCheckInputOfQSystem Q B).rawEval c A =
      MvPolynomial.eval A (Q.combinedPoly c.val) := by
  rw [ProductCheckInput.rawEval]
  change squareFreeCst (Q.combinedPoly c.val) +
        (∑ v : Fin n, squareFreeLin (Q.combinedPoly c.val) v * A v) +
        ∑ u : Fin n, ∑ v : Fin n,
          squareFreeQuad (Q.combinedPoly c.val) u v * (A u * A v) =
      MvPolynomial.eval A (Q.combinedPoly c.val)
  exact squareFree_rawEval_eq_eval (Q.combinedPoly c.val)
    (Q.combinedPoly_totalDegree_le c.val)
    (Q.combinedPoly_degreeOf_le c.val) A

/-- The populated DFKRS input system has exactly the HPS combined
satisfaction fraction. -/
theorem productCheckInputOfQSystem_satFrac_eq {p n s : ℕ} [Fact p.Prime]
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (a : (prodCheckInputSystem (productCheckInputOfQSystem Q B)).Assignment) :
    a.satFrac = Q.combinedSatFrac B a.core := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac QSystem.combinedSatFrac
  have hcardEq :
      Fintype.card (prodCheckInputSystem (productCheckInputOfQSystem Q B)).EqIdx =
        B.A.card := by
    change Fintype.card {c : Fin s → ZMod p // c ∈ B.A} = B.A.card
    exact Fintype.card_coe B.A
  split_ifs with h0
  · rw [hcardEq] at h0
    exact absurd (Finset.card_pos.mpr B.Anonempty) (by rw [h0]; exact lt_irrefl 0)
  · rw [hcardEq]
    congr 1
    norm_cast
    apply Finset.card_bij
      (fun (e : (prodCheckInputSystem (productCheckInputOfQSystem Q B)).EqIdx) _ => e.val)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine Finset.mem_filter.mpr ⟨e.property, ?_⟩
      change MvPolynomial.eval a.core (Q.combinedPoly e.val) = 0
      rw [← productCheckInputOfQSystem_rawEval_eq_combinedPoly_eval Q B e a.core]
      exact he
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext heq
    · intro c hc
      have hc' : c ∈ B.A ∧ Q.combinedSat c a.core := Finset.mem_filter.mp hc
      let e : (productCheckInputOfQSystem Q B).EqIn := ⟨c, hc'.1⟩
      refine ⟨e, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (productCheckInputOfQSystem Q B).rawEval e a.core = 0
      rw [productCheckInputOfQSystem_rawEval_eq_combinedPoly_eval Q B e a.core]
      exact hc'.2

/-- The HPS coefficient-extracted product-check input has the paper's
good-assignment representation property used by DFKRS Section 5: every raw
assignment is represented on the chosen variable points by a degree-`1` LDF
that reads `1` at `xI`. Here the interpolation is
the affine polynomial `1 + ∑ X_v(A_v - 1)`. -/
theorem productCheckInputOfQSystem_complete_good_of_card {p n s : ℕ} [Fact p.Prime]
    (Q : QSystem p n s) {ε : ℝ} (B : BiasedSet p s ε)
    (hcard : 2 < (Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8))
    (a : (prodCheckInputSystem (productCheckInputOfQSystem Q B)).Assignment) :
    ∃ (k : ℕ) (f : LDF (ZMod p) (productCheckInputOfQSystem Q B).d k),
      (k : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8) ∧
        f.eval (productCheckInputOfQSystem Q B).xI = 1 ∧
        ∀ v, f.eval ((productCheckInputOfQSystem Q B).xPt v) = a.core v := by
  refine ⟨1, productCheckAffineRepresentative a.core, ?_, ?_, ?_⟩
  · linarith [le_of_lt hcard]
  · simp [productCheckInputOfQSystem]
  · intro v
    simp [productCheckInputOfQSystem]

/-- The HPS baseline's product-check input.  This is the input system of DFKRS
Section 5, to which the product check is then applied. -/
def productCheckInputOfBaseline {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (baseline : GapQSpBaseline p ε) :
    ProductCheckInput (ZMod p) (2 * baseline.circuit.m) :=
  productCheckInputOfQSystem baseline.circuit.toQSystem baseline.biased

instance productCheckInputOfBaseline_eqInFintype {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (baseline : GapQSpBaseline p ε) :
    Fintype (productCheckInputOfBaseline baseline).EqIn := by
  unfold productCheckInputOfBaseline
  infer_instance

instance productCheckInputOfBaseline_eqInNonempty {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (baseline : GapQSpBaseline p ε) :
    Nonempty (productCheckInputOfBaseline baseline).EqIn := by
  unfold productCheckInputOfBaseline
  infer_instance

/-- YES instances of the HPS baseline fully satisfy the extracted
product-check input system. -/
theorem productCheckInputOfBaseline_completeness {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (baseline : GapQSpBaseline p ε) (hC : baseline.circuit.Satisfiable) :
    ∃ a : (prodCheckInputSystem (productCheckInputOfBaseline baseline)).Assignment,
      a.satFrac = 1 := by
  classical
  obtain ⟨core, hcore⟩ := baseline.completeness hC
  refine ⟨{ active := fun e => Empty.elim e, core := core }, ?_⟩
  change ({ active := fun e => Empty.elim e, core := core } :
      (prodCheckInputSystem
        (productCheckInputOfQSystem baseline.circuit.toQSystem baseline.biased)).Assignment).satFrac = 1
  rw [productCheckInputOfQSystem_satFrac_eq]
  exact hcore

/-- On NO instances of the HPS baseline, every assignment of the extracted
product-check input satisfies at most the HPS fraction `1/p + ε`.  This is not the DFKRS
`2/|F|` threshold; the Section 5 amplification provides that stronger
threshold. -/
theorem productCheckInputOfBaseline_soundness {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (baseline : GapQSpBaseline p ε) (hC : ¬ baseline.circuit.Satisfiable)
    (a : (prodCheckInputSystem (productCheckInputOfBaseline baseline)).Assignment) :
    a.satFrac ≤ 1 / p + ε := by
  classical
  let a' : (prodCheckInputSystem
      (productCheckInputOfQSystem baseline.circuit.toQSystem baseline.biased)).Assignment := a
  have hsat : a'.satFrac =
      baseline.circuit.toQSystem.combinedSatFrac baseline.biased a'.core :=
    productCheckInputOfQSystem_satFrac_eq baseline.circuit.toQSystem baseline.biased a'
  change a'.satFrac ≤ 1 / p + ε
  rw [hsat]
  exact baseline.soundness hC a'.core

/-- Baseline-specialized form of
`productCheckInputOfQSystem_complete_good_of_card`. It supplies the
`GapQSBaseline.complete_good` field for the HPS system, once the DFKRS
Section 5 gap threshold is instantiated. -/
theorem productCheckInputOfBaseline_complete_good_of_card {p : ℕ} [Fact p.Prime]
    {ε : ℝ} (baseline : GapQSpBaseline p ε)
    (hcard : 2 < (Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8))
    (a : (prodCheckInputSystem (productCheckInputOfBaseline baseline)).Assignment) :
    ∃ (k : ℕ) (f : LDF (ZMod p) (productCheckInputOfBaseline baseline).d k),
      (k : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8) ∧
        f.eval (productCheckInputOfBaseline baseline).xI = 1 ∧
        ∀ v, f.eval ((productCheckInputOfBaseline baseline).xPt v) = a.core v := by
  unfold productCheckInputOfBaseline
  exact productCheckInputOfQSystem_complete_good_of_card
    baseline.circuit.toQSystem baseline.biased hcard a

/-- The `RestrictedEqSystem (ZMod p)` encoding the HPS combined system of a
circuit `C` against an ε-biased set `B`: core variables are the `QS_p`
variables, equations are the combined polynomials, and no active LDFs are used
(the equations are multilinear `QS_p` polynomials). -/
def restrictedEqSystemOfBaseline (C : Circuit n) {ε : ℝ}
    (B : BiasedSet p (C.numEqs) ε) : RestrictedEqSystem (ZMod p) where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := Fin (2 * C.m)
  EqIdx := {c : Fin (C.numEqs) → ZMod p // c ∈ B.A}
  evalEq := fun c _active core =>
    MvPolynomial.eval core ((C.toQSystem).combinedPoly c.val)
  activeDep := fun _ => 0
  coreDep := fun _ => 2 * C.m

/-- `EqIdx` of the encoded system is a `Fintype` (subtype of a finite set). -/
instance restrictedEqSystemOfBaseline_eqIdxFintype (C : Circuit n) {ε : ℝ}
    (B : BiasedSet p (C.numEqs) ε) :
    Fintype (restrictedEqSystemOfBaseline C B).EqIdx :=
  inferInstanceAs (Fintype {c : Fin (C.numEqs) → ZMod p // c ∈ B.A})

/-- The satisfied fraction of an assignment of `restrictedEqSystemOfBaseline C B` equals the HPS
combined satisfied fraction `combinedSatFrac` of its `core` component, a `QS_p` assignment (the
`active` component is the unique empty map). -/
theorem restrictedEqSystemOfBaseline_satFrac_eq (C : Circuit n) {ε : ℝ}
    (B : BiasedSet p (C.numEqs) ε)
    (a : (restrictedEqSystemOfBaseline C B).Assignment) :
    a.satFrac = (C.toQSystem).combinedSatFrac B a.core := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac QSystem.combinedSatFrac
  -- card of the EqIdx subtype is |B.A|.
  have hcardEq : Fintype.card (restrictedEqSystemOfBaseline C B).EqIdx = B.A.card := by
    change Fintype.card {c : Fin (C.numEqs) → ZMod p // c ∈ B.A} = B.A.card
    exact Fintype.card_coe B.A
  split_ifs with h0
  · -- empty equation set: |B.A| = 0 contradicts nonemptiness.
    rw [hcardEq] at h0
    exact absurd (Finset.card_pos.mpr B.Anonempty) (by rw [h0]; exact lt_irrefl 0)
  · -- nonempty: relate the two filter cardinalities.
    rw [hcardEq]
    congr 1
    -- the satisfied-equation filter (over the subtype `EqIdx = {c // c ∈ B.A}`)
    -- equals the `B.A`-subtype of the `combinedSat` filter; their cards agree
    -- with the `B.A.filter combinedSat` card via `Finset.card_subtype`.
    norm_cast
    -- bijection: subtype-filter over `EqIdx = {c // c ∈ B.A}` ↔ `B.A.filter combinedSat`.
    apply Finset.card_bij (fun (e : (restrictedEqSystemOfBaseline C B).EqIdx) _ => e.val)
    · -- maps into `B.A.filter combinedSat`
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine (@Finset.mem_filter _ _
        (fun c => QSystem.instDecidableCombinedSat (C.toQSystem) c a.core)
        B.A e.val).mpr ⟨e.property, ?_⟩
      change MvPolynomial.eval a.core ((C.toQSystem).combinedPoly e.val) = 0
      exact he
    · -- injective
      intro e₁ _ e₂ _ heq
      exact Subtype.ext heq
    · -- surjective
      intro c hc
      have hc' : c ∈ B.A ∧ (C.toQSystem).combinedSat c a.core :=
        (@Finset.mem_filter _ _
          (fun c => QSystem.instDecidableCombinedSat (C.toQSystem) c a.core)
          B.A c).mp hc
      let e : (restrictedEqSystemOfBaseline C B).EqIdx := ⟨c, hc'.1⟩
      refine ⟨e, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change MvPolynomial.eval a.core ((C.toQSystem).combinedPoly e.val) = 0
      exact hc'.2

/-- **The Vandermonde-backed HPS baseline.**  For `s = C.numEqs ≥ 2`, build the
HPS `GapQSpBaseline` using the concrete Reed–Solomon / Vandermonde ε-biased set
`vandermondeBiasedSet p s` with `ε = (s-2)/p`. -/
def vandermondeGapQSpBaseline (C : Circuit n) (hs : 2 ≤ C.numEqs) :
    GapQSpBaseline p (((C.numEqs : ℝ) - 2) / p) :=
  circuitGapReduction_baseline p C (vandermondeBiasedSet p (C.numEqs) hs)

end

end PCP.HPS
