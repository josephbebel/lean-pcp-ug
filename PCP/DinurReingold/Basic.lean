import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Assignment testers and their composition (Dinur–Reingold, Section 3)

This file formalizes the core definitions of Dinur and Reingold, *Assignment Testers: Towards a
Combinatorial Proof of the PCP Theorem*: Definition 3.1 (`AssignmentTester`), Definition 3.3 (a
circuit reads only its `support`), and Definition 3.4 (`AssignmentTester.IsRobust`). It also
proves the paper's composition results: Lemma 3.5 (`composeRobust`), Lemma 3.6
(`AssignmentTester.isRobust_self`/`exists_robustize`), and Theorem 3.7 (`composeGeneric`). The
formal statements carry a few extra nonnegativity and nondegeneracy hypotheses beyond the paper's
schematic statements; each is explained in the corresponding docstring.

## Modeling choices

* Following the paper's own remark (§3.2, "we would like to think of the assignment to a `Y`
  variable as a `w`-long bit string ... we will therefore almost always omit reference to `w`"),
  auxiliary variables `Y` are modeled as Boolean variables (`Y → Bool`), like the input
  variables `X → Bool`. This matches how the paper treats every output circuit `ψᵢ` as a Boolean
  circuit for the purposes of composition (§3.2).
* A "circuit of size `n`" is a single fixed predicate `φ : (X → Bool) → Prop`; this file formalizes
  a single instance of Definition 3.1 (one reduction applied to one circuit), not a size-indexed
  family of reductions. Composition (Lemma 3.5/3.6/Theorem 3.7) is stated using
  `HasAssignmentTesterOfSize`, which asserts that an inner assignment tester exists for every
  circuit up to the relevant size.
* The paper's `AssignmentTester` is the same mathematical object as a PCP of Proximity (the
  paper's §1.1 and §7 make the correspondence); see the docstring of `PCP.BGHSV04.PCPPVerifier`.
-/

namespace PCP.DinurReingold
section

open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

noncomputable section

/-- The (non-relative) Hamming distance between two Boolean assignments on `X`. -/
def hammingDistance (a a' : X → Bool) : ℕ :=
  (Finset.univ.filter fun x => a x ≠ a' x).card

/-- Hamming distance divided by the number of variables. -/
def relDist (a a' : X → Bool) : ℝ :=
  (hammingDistance a a' : ℝ) / (Fintype.card X : ℝ)

omit [DecidableEq X] in
@[simp] theorem hammingDistance_self (a : X → Bool) : hammingDistance a a = 0 := by
  simp [hammingDistance]

omit [DecidableEq X] in
theorem relDist_nonneg (a a' : X → Bool) : 0 ≤ relDist a a' :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The (non-relative) Hamming distance satisfies the triangle inequality: `dist a c ≤ dist a b +
dist b c`. Used in the soundness argument of the distance reduction of §4.1
(`PCP.DinurReingold.DistanceReduction`). -/
theorem hammingDistance_triangle (a b c : X → Bool) :
    hammingDistance a c ≤ hammingDistance a b + hammingDistance b c := by
  have hsub : (Finset.univ.filter fun x => a x ≠ c x) ⊆
      (Finset.univ.filter fun x => a x ≠ b x) ∪ (Finset.univ.filter fun x => b x ≠ c x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hx (h.1.trans h.2)
  calc hammingDistance a c = (Finset.univ.filter fun x => a x ≠ c x).card := rfl
    _ ≤ ((Finset.univ.filter fun x => a x ≠ b x) ∪
          (Finset.univ.filter fun x => b x ≠ c x)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x => a x ≠ b x).card +
          (Finset.univ.filter fun x => b x ≠ c x).card := Finset.card_union_le _ _
    _ = hammingDistance a b + hammingDistance b c := rfl

/-- The relative Hamming distance satisfies the triangle inequality. -/
theorem relDist_triangle (a b c : X → Bool) : relDist a c ≤ relDist a b + relDist b c := by
  have h := hammingDistance_triangle a b c
  have hR : (hammingDistance a c : ℝ) ≤ (hammingDistance a b : ℝ) + (hammingDistance b c : ℝ) := by
    exact_mod_cast h
  unfold relDist
  rw [← add_div]
  gcongr

/-- `a` is `δ`-far from every satisfying assignment of `φ`. -/
def IsFarFromSat (φ : (X → Bool) → Prop) (a : X → Bool) (δ : ℝ) : Prop :=
  ∀ a', φ a' → δ ≤ relDist a a'

omit [DecidableEq X] in
/-- Being `δ`-far is monotone: a smaller distance threshold is a weaker requirement. -/
theorem isFarFromSat_of_le {φ : (X → Bool) → Prop} {a : X → Bool} {δ δ' : ℝ}
    (h : δ' ≤ δ) (hfar : IsFarFromSat φ a δ) : IsFarFromSat φ a δ' :=
  fun a' ha' => h.trans (hfar a' ha')

/-- **Definition 3.1** (Dinur–Reingold, Assignment-Tester).

A reduction from a fixed circuit `φ : (X → Bool) → Prop` to a system of `R` Boolean circuits
`ψ 0, …, ψ (R-1)`, each over `X` and auxiliary variables `Y`, each reading at most `q` of the
`X ∪ Y` variables (`support`/`support_card_le`, Definition 3.3), such that:

* **Completeness**: an assignment `a` satisfying `φ` extends (via some `b : Y → Bool`) to an
  assignment satisfying every `ψᵢ`.
* **Soundness**: an assignment `a` that is `δ`-far from every satisfying assignment of `φ` has, for
  every extension `b`, at most an `ε` fraction of the `ψᵢ` accepting.
-/
structure AssignmentTester (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (φ : (X → Bool) → Prop) (R q : ℕ) (δ ε : ℝ) where
  /-- The `R` output circuits, each a Boolean function of the full assignment. -/
  ψ : Fin R → (X → Bool) → (Y → Bool) → Bool
  /-- The (at most `q`) variables that `ψ i` actually reads (Definition 3.3). -/
  support : Fin R → Finset (X ⊕ Y)
  /-- Each circuit reads at most `q` variables. -/
  support_card_le : ∀ i, (support i).card ≤ q
  /-- `ψ i` depends only on the restriction of the assignment to `support i`. -/
  reads_support : ∀ i (a a' : X → Bool) (b b' : Y → Bool),
      (∀ x, Sum.inl x ∈ support i → a x = a' x) →
      (∀ y, Sum.inr y ∈ support i → b y = b' y) →
      ψ i a b = ψ i a' b'
  /-- Completeness: a satisfying `a` extends to a `b` satisfying every output circuit. -/
  completeness : ∀ a, φ a → ∃ b, ∀ i, ψ i a b = true
  /-- Soundness: an `a` that is `δ`-far from every satisfying assignment has, for every `b`, at
  most an `ε` fraction of accepting output circuits. -/
  soundness : ∀ a, IsFarFromSat φ a δ → ∀ b,
      ((Finset.univ.filter fun i => ψ i a b = true).card : ℝ) ≤ ε * R

namespace AssignmentTester

variable {φ : (X → Bool) → Prop} {R q : ℕ} {δ ε : ℝ}

/-- The Hamming distance between two combined `(X, Y)`-assignments, counted only over the
coordinates in `support i` (Definition 3.3's local view). -/
def restrictedHammingDist (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a a' : X → Bool) (b b' : Y → Bool) : ℕ :=
  ((A.support i).filter fun z => Sum.elim a b z ≠ Sum.elim a' b' z).card

@[simp] theorem restrictedHammingDist_self (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a : X → Bool) (b : Y → Bool) : A.restrictedHammingDist i a a b b = 0 := by
  simp [restrictedHammingDist]

/-- The local restriction of `(a, b)` to `support i` is `ρ`-far from every locally-accepting
assignment: every `(a', b')` with `ψ i a' b' = true` requires changing at least a `ρ`-fraction
of the `q` bits read by `ψ i`. -/
def LocallyFarFromSat (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a : X → Bool) (b : Y → Bool) (ρ : ℝ) : Prop :=
  ∀ a' b', A.ψ i a' b' = true → ρ * q ≤ (A.restrictedHammingDist i a a' b b' : ℝ)

/-- **Definition 3.4** (`ρ`-robust Assignment-Tester).

Strengthens Definition 3.1's soundness: for an `a` that is `δ`-far from every satisfying
assignment of `φ`, all but an `ε` fraction of the output circuits are not merely rejecting but
*robustly* rejecting — their local view is `ρ`-far from any locally-accepting assignment. -/
def IsRobust (A : AssignmentTester X Y φ R q δ ε) (ρ : ℝ) : Prop :=
  ∀ a, IsFarFromSat φ a δ → ∀ b,
    ((Finset.univ.filter fun i => ¬ A.LocallyFarFromSat i a b ρ).card : ℝ) ≤ ε * R

/-- Two local views that make `ψ i` disagree must differ in at least one raw coordinate of
`support i`: this is exactly the contrapositive of `reads_support`. -/
theorem one_le_restrictedHammingDist_of_ne (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a a' : X → Bool) (b b' : Y → Bool) (hne : A.ψ i a b ≠ A.ψ i a' b') :
    1 ≤ A.restrictedHammingDist i a a' b b' := by
  rw [Nat.one_le_iff_ne_zero]
  intro hz
  rw [restrictedHammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  apply hne
  apply A.reads_support i a a' b b'
  · intro x hx
    have := hz hx
    simpa using this
  · intro y hy
    have := hz hy
    simpa using this

/-- **Lemma 3.6 in the model with Boolean `Y` variables.**

Every assignment tester is `1/(q+1)`-robust, directly from ordinary soundness (Definition 3.1)
and `reads_support`, with no error-correcting-code encoding. This is a consequence of the
modeling choice of §3.2: every `Y`-variable is a single `Bool`, i.e. the alphabet width is
`w = 1` (see the module docstring). The paper's error-correcting-code construction improves the
bound `Θ(1/(q·w))` ("at least one symbol differs") to `ρ = Θ(1/q)`, which matters only when `w`
is large (a multi-bit alphabet `Σ`). Here `w = 1`, so `q·w = q`: any locally-rejecting view
differs from every locally-accepting one in at least one bit
(`one_le_restrictedHammingDist_of_ne`, the contrapositive of `reads_support`), which already
gives order `1/q`. `PCP.DinurReingold.Codes.Lemma21` contains a (repetition-code) instance of
Lemma 2.1's error-correcting codes; it is not needed here, but a model with `w > 1` would need
it. -/
theorem isRobust_self (A : AssignmentTester X Y φ R q δ ε) :
    A.IsRobust (1 / ((q : ℝ) + 1)) := by
  intro a hfar b
  have hsub : (Finset.univ.filter fun i => ¬ A.LocallyFarFromSat i a b (1 / ((q : ℝ) + 1)))
      ⊆ (Finset.univ.filter fun i => A.ψ i a b = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hfalse
    rw [Bool.not_eq_true] at hfalse
    apply hi
    intro a' b' hacc
    have hne : A.ψ i a b ≠ A.ψ i a' b' := by rw [hfalse, hacc]; decide
    have h1 := A.one_le_restrictedHammingDist_of_ne i a a' b b' hne
    have hdist : (1 : ℝ) ≤ (A.restrictedHammingDist i a a' b b' : ℝ) := by exact_mod_cast h1
    have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  calc ((Finset.univ.filter fun i => ¬ A.LocallyFarFromSat i a b (1 / ((q : ℝ) + 1))).card : ℝ)
      ≤ ((Finset.univ.filter fun i => A.ψ i a b = true).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ε * R := A.soundness a hfar b

/-- A `ρ`-robust tester (`ρ > 0`, `q > 0`) is, in particular, an ordinary Definition 3.1 sound
tester: an accepting circuit cannot have a locally-far restriction, since its own local view
witnesses distance `0 < ρ * q`. This recovers the plain soundness condition
`AssignmentTester.soundness` from Definition 3.4. -/
theorem soundness_of_isRobust (A : AssignmentTester X Y φ R q δ ε) {ρ : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ) (hrobust : A.IsRobust ρ)
    (a : X → Bool) (hfar : IsFarFromSat φ a δ) (b : Y → Bool) :
    ((Finset.univ.filter fun i => A.ψ i a b = true).card : ℝ) ≤ ε * R := by
  have hsub : (Finset.univ.filter fun i => A.ψ i a b = true) ⊆
      (Finset.univ.filter fun i => ¬ A.LocallyFarFromSat i a b ρ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hlocal
    have hd := hlocal a b hi
    rw [restrictedHammingDist_self, Nat.cast_zero] at hd
    have hpos : (0 : ℝ) < ρ * q := mul_pos hρ (by exact_mod_cast hq)
    linarith
  calc ((Finset.univ.filter fun i => A.ψ i a b = true).card : ℝ)
      ≤ ((Finset.univ.filter fun i => ¬ A.LocallyFarFromSat i a b ρ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ε * R := hrobust a hfar b

/-! ### Local views (Definition 3.3), for composition

`composeRobust` applies an inner assignment tester to each output circuit `ψ i`, viewed as a
Boolean circuit over only the (at most `q`) variables it reads. The following definitions give
this local view of `support i` as a type, with the evaluation and extension maps relating it to
the global assignments `(X → Bool) × (Y → Bool)`. -/

/-- The local-view type of `support i`: the (at most `q`) coordinates that `ψ i` actually reads
(Definition 3.3). -/
def Loc (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) : Type :=
  {z : X ⊕ Y // z ∈ A.support i}

instance instFintypeLoc (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) : Fintype (A.Loc i) :=
  FinsetCoe.fintype _

instance instDecidableEqLoc (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) :
    DecidableEq (A.Loc i) :=
  Subtype.instDecidableEq

theorem card_loc_le (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) :
    Fintype.card (A.Loc i) ≤ q := by
  have : Fintype.card (A.Loc i) = (A.support i).card := Fintype.card_coe _
  rw [this]
  exact A.support_card_le i

/-- Extend a local-view assignment to a full `X`-assignment, filling unread coordinates with
`false` (this choice never matters: `ψ i` doesn't depend on those, by `reads_support`). -/
def locExtendX (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) (σ : A.Loc i → Bool) : X → Bool :=
  fun x => if h : (Sum.inl x : X ⊕ Y) ∈ A.support i then σ ⟨Sum.inl x, h⟩ else false

/-- Extend a local-view assignment to a full `Y`-assignment, filling unread coordinates with
`false`. -/
def locExtendY (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) (σ : A.Loc i → Bool) : Y → Bool :=
  fun y => if h : (Sum.inr y : X ⊕ Y) ∈ A.support i then σ ⟨Sum.inr y, h⟩ else false

/-- `ψ i`, viewed as a Boolean circuit purely over its own local-view type `Loc i`. -/
def locEval (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) (σ : A.Loc i → Bool) : Bool :=
  A.ψ i (A.locExtendX i σ) (A.locExtendY i σ)

/-- The restriction of a global assignment `(a, b)` to the local-view type `Loc i`. -/
def restrict (A : AssignmentTester X Y φ R q δ ε) (i : Fin R) (a : X → Bool) (b : Y → Bool) :
    A.Loc i → Bool :=
  fun z => Sum.elim a b z.1

@[simp] theorem restrict_apply (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a : X → Bool) (b : Y → Bool) (z : A.Loc i) :
    A.restrict i a b z = Sum.elim a b z.1 := rfl

/-- Evaluating `locEval` on the restriction of a global assignment agrees with evaluating `ψ i`
directly. -/
theorem locEval_restrict (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a : X → Bool) (b : Y → Bool) :
    A.locEval i (A.restrict i a b) = A.ψ i a b := by
  symm
  apply A.reads_support i a (A.locExtendX i (A.restrict i a b)) b (A.locExtendY i (A.restrict i a b))
  · intro x hx
    simp [locExtendX, restrict, hx]
  · intro y hy
    simp [locExtendY, restrict, hy]

/-- Restricting the canonical extension of a local-view assignment recovers it exactly: `restrict`
and `locExtendX`/`locExtendY` are mutually inverse on `Loc i`. -/
theorem restrict_locExtend (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (σ : A.Loc i → Bool) :
    A.restrict i (A.locExtendX i σ) (A.locExtendY i σ) = σ := by
  funext z
  obtain ⟨z1, hz1⟩ := z
  cases z1 with
  | inl x => simp [restrict, locExtendX, hz1]
  | inr y => simp [restrict, locExtendY, hz1]

/-- The Hamming distance between two local-view assignments, matching `restrictedHammingDist`
under `restrict`. -/
theorem restrictedHammingDist_eq_card (A : AssignmentTester X Y φ R q δ ε) (i : Fin R)
    (a a' : X → Bool) (b b' : Y → Bool) :
    A.restrictedHammingDist i a a' b b' =
      (Finset.univ.filter fun z : A.Loc i => A.restrict i a b z ≠ A.restrict i a' b' z).card := by
  rw [restrictedHammingDist]
  refine Finset.card_bij
    (fun z hz => (⟨z, (Finset.mem_filter.mp hz).1⟩ : A.Loc i)) ?_ ?_ ?_
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [restrict] using hz'⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    exact congrArg Subtype.val heq
  · intro z hz
    obtain ⟨z0, hz0⟩ := z
    have hz' := (Finset.mem_filter.mp hz).2
    refine ⟨z0, Finset.mem_filter.mpr ⟨hz0, ?_⟩, rfl⟩
    simpa [restrict] using hz'

end AssignmentTester

/-- "There is an assignment tester with parameters `(R, q, δ, ε)` for every circuit on at most
`bound` Boolean variables."

This universally quantified statement represents the paper's *reduction* (a construction that
works uniformly for every circuit `φ` of the relevant size); it is the hypothesis needed to apply
the inner assignment tester to an arbitrary outer circuit during composition. -/
def HasAssignmentTesterOfSize (bound R q : ℕ) (δ ε : ℝ) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'], Fintype.card X' ≤ bound →
    ∀ φ' : (X' → Bool) → Prop,
      ∃ (Y' : Type) (_ : Fintype Y') (_ : DecidableEq Y'),
        Nonempty (AssignmentTester X' Y' φ' R q δ ε)

/-- An `AssignmentTester` whose output circuits are given indexed by a `Fintype ι` together with a
bijection `ι ≃ Fin R`, rather than by `Fin R` directly. Composition produces circuits indexed by
`Fin R1 × Fin R2`, which are reindexed along `finProdFinEquiv` with this construction. -/
def ofIndexEquiv {ι : Type} [Fintype ι] [DecidableEq ι] {φ : (X → Bool) → Prop} {R q : ℕ}
    {δ ε : ℝ} (e : ι ≃ Fin R) (ψ' : ι → (X → Bool) → (Y → Bool) → Bool)
    (support' : ι → Finset (X ⊕ Y)) (hcard : ∀ k, (support' k).card ≤ q)
    (hreads : ∀ k (a a' : X → Bool) (b b' : Y → Bool),
      (∀ x, Sum.inl x ∈ support' k → a x = a' x) → (∀ y, Sum.inr y ∈ support' k → b y = b' y) →
      ψ' k a b = ψ' k a' b')
    (hcomplete : ∀ a, φ a → ∃ b, ∀ k, ψ' k a b = true)
    (hsound : ∀ a, IsFarFromSat φ a δ → ∀ b,
      ((Finset.univ.filter fun k : ι => ψ' k a b = true).card : ℝ) ≤ ε * Fintype.card ι) :
    AssignmentTester X Y φ R q δ ε where
  ψ := fun k => ψ' (e.symm k)
  support := fun k => support' (e.symm k)
  support_card_le := fun k => hcard (e.symm k)
  reads_support := fun k a a' b b' ha hb => hreads (e.symm k) a a' b b' ha hb
  completeness := fun a ha => by
    obtain ⟨b, hb⟩ := hcomplete a ha
    exact ⟨b, fun k => hb (e.symm k)⟩
  soundness := fun a hfar b => by
    have heq : (Finset.univ.filter fun k : Fin R => ψ' (e.symm k) a b = true).card
        = (Finset.univ.filter fun k' : ι => ψ' k' a b = true).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp e.symm (fun k' => if ψ' k' a b = true then 1 else 0)
    have hs := hsound a hfar b
    have hRι : (Fintype.card ι : ℝ) = (R : ℝ) := by
      rw [← Fintype.card_fin R, Fintype.card_congr e]
    calc ((Finset.univ.filter fun k : Fin R => ψ' (e.symm k) a b = true).card : ℝ)
        = ((Finset.univ.filter fun k' : ι => ψ' k' a b = true).card : ℝ) := by exact_mod_cast heq
      _ ≤ ε * Fintype.card ι := hs
      _ = ε * R := by rw [hRι]

/-! ### The composed tester of `composeRobust`

The pieces of the composed tester's construction, as top-level definitions with all data as
explicit arguments, so that `simp`/`show` can unfold them by their equation lemmas. -/

/-- The new auxiliary variable type: `A1`'s own `Y`, plus a fresh copy of each inner tester's
auxiliary variables, one per output circuit of `A1`. -/
def ComposeY3 {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (_A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type) : Type :=
  Y ⊕ (Σ i : Fin R1, Y2 i)

instance instFintypeComposeY3 {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    [∀ i, Fintype (Y2 i)] : Fintype (ComposeY3 A1 Y2) := by
  unfold ComposeY3; infer_instance

instance instDecidableEqComposeY3 {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    [∀ i, DecidableEq (Y2 i)] : DecidableEq (ComposeY3 A1 Y2) := by
  unfold ComposeY3; infer_instance

/-- The `Y`-part of a `ComposeY3`-assignment. -/
def composeBOf {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    (y3 : ComposeY3 A1 Y2 → Bool) : Y → Bool :=
  fun y => y3 (Sum.inl y)

/-- The `Y2 i`-part of a `ComposeY3`-assignment. -/
def composeY2Of {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    (y3 : ComposeY3 A1 Y2 → Bool) : ∀ i, Y2 i → Bool :=
  fun i yy => y3 (Sum.inr ⟨i, yy⟩)

/-- The map sending a coordinate of inner tester `i`'s local view (`A1.Loc i ⊕ Y2 i`) back to a
coordinate of the composed tester's variable space `X ⊕ ComposeY3 A1 Y2`. -/
def composeEmbed {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type) (i : Fin R1) :
    (A1.Loc i ⊕ Y2 i) → (X ⊕ ComposeY3 A1 Y2) :=
  fun z => Sum.elim
    (fun w : A1.Loc i => Sum.elim (fun x => Sum.inl x) (fun y => Sum.inr (Sum.inl y)) w.1)
    (fun yy => Sum.inr (Sum.inr (⟨i, yy⟩ : Σ i, Y2 i))) z

@[simp] theorem composeEmbed_inl_inl {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type) (i : Fin R1)
    (x : X) (hx : (Sum.inl x : X ⊕ Y) ∈ A1.support i) :
    composeEmbed A1 Y2 i (Sum.inl ⟨Sum.inl x, hx⟩) = Sum.inl x := rfl

@[simp] theorem composeEmbed_inl_inr {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type) (i : Fin R1)
    (y : Y) (hy : (Sum.inr y : X ⊕ Y) ∈ A1.support i) :
    composeEmbed A1 Y2 i (Sum.inl ⟨Sum.inr y, hy⟩) = Sum.inr (Sum.inl y) := rfl

@[simp] theorem composeEmbed_inr {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type) (i : Fin R1) (yy : Y2 i) :
    composeEmbed A1 Y2 i (Sum.inr yy) = Sum.inr (Sum.inr ⟨i, yy⟩) := rfl

variable {R2 q2 : ℕ} {δ2 ε2 : ℝ}

/-- `ψ` for the composed tester: run `A2 p.1` (the inner tester at outer index `p.1`) on `A2
p.1`'s own local view, extracted from `(a, y3)`. -/
def composePsi {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    [∀ i, Fintype (Y2 i)] [∀ i, DecidableEq (Y2 i)]
    (A2 : ∀ i, AssignmentTester (A1.Loc i) (Y2 i) (fun σ => A1.locEval i σ = true) R2 q2 δ2 ε2)
    (p : Fin R1 × Fin R2) (a : X → Bool) (y3 : ComposeY3 A1 Y2 → Bool) : Bool :=
  (A2 p.1).ψ p.2 (A1.restrict p.1 a (composeBOf A1 Y2 y3)) (composeY2Of A1 Y2 y3 p.1)

/-- `support` for the composed tester. -/
def composeSupport {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (Y2 : Fin R1 → Type)
    [∀ i, Fintype (Y2 i)] [∀ i, DecidableEq (Y2 i)]
    (A2 : ∀ i, AssignmentTester (A1.Loc i) (Y2 i) (fun σ => A1.locEval i σ = true) R2 q2 δ2 ε2)
    (p : Fin R1 × Fin R2) : Finset (X ⊕ ComposeY3 A1 Y2) :=
  ((A2 p.1).support p.2).image (composeEmbed A1 Y2 p.1)

/-- **Lemma 3.5** (composition given robustness).

If `A1` is `ρ`-robust and `A2` is an assignment-tester reduction applicable to any circuit on at
most `q1` variables (in particular, to each output circuit of `A1`) with distance parameter
`δ2 ≤ ρ`, then composing them ("plug `A2` into every output circuit of `A1`") yields an
assignment tester for `φ` with `R1 * R2` output circuits, query complexity `q2`, distance `δ1`
and error `ε1 + ε2`. The paper calls this step "trivially sound"; the formal construction
applies a separate copy of `A2` to the local view of each `A1`-circuit.

The statement has three hypotheses not in the paper's statement: `0 < q1` (Definition 3.1
implicitly assumes `q ≥ 1`), `0 ≤ δ2` (distance parameters are relative Hamming distance
thresholds, in `[0, 1]`; `relDist_nonneg`), and `0 ≤ ε2` (error parameters are fractions of
accepting circuits). They exclude degenerate cases (an empty `A1.support i`, or a negative error
term in a counting step). -/
theorem composeRobust {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) {ρ : ℝ} (hrobust : A1.IsRobust ρ) (hq1 : 0 < q1)
    {R2 q2 : ℕ} {δ2 ε2 : ℝ} (hA2 : HasAssignmentTesterOfSize q1 R2 q2 δ2 ε2) (hδ2 : δ2 ≤ ρ)
    (hδ2nonneg : 0 ≤ δ2) (hε2nonneg : 0 ≤ ε2) :
    ∃ (Y3 : Type) (_ : Fintype Y3) (_ : DecidableEq Y3),
      Nonempty (AssignmentTester X Y3 φ (R1 * R2) q2 δ1 (ε1 + ε2)) := by
  -- Step 1: for each outer circuit `i`, an inner tester for its local view.
  have hex : ∀ i : Fin R1, ∃ (Y2 : Type) (_ : Fintype Y2) (_ : DecidableEq Y2),
      Nonempty (AssignmentTester (A1.Loc i) Y2 (fun σ => A1.locEval i σ = true) R2 q2 δ2 ε2) :=
    fun i => hA2 (A1.Loc i) (A1.card_loc_le i) (fun σ => A1.locEval i σ = true)
  choose Y2 instFY2 instDY2 hNon using hex
  let : ∀ i, Fintype (Y2 i) := instFY2
  let : ∀ i, DecidableEq (Y2 i) := instDY2
  have A2 : ∀ i, AssignmentTester (A1.Loc i) (Y2 i) (fun σ => A1.locEval i σ = true) R2 q2 δ2 ε2 :=
    fun i => (hNon i).some
  -- Step 2: the new auxiliary variable type, `A1`'s own `Y` plus a fresh copy of each
  -- `A2 i`'s auxiliary variables.
  refine ⟨ComposeY3 A1 Y2, inferInstance, inferInstance, ⟨?_⟩⟩
  -- Step 3: `composeSupport A1 Y2 A2` reads at most `q2` variables.
  have hcard3 : ∀ p : Fin R1 × Fin R2, (composeSupport A1 Y2 A2 p).card ≤ q2 := by
    intro p
    calc (composeSupport A1 Y2 A2 p).card
        ≤ ((A2 p.1).support p.2).card := Finset.card_image_le
      _ ≤ q2 := (A2 p.1).support_card_le p.2
  -- Step 4: `composePsi A1 Y2 A2 p` depends only on the restriction of the assignment to
  -- `composeSupport A1 Y2 A2 p`.
  have hreads3 : ∀ p (a a' : X → Bool) (y3 y3' : ComposeY3 A1 Y2 → Bool),
      (∀ x, Sum.inl x ∈ composeSupport A1 Y2 A2 p → a x = a' x) →
      (∀ y3c, Sum.inr y3c ∈ composeSupport A1 Y2 A2 p → y3 y3c = y3' y3c) →
      composePsi A1 Y2 A2 p a y3 = composePsi A1 Y2 A2 p a' y3' := by
    intro p a a' y3 y3' ha hy3
    show (A2 p.1).ψ p.2 (A1.restrict p.1 a (composeBOf A1 Y2 y3)) (composeY2Of A1 Y2 y3 p.1)
        = (A2 p.1).ψ p.2 (A1.restrict p.1 a' (composeBOf A1 Y2 y3')) (composeY2Of A1 Y2 y3' p.1)
    apply (A2 p.1).reads_support p.2
    · rintro ⟨wv, hwv⟩ hw
      rcases wv with x | y
      · have hmem : (Sum.inl x : X ⊕ ComposeY3 A1 Y2) ∈ composeSupport A1 Y2 A2 p :=
          Finset.mem_image.mpr
            ⟨Sum.inl ⟨Sum.inl x, hwv⟩, hw, composeEmbed_inl_inl A1 Y2 p.1 x hwv⟩
        have hax := ha x hmem
        simp [AssignmentTester.restrict, hax]
      · have hmem : (Sum.inr (Sum.inl y) : X ⊕ ComposeY3 A1 Y2) ∈ composeSupport A1 Y2 A2 p :=
          Finset.mem_image.mpr
            ⟨Sum.inl ⟨Sum.inr y, hwv⟩, hw, composeEmbed_inl_inr A1 Y2 p.1 y hwv⟩
        have hby := hy3 (Sum.inl y) hmem
        simpa [AssignmentTester.restrict, composeBOf] using hby
    · intro yy hyy
      have hmem : (Sum.inr (Sum.inr (⟨p.1, yy⟩ : Σ i, Y2 i)) : X ⊕ ComposeY3 A1 Y2) ∈
          composeSupport A1 Y2 A2 p :=
        Finset.mem_image.mpr ⟨Sum.inr yy, hyy, composeEmbed_inr A1 Y2 p.1 yy⟩
      have hyy2 := hy3 (Sum.inr (⟨p.1, yy⟩ : Σ i, Y2 i)) hmem
      simpa [composeY2Of] using hyy2
  -- Step 5: completeness. A satisfying `a` extends via `A1`'s own witness `b`, plus each
  -- `A2 i`'s own witness applied to `(a, b)`'s local view.
  have hcomplete3 : ∀ a, φ a → ∃ y3 : ComposeY3 A1 Y2 → Bool, ∀ p, composePsi A1 Y2 A2 p a y3 = true := by
    intro a ha
    obtain ⟨b, hb⟩ := A1.completeness a ha
    have hex2 : ∀ i, ∃ y2i : Y2 i → Bool, ∀ j, (A2 i).ψ j (A1.restrict i a b) y2i = true := by
      intro i
      apply (A2 i).completeness
      show A1.locEval i (A1.restrict i a b) = true
      rw [A1.locEval_restrict]
      exact hb i
    choose y2choice hy2choice using hex2
    refine ⟨Sum.elim b (fun p : Σ i, Y2 i => y2choice p.1 p.2), fun p => ?_⟩
    have hbeq : composeBOf A1 Y2 (Sum.elim b (fun p : Σ i, Y2 i => y2choice p.1 p.2)) = b := by
      funext y; simp [composeBOf]
    have hy2eq : composeY2Of A1 Y2 (Sum.elim b (fun p : Σ i, Y2 i => y2choice p.1 p.2)) p.1
        = y2choice p.1 := by
      funext yy; simp [composeY2Of]
    show (A2 p.1).ψ p.2
        (A1.restrict p.1 a (composeBOf A1 Y2 (Sum.elim b (fun p : Σ i, Y2 i => y2choice p.1 p.2))))
        (composeY2Of A1 Y2 (Sum.elim b (fun p : Σ i, Y2 i => y2choice p.1 p.2)) p.1) = true
    rw [hbeq, hy2eq]
    exact hy2choice p.1 p.2
  -- Step 6: for a `LocallyFarFromSat` index `i`, the local restriction is `δ2`-far from
  -- `A2 i`'s own circuit, so `A2 i`'s soundness applies to it.
  have hfar2 : ∀ (a : X → Bool) (b : Y → Bool) (i : Fin R1), A1.LocallyFarFromSat i a b ρ →
      IsFarFromSat (fun σ : A1.Loc i → Bool => A1.locEval i σ = true) (A1.restrict i a b) δ2 := by
    intro a b i hlocal σ' hσ'
    have hround : A1.restrict i (A1.locExtendX i σ') (A1.locExtendY i σ') = σ' :=
      A1.restrict_locExtend i σ'
    have hacc : A1.ψ i (A1.locExtendX i σ') (A1.locExtendY i σ') = true := by
      rw [← A1.locEval_restrict i (A1.locExtendX i σ') (A1.locExtendY i σ'), hround]
      exact hσ'
    have hdist := hlocal (A1.locExtendX i σ') (A1.locExtendY i σ') hacc
    rw [A1.restrictedHammingDist_eq_card, hround] at hdist
    show δ2 ≤ relDist (A1.restrict i a b) σ'
    unfold relDist
    rcases eq_or_ne (Fintype.card (A1.Loc i)) 0 with hz | hz
    · have hempty : IsEmpty (A1.Loc i) := Fintype.card_eq_zero_iff.mp hz
      have hhz0 : (Finset.univ.filter fun z : A1.Loc i =>
          A1.restrict i a b z ≠ σ' z).card = 0 := by
        simp [Finset.univ_eq_empty]
      rw [hhz0] at hdist
      have hq1pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
      have hdist' : ρ * (q1 : ℝ) ≤ 0 := by simpa using hdist
      have hρnp : ρ ≤ 0 := by
        by_contra hρpos
        push Not at hρpos
        have hpos2 : 0 < ρ * (q1 : ℝ) := mul_pos hρpos hq1pos
        linarith
      have hδ2np : δ2 ≤ 0 := hδ2.trans hρnp
      rw [hz]
      simpa using hδ2np
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card (A1.Loc i) : ℝ))]
      have hcardle : (Fintype.card (A1.Loc i) : ℝ) ≤ (q1 : ℝ) := by
        exact_mod_cast A1.card_loc_le i
      have h1 : δ2 * (Fintype.card (A1.Loc i) : ℝ) ≤ δ2 * (q1 : ℝ) :=
        mul_le_mul_of_nonneg_left hcardle hδ2nonneg
      have h2 : δ2 * (q1 : ℝ) ≤ ρ * (q1 : ℝ) :=
        mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg q1)
      calc δ2 * (Fintype.card (A1.Loc i) : ℝ) ≤ δ2 * (q1 : ℝ) := h1
        _ ≤ ρ * (q1 : ℝ) := h2
        _ ≤ _ := hdist
  -- Step 7: soundness proper. Split the `(i, j)` count fiberwise over `i`, bound each fiber by
  -- `R2` for the (few, `≤ ε1 R1`) bad `i`'s and by `ε2 R2` (`A2 i`'s own soundness, via `hfar2`)
  -- for the good ones.
  have hsound3 : ∀ a, IsFarFromSat φ a δ1 → ∀ y3 : ComposeY3 A1 Y2 → Bool,
      ((Finset.univ.filter fun p : Fin R1 × Fin R2 =>
        composePsi A1 Y2 A2 p a y3 = true).card : ℝ) ≤ (ε1 + ε2) * Fintype.card (Fin R1 × Fin R2) := by
    intro a hfar y3
    set b := composeBOf A1 Y2 y3 with hbdef
    have hbad1 := hrobust a hfar b
    set bad1 := Finset.univ.filter fun i : Fin R1 => ¬ A1.LocallyFarFromSat i a b ρ with hbad1def
    have hfiber : (Finset.univ.filter fun p : Fin R1 × Fin R2 =>
          composePsi A1 Y2 A2 p a y3 = true).card
        = ∑ i : Fin R1,
            (Finset.univ.filter fun j : Fin R2 => composePsi A1 Y2 A2 (i, j) a y3 = true).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1
      funext i
      rw [Finset.card_filter]
    have hbound : ∀ i : Fin R1,
        ((Finset.univ.filter fun j : Fin R2 =>
          composePsi A1 Y2 A2 (i, j) a y3 = true).card : ℝ)
          ≤ (if i ∈ bad1 then (R2 : ℝ) else ε2 * R2) := by
      intro i
      by_cases hi : i ∈ bad1
      · simp only [hi, ite_true]
        calc ((Finset.univ.filter fun j : Fin R2 =>
              composePsi A1 Y2 A2 (i, j) a y3 = true).card : ℝ)
            ≤ ((Finset.univ : Finset (Fin R2)).card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
          _ = (R2 : ℝ) := by simp
      · simp only [hi, ite_false]
        have hgood : A1.LocallyFarFromSat i a b ρ := by
          rw [hbad1def] at hi
          simpa using hi
        have hfar2i := hfar2 a b i hgood
        have hsoundi := (A2 i).soundness (A1.restrict i a b) hfar2i (composeY2Of A1 Y2 y3 i)
        have heq : (Finset.univ.filter fun j : Fin R2 =>
              composePsi A1 Y2 A2 (i, j) a y3 = true)
            = (Finset.univ.filter fun j : Fin R2 =>
              (A2 i).ψ j (A1.restrict i a b) (composeY2Of A1 Y2 y3 i) = true) := by
          apply Finset.filter_congr
          intro j _
          rfl
        rw [heq]
        exact hsoundi
    have hsum1 : ((Finset.univ.filter fun p : Fin R1 × Fin R2 =>
          composePsi A1 Y2 A2 p a y3 = true).card : ℝ)
        = ∑ i : Fin R1, ((Finset.univ.filter fun j : Fin R2 =>
            composePsi A1 Y2 A2 (i, j) a y3 = true).card : ℝ) := by
      rw [hfiber, Nat.cast_sum]
    have hsum2 : ∑ i : Fin R1, ((Finset.univ.filter fun j : Fin R2 =>
            composePsi A1 Y2 A2 (i, j) a y3 = true).card : ℝ)
        ≤ ∑ i : Fin R1, (if i ∈ bad1 then (R2 : ℝ) else ε2 * R2) :=
      Finset.sum_le_sum fun i _ => hbound i
    have hε2R2nonneg : (0 : ℝ) ≤ ε2 * R2 := mul_nonneg hε2nonneg (Nat.cast_nonneg R2)
    have hsum3 : ∑ i : Fin R1, (if i ∈ bad1 then (R2 : ℝ) else ε2 * R2)
        ≤ ∑ i : Fin R1, ((if i ∈ bad1 then (R2 : ℝ) else 0) + ε2 * R2) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ bad1
      · simp only [hi, ite_true]
        linarith [hε2R2nonneg]
      · simp [hi]
    have hsum4 : ∑ i : Fin R1, ((if i ∈ bad1 then (R2 : ℝ) else 0) + ε2 * R2)
        = (∑ i : Fin R1, (if i ∈ bad1 then (R2 : ℝ) else 0)) + (R1 : ℝ) * (ε2 * R2) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_const, Finset.card_fin]
      simp [nsmul_eq_mul]
    have hsum5 : (∑ i : Fin R1, (if i ∈ bad1 then (R2 : ℝ) else 0)) = (bad1.card : ℝ) * R2 := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    have hcardprod : (Fintype.card (Fin R1 × Fin R2) : ℝ) = (R1 : ℝ) * (R2 : ℝ) := by
      have hcp : Fintype.card (Fin R1 × Fin R2) = R1 * R2 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [hcp]; push_cast; ring
    have hR2nonneg : (0 : ℝ) ≤ (R2 : ℝ) := Nat.cast_nonneg R2
    have hbad1R2 : (bad1.card : ℝ) * (R2 : ℝ) ≤ (ε1 * R1) * R2 :=
      mul_le_mul_of_nonneg_right hbad1 hR2nonneg
    have hfinal : ((Finset.univ.filter fun p : Fin R1 × Fin R2 =>
          composePsi A1 Y2 A2 p a y3 = true).card : ℝ) ≤ (ε1 + ε2) * ((R1 : ℝ) * (R2 : ℝ)) := by
      nlinarith [hsum1, hsum2, hsum3, hsum4, hsum5, hbad1R2]
    rw [hcardprod]
    exact hfinal
  exact ofIndexEquiv finProdFinEquiv (composePsi A1 Y2 A2) (composeSupport A1 Y2 A2)
    hcard3 hreads3 hcomplete3 hsound3

/-- **Lemma 3.6** (generic robustization).

Every assignment tester can be transformed into a `ρ`-robust one for some `ρ > 0` (the paper's
`ρ = Ω(1/q)`; here `ρ = 1/(q+1)`). The paper's proof encodes the (large-alphabet) `Y` variables
with an error-correcting code (Lemma 2.1); in this file's model with Boolean `Y` variables (width
`w = 1`, see the module docstring) that step is unnecessary: `AssignmentTester.isRobust_self`
proves that every tester is already `1/(q+1)`-robust as a consequence of ordinary soundness
(Definition 3.1) and `reads_support`, with no change to `Y`, `q`, `δ`, or `ε`. See that theorem's
docstring for why this depends on `w = 1`. `PCP.DinurReingold.Codes.Lemma21` contains a
(repetition-code) instance of Lemma 2.1, as a model with `w > 1` would need. -/
theorem exists_robustize {φ : (X → Bool) → Prop} {R q : ℕ} {δ ε : ℝ}
    (A : AssignmentTester X Y φ R q δ ε) :
    ∃ (Y' : Type) (_ : Fintype Y') (_ : DecidableEq Y') (q' : ℕ) (ρ : ℝ), 0 < ρ ∧
      ∃ A' : AssignmentTester X Y' φ R q' δ ε, A'.IsRobust ρ :=
  ⟨Y, inferInstance, inferInstance, q, 1 / ((q : ℝ) + 1), by positivity, A, A.isRobust_self⟩

/-- **Theorem 3.7** (generic composition).

Combining Lemma 3.6 (robustize the outer tester `A1`) with Lemma 3.5 (compose the now-robust
`A1` against any inner reduction `A2` applicable at the relevant size, provided its distance
parameter `δ2` is small enough relative to `q1`) composes *any* two assignment testers, with no
prior robustness assumption on either.

The proof applies `composeRobust` (Lemma 3.5) directly to `AssignmentTester.isRobust_self`
(Lemma 3.6's underlying fact). In this file's `w = 1` model, `isRobust_self` robustizes `A1`
*without changing `X`, `Y`, `q1`, `δ1`, or `ε1`*, so `hA2`'s bound of `q1` applies to the
robustized tester as well. Going through `exists_robustize` instead would lose the fact that its
witness `q'` equals `q1`, which is needed to apply `hA2` to the robustized tester.

The paper's schematic condition "`δ2 ≤ 1/(c₂q1)`" is made precise as `δ2 * (q1 + 1) ≤ 1`
(i.e. `δ2 ≤ 1/(q1 + 1) = ρ` from `isRobust_self`). The theorem also carries the same `0 < q1`,
`0 ≤ δ2`, `0 ≤ ε2` hypotheses as `composeRobust`. -/
theorem composeGeneric {φ : (X → Bool) → Prop} {R1 q1 : ℕ} {δ1 ε1 : ℝ}
    (A1 : AssignmentTester X Y φ R1 q1 δ1 ε1) (hq1 : 0 < q1)
    {R2 q2 : ℕ} {δ2 ε2 : ℝ} (hA2 : HasAssignmentTesterOfSize q1 R2 q2 δ2 ε2)
    (hδ2 : δ2 * ((q1 : ℝ) + 1) ≤ 1) (hδ2nonneg : 0 ≤ δ2) (hε2nonneg : 0 ≤ ε2) :
    ∃ (Y3 : Type) (_ : Fintype Y3) (_ : DecidableEq Y3),
      Nonempty (AssignmentTester X Y3 φ (R1 * R2) q2 δ1 (ε1 + ε2)) := by
  have hρle : δ2 ≤ 1 / ((q1 : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact hδ2
  exact composeRobust A1 A1.isRobust_self hq1 hA2 hρle hδ2nonneg hε2nonneg

end

end
end PCP.DinurReingold
