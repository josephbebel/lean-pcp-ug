import PCP.DFKRS.Foundations
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The Subspace-vs-Point sampler

This file defines the Subspace-vs-Point (SP) sampler of Lemma 4.2 of
Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP: towards a
polynomially-small error-probability". The sampler

1. samples a base point `z ∈ F^d`;
2. samples `k+2` direction vectors `u₁, …, u_{k+2} ∈ F^d`;
3. forms the affine subspace `H = { z + ∑_{i=1}^{k+2} t_i u_i : t ∈ F^{k+2} }`;
4. reads from the prover the restriction of a candidate low-degree function (LDF) to `H`, a
   polynomial in `t_1, …, t_{k+2}` of degree at most `r`;
5. selects `k` active point queries on `H`.

The SP reader evaluates the prover's restriction to `H` at the `k` active points and outputs
these values; Lemma 4.2 is the soundness of this reader.

The file defines the random data and the deterministic computation of `H` and of the active
points, and proves that a sampled point of `H` is exactly uniform in `F^d`
(`affineMap_eventProb_eq`). The probabilistic analysis (Lemma 4.6 and Claims 4.7–4.16) is in the
other modules of `PCP.DFKRS.SubspaceVsPoint`.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators

noncomputable section

variable {F : Type*}

/-! ### Sampler data

The sampler's random choices: a base point, `k+2` direction vectors, and the parameters of the
`k` active point queries on the subspace. -/

/-- The random data sampled by the Subspace-vs-Point procedure for a domain
of dimension `d` with `k` active queries.

Fields:
* `basePoint` — `z ∈ F^d`, the affine origin of `H`.
* `directions` — the `k+2` direction vectors `u₁, …, u_{k+2}`.
* `activeQueries` — the `k` selected parameters `t ∈ F^{k+2}` indexing the
  active point queries on `H`. -/
structure SPRand (F : Type*) (d k : ℕ) where
  basePoint : Fin d → F
  directions : Fin (k + 2) → Fin d → F
  activeQueries : Fin k → Fin (k + 2) → F

/-- `SPRand` is equivalent to the product of its fields. -/
def SPRand.equivProd (F : Type*) (d k : ℕ) :
    SPRand F d k ≃
    ((Fin d → F) × (Fin (k + 2) → Fin d → F) × (Fin k → Fin (k + 2) → F)) where
  toFun R := (R.basePoint, R.directions, R.activeQueries)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := by rintro ⟨bp, dirs, aq⟩; rfl
  right_inv := by rintro ⟨bp, dirs, aq⟩; rfl

instance {F : Type*} [Fintype F] {d k : ℕ} : Fintype (SPRand F d k) :=
  Fintype.ofEquiv _ (SPRand.equivProd F d k).symm

variable [CommSemiring F]

/-- The affine subspace `H` determined by the sampler's data: the image of
`F^{k+2}` under `t ↦ basePoint + ∑ᵢ tᵢ · directionsᵢ`. -/
def SPRand.affineMap {d k : ℕ} (R : SPRand F d k) (t : Fin (k + 2) → F) :
    Fin d → F :=
  fun j => R.basePoint j + ∑ i : Fin (k + 2), t i * R.directions i j

/-- The `i`-th active point query: evaluating `affineMap` at `R.activeQueries i`. -/
def SPRand.activePoint {d k : ℕ} (R : SPRand F d k) (i : Fin k) :
    Fin d → F := R.affineMap (R.activeQueries i)

/-! ### The sampled subspace point is exactly uniform

The SP sampler chooses a uniform base point `z`, so a point `z + ∑ᵢ tᵢ·uᵢ` of the sampled
subspace is exactly uniformly distributed in `F^d`. This is the point-level part of DFKRS
Claim 4.13; the statistical distance in that claim comes only from the choice of the
subspace. -/

/-- Reshaping the sampler data `(SPRand, t)` so the (uniform) base point is the first
coordinate, isolating it from the directions/queries/parameter as auxiliary data. -/
def sprandReshape (F : Type*) (d k : ℕ) :
    SPRand F d k × (Fin (k + 2) → F) ≃
    (Fin d → F) ×
      ((Fin (k + 2) → Fin d → F) × (Fin k → Fin (k + 2) → F) × (Fin (k + 2) → F)) where
  toFun Rt := (Rt.1.basePoint, (Rt.1.directions, Rt.1.activeQueries, Rt.2))
  invFun w := (⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2)
  left_inv := by rintro ⟨⟨bp, dirs, aq⟩, t⟩; rfl
  right_inv := by rintro ⟨bp, dirs, aq, t⟩; rfl

/-- The SP sampler's subspace-point marginal is exactly uniform: for sampler data `R` and a
parameter `t`, both uniform, and any predicate `Q`, the probability of `Q (R.affineMap t)`
equals the probability of `Q` at a uniform point of `F^d`. -/
theorem affineMap_eventProb_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d k : ℕ} (Q : (Fin d → F) → Prop) :
    Probability.eventProb (fun Rt : SPRand F d k × (Fin (k + 2) → F) => Q (Rt.1.affineMap Rt.2)) =
    Probability.eventProb Q := by
  classical
  have step1 := DHK.eventProb_comp_equiv (sprandReshape F d k)
    (fun w : (Fin d → F) ×
        ((Fin (k + 2) → Fin d → F) × (Fin k → Fin (k + 2) → F) × (Fin (k + 2) → F)) =>
      Q (w.1 + fun j => ∑ i : Fin (k + 2), w.2.2.2 i * w.2.1 i j))
  have step2 := DHK.eventProb_add_shift_eq
    (fun rest : (Fin (k + 2) → Fin d → F) × (Fin k → Fin (k + 2) → F) × (Fin (k + 2) → F) =>
      fun j => ∑ i : Fin (k + 2), rest.2.2 i * rest.1 i j) Q
  exact step1.trans step2

/-! ### The restriction of an LDF to the subspace H

If `p : LDF F d r` is a candidate LDF on the ambient space, its restriction to `H` is
`t ↦ p.eval (R.affineMap t)`. Since the affine map is affine in `t`, this is a polynomial of
degree at most `r` in `t₁, …, t_{k+2}`. The SP reader receives such a polynomial from the
prover as its claimed restriction. -/

/-- The restriction of an LDF `p` to the subspace `H` determined by `R`,
viewed as a function `F^{k+2} → F`. -/
def restrictLDF {d r k : ℕ} (R : SPRand F d k) (p : LDF F d r)
    (t : Fin (k + 2) → F) : F :=
  p.eval (R.affineMap t)

/-! ### The SP reader

Given the prover's claimed restriction `qH : (Fin (k+2) → F) → F`, the SP reader outputs the
value of `qH` at the parameter of each active query. -/

/-- The SP reader's output at active point `i`: the prover-supplied value of
the restriction at the corresponding query parameter. -/
def spReaderOutput {d k : ℕ}
    (R : SPRand F d k) (qH : (Fin (k + 2) → F) → F) (i : Fin k) : F :=
  qH (R.activeQueries i)

/-- Consistency: if the prover's restriction `qH` is the restriction
of an LDF `p`, then the SP reader's output at active point `i` equals
`p.eval (R.activePoint i)`. -/
theorem spReaderOutput_eq_eval_of_restriction
    {d r k : ℕ} (R : SPRand F d k) (p : LDF F d r) (i : Fin k) :
    spReaderOutput R (restrictLDF R p) i = p.eval (R.activePoint i) := by
  unfold spReaderOutput restrictLDF SPRand.activePoint
  rfl

/-! ### Basic sampler identities -/

/-- At parameter `t = 0`, the affine subspace map returns the base point. -/
theorem SPRand.affineMap_zero {d k : ℕ} (R : SPRand F d k) :
    R.affineMap (0 : Fin (k + 2) → F) = R.basePoint := by
  funext j
  unfold SPRand.affineMap
  simp

/-- The restriction of `p` is the composition of `p.eval` with the affine map. -/
theorem restrictLDF_apply {d r k : ℕ}
    (R : SPRand F d k) (p : LDF F d r) (t : Fin (k + 2) → F) :
    restrictLDF R p t = p.eval (R.affineMap t) := rfl

/-- The restriction evaluated at `t = 0` equals `p.eval` at the base point. -/
theorem restrictLDF_zero {d r k : ℕ}
    (R : SPRand F d k) (p : LDF F d r) :
    restrictLDF R p (0 : Fin (k + 2) → F) = p.eval R.basePoint := by
  rw [restrictLDF_apply, R.affineMap_zero]

/-- The restriction of the zero LDF is the constant zero function. -/
@[simp] theorem restrictLDF_zero_ldf {d r k : ℕ}
    (R : SPRand F d k) (t : Fin (k + 2) → F) :
    restrictLDF R (LDF.zero d r : LDF F d r) t = 0 := by
  unfold restrictLDF
  simp

/-- The restriction of a constant LDF is the same constant function. -/
@[simp] theorem restrictLDF_const {d r k : ℕ}
    (R : SPRand F d k) (c : F) (t : Fin (k + 2) → F) :
    restrictLDF R (LDF.const d r c : LDF F d r) t = c := by
  unfold restrictLDF
  simp

end

end SubspaceVsPoint
end
end PCP.DFKRS
