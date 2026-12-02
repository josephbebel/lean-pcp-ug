import PCP.Polynomial.Arithmetization
import PCP.MRAlmostLinear.PowerSubstitution

/-!
# Harsha–Sudan §3.4: varieties through `k` prescribed points

This file formalizes the geometric vocabulary of §3.4 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

The MIP verifier of §3.4 replaces the *curve* through the `k` points of a constraint (as used by
Arora et al.) with an `r`-dimensional *variety*, cutting the degree from `k d` down to
`r k^{1/r} d`.  The pieces are:

* a variety `𝒱 : 𝔽^r → 𝔽^m` is an `m`-tuple of `r`-variate polynomials (`Variety`), of degree `D`
  when every coordinate has degree at most `D` (`Variety.DegreeLE`);
* the restriction `p|_𝒱` of an `m`-variate `p` to `𝒱` is the `r`-variate polynomial
  `Variety.restrict`, and restricting a degree-`d` polynomial to a degree-`D` variety gives degree
  at most `D d` (`Variety.totalDegree_restrict_le`);
* `Z_S(y₁,…,y_r) = ∏_{i} ∏_{a ∈ S} (y_i - a)` is the vanishing polynomial of the grid `S^r`
  (`zS`), of degree `r |S|`, vanishing exactly on the points with some coordinate in `S`;
* `𝒱⁽⁰⁾_{S,x₁,…,x_k}` is the canonical interpolating variety through the `k` points
  (`varietyZero`), `𝒱⁽¹⁾_{S,α} = ⟨α₁ Z_S, …, α_m Z_S⟩` (`varietyOne`), and their sum
  `𝒱_{S,α,x₁,…,x_k}` (`varietySA`) still passes through the `k` points while being "free" off the
  grid.

The last point is the content of step 2 of the MIP verifier: for `z ∈ (𝔽 - S)^r` the map `α ↦ 𝒱(z)`
is a bijection of `𝔽^m`, so the verifier may "reinterpret the randomness" (proof of Claim 12) and
pick `α` first, then `z`, obtaining `a = 𝒱(z)` uniform.  That bijection is `anchorAlphaEquiv`, and
it is valid exactly because `Z_S(z) ≠ 0` off the grid.

## Errata / formalization note

The paper writes "Let `S ⊆ 𝔽` be of cardinality `k^{1/r}`" and then "let `z₁,…,z_k` be some
canonical ordering of the points of `S^r`".  This tacitly assumes both that `k` is a perfect
`r`-th power *and* that `k^{1/r} ≤ |𝔽|`; neither is stated, and for general `k` no such `S`
exists.  The formalization therefore takes the grid `S : Finset F` and the enumeration
`E : Fin k ↪ (Fin r → S)` of the `k` prescribed points as *given data* rather than deriving them
from `k` and `r`.  (`PCP.exists_gridEmbedding` / `PCP.gridEmbeddingOfCardLe` produce such an
`E` from the hypothesis `k ≤ |S|^r`, which is the precise form of the paper's assumption.)
Consequently the degree bounds below read `r * S.card` rather than the paper's `r * k^{1/r}`; they agree when `|S| = k^{1/r}`.

## Main definitions

* `Variety`, `Variety.evalAt`, `Variety.DegreeLE`, `Variety.restrict`.
* `zS` — the grid vanishing polynomial `Z_S`.
* `varietyZero`, `varietyOne`, `varietySA` — `𝒱⁽⁰⁾`, `𝒱⁽¹⁾`, `𝒱_{S,α,x⃗}`.
* `alphaOf`, `anchorAlphaEquiv` — the anchoring bijection of step 2 of the MIP verifier.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F] {r m k D : ℕ}

/-! ## Varieties and restriction -/

/-- A variety `𝒱 : 𝔽^r → 𝔽^m` in the sense of §3.4: an `m`-tuple of `r`-variate
polynomials. -/
abbrev Variety (F : Type*) [Field F] (r m : ℕ) : Type _ :=
  Fin m → MvPolynomial (Fin r) F

namespace Variety

/-- The point `𝒱(y) ∈ 𝔽^m` cut out by a variety at `y ∈ 𝔽^r`. -/
def evalAt (V : Variety F r m) (y : Fin r → F) : Fin m → F :=
  fun i => MvPolynomial.eval y (V i)

omit [DecidableEq F] in
@[simp]
theorem evalAt_apply (V : Variety F r m) (y : Fin r → F) (i : Fin m) :
    V.evalAt y i = MvPolynomial.eval y (V i) := rfl

/-- `𝒱` is a variety of degree at most `D`. -/
def DegreeLE (V : Variety F r m) (D : ℕ) : Prop :=
  ∀ i, (V i).totalDegree ≤ D

/-- The restriction `p|_𝒱` of an `m`-variate polynomial to the variety `𝒱`. -/
def restrict (V : Variety F r m) (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin r) F :=
  MvPolynomial.aeval V P

omit [DecidableEq F] in
/-- Restriction commutes with evaluation: `p|_𝒱 (y) = p(𝒱(y))`. -/
theorem eval_restrict (V : Variety F r m) (P : MvPolynomial (Fin m) F) (y : Fin r → F) :
    MvPolynomial.eval y (V.restrict P) = MvPolynomial.eval (V.evalAt y) P := by
  rw [restrict, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have h : ((MvPolynomial.eval y).comp (algebraMap F (MvPolynomial (Fin r) F)))
      = RingHom.id F := by
    ext a; simp
  rw [h]
  rfl

omit [DecidableEq F] in
/-- **§3.4**: the restriction of a degree-`d` polynomial to a degree-`D` variety is a
polynomial of degree at most `D d`. -/
theorem totalDegree_restrict_le {V : Variety F r m} (hV : V.DegreeLE D)
    (P : MvPolynomial (Fin m) F) :
    (V.restrict P).totalDegree ≤ P.totalDegree * D :=
  PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le V hV P

end Variety

/-! ## The vanishing polynomial `Z_S` of the grid -/

/-- `Z_S(y₁,…,y_r) = ∏_{i=1}^{r} ∏_{a ∈ S} (y_i - a)`. -/
def zS (S : Finset F) : MvPolynomial (Fin r) F :=
  ∏ i : Fin r, ∏ a ∈ S, (MvPolynomial.X i - MvPolynomial.C a)

omit [DecidableEq F] in
theorem totalDegree_X_sub_C_le (i : Fin r) (a : F) :
    (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin r) F).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

omit [DecidableEq F] in
/-- `Z_S` has total degree at most `r |S|`. -/
theorem totalDegree_zS_le (S : Finset F) :
    (zS (r := r) S).totalDegree ≤ r * S.card := by
  classical
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hinner : ∀ i : Fin r,
      (∏ a ∈ S, (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin r) F)).totalDegree
        ≤ S.card := by
    intro i
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ a ∈ S, (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin r) F).totalDegree
        ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum fun a _ => totalDegree_X_sub_C_le i a
      _ = S.card := by simp
  calc ∑ i : Fin r,
        (∏ a ∈ S, (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin r) F)).totalDegree
      ≤ ∑ _i : Fin r, S.card := Finset.sum_le_sum fun i _ => hinner i
    _ = r * S.card := by simp

omit [DecidableEq F] in
@[simp]
theorem eval_zS (S : Finset F) (y : Fin r → F) :
    MvPolynomial.eval y (zS S) = ∏ i : Fin r, ∏ a ∈ S, (y i - a) := by
  simp [zS]

omit [DecidableEq F] in
/-- `Z_S` vanishes exactly on the points having some coordinate in `S`; in particular
`Z_S(z_i) = 0` for the grid points `z_i ∈ S^r`. -/
theorem eval_zS_eq_zero_iff (S : Finset F) (y : Fin r → F) :
    MvPolynomial.eval y (zS S) = 0 ↔ ∃ i, y i ∈ S := by
  classical
  rw [eval_zS, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨a, ha, hya⟩ := hi
    exact ⟨i, by rwa [sub_eq_zero.mp hya]⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Finset.prod_eq_zero_iff]
    exact ⟨y i, hi, sub_self _⟩

omit [DecidableEq F] in
/-- Off the grid, `Z_S` does not vanish — the fact that makes the anchoring bijection
`anchorAlphaEquiv` well defined (step 2 of the MIP verifier). -/
theorem eval_zS_ne_zero {S : Finset F} {y : Fin r → F} (hy : ∀ i, y i ∉ S) :
    MvPolynomial.eval y (zS S) ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := (eval_zS_eq_zero_iff S y).mp h
  exact hy i hi

/-! ## The three varieties of §3.4 -/

/-- The grid point `z_j ∈ S^r ⊆ 𝔽^r` indexed by `j`, i.e. the paper's canonical ordering
`z₁,…,z_k` of `S^r`, presented as an embedding `E`. -/
def node {S : Finset F} (E : Fin k ↪ (Fin r → S)) (j : Fin k) : Fin r → F :=
  fun i => ((E j) i : F)

omit [Field F] [DecidableEq F] in
theorem node_mem {S : Finset F} (E : Fin k ↪ (Fin r → S)) (j : Fin k) (i : Fin r) :
    node E j i ∈ S := (E j i).2

omit [DecidableEq F] in
/-- `Z_S(z_j) = 0`.

The hypothesis `0 < r` is needed and is left implicit by the paper: for `r = 0` the
product defining `Z_S` is empty, so `Z_S = 1` and vanishes nowhere. -/
@[simp]
theorem eval_zS_node {S : Finset F} (E : Fin k ↪ (Fin r → S)) (j : Fin k) (hr : 0 < r) :
    MvPolynomial.eval (node E j) (zS (r := r) S) = 0 :=
  (eval_zS_eq_zero_iff S _).mpr ⟨⟨0, hr⟩, node_mem E j _⟩

/-- `𝒱⁽⁰⁾_{S,x₁,…,x_k}`: the canonical interpolating variety through the `k` points
`x₁,…,x_k ∈ 𝔽^m`, obtained by applying the grid low-degree extension coordinatewise. -/
def varietyZero (S : Finset F) (E : Fin k ↪ (Fin r → S)) (x : Fin k → Fin m → F) :
    Variety F r m :=
  fun i => PCP.lowDegreeExtensionOfAssignment S r k E (fun j => x j i)

/-- `𝒱⁽⁰⁾` has degree at most `r (|S| - 1) ≤ r |S|` (the paper states `r|S|`). -/
theorem varietyZero_degreeLE (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) :
    (varietyZero S E x).DegreeLE (r * (S.card - 1)) := fun _ =>
  PCP.totalDegree_lowDegreeExtensionOfAssignment_le S r k E _

/-- `𝒱⁽⁰⁾(z_j) = x_j`: the interpolating variety passes through the `k` prescribed points. -/
theorem varietyZero_evalAt_node (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) (j : Fin k) :
    (varietyZero S E x).evalAt (node E j) = x j := by
  funext i
  exact PCP.eval_lowDegreeExtensionOfAssignment S r k E (fun j => x j i) j

/-- `𝒱⁽¹⁾_{S,α} = ⟨α₁ Z_S, …, α_m Z_S⟩`. -/
def varietyOne (S : Finset F) (α : Fin m → F) : Variety F r m :=
  fun i => MvPolynomial.C (α i) * zS S

omit [DecidableEq F] in
theorem varietyOne_degreeLE (S : Finset F) (α : Fin m → F) :
    (varietyOne (r := r) S α).DegreeLE (r * S.card) := by
  intro i
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa [MvPolynomial.totalDegree_C] using totalDegree_zS_le (r := r) S

/-- `𝒱_{S,α,x₁,…,x_k} = 𝒱⁽⁰⁾_{S,x₁,…,x_k} + 𝒱⁽¹⁾_{S,α}`. -/
def varietySA (S : Finset F) (E : Fin k ↪ (Fin r → S)) (x : Fin k → Fin m → F)
    (α : Fin m → F) : Variety F r m :=
  fun i => varietyZero S E x i + varietyOne S α i

/-- `𝒱_{S,α,x⃗}` is a variety of degree at most `r |S|`. -/
theorem varietySA_degreeLE (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) (α : Fin m → F) :
    (varietySA S E x α).DegreeLE (r * S.card) := by
  intro i
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  refine max_le ?_ (varietyOne_degreeLE S α i)
  exact (varietyZero_degreeLE S E x i).trans (Nat.mul_le_mul_left r (Nat.sub_le _ _))

@[simp]
theorem varietySA_evalAt (S : Finset F) (E : Fin k ↪ (Fin r → S)) (x : Fin k → Fin m → F)
    (α : Fin m → F) (z : Fin r → F) (i : Fin m) :
    (varietySA S E x α).evalAt z i =
      (varietyZero S E x).evalAt z i + α i * MvPolynomial.eval z (zS S) := by
  simp [varietySA, varietyOne, Variety.evalAt]

/-- `𝒱_{S,α,x⃗}(z_j) = x_j` for every `α`, because `Z_S` vanishes on `S^r`. -/
theorem varietySA_evalAt_node (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) (α : Fin m → F) (j : Fin k) (hr : 0 < r) :
    (varietySA S E x α).evalAt (node E j) = x j := by
  funext i
  rw [varietySA_evalAt, eval_zS_node _ _ hr, mul_zero, add_zero]
  exact congrFun (varietyZero_evalAt_node S E x j) i

/-! ## Anchoring the variety at an off-grid point -/

/-- The `α` for which `𝒱_{S,α,x⃗}(z) = a`, as computed in step 2 of the MIP verifier.
Well defined precisely when `Z_S(z) ≠ 0`, i.e. `z ∈ (𝔽 - S)^r`. -/
def alphaOf (S : Finset F) (E : Fin k ↪ (Fin r → S)) (x : Fin k → Fin m → F)
    (z : Fin r → F) (a : Fin m → F) : Fin m → F :=
  fun i => (a i - MvPolynomial.eval z (varietyZero S E x i)) / MvPolynomial.eval z (zS S)

/-- Anchoring works: with `α = alphaOf …`, the variety passes through `a` at `z`. -/
theorem varietySA_evalAt_alphaOf (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) {z : Fin r → F} (hz : ∀ i, z i ∉ S) (a : Fin m → F) :
    (varietySA S E x (alphaOf S E x z a)).evalAt z = a := by
  have hZ : MvPolynomial.eval z (zS (r := r) S) ≠ 0 := eval_zS_ne_zero hz
  funext i
  rw [varietySA_evalAt]
  simp only [alphaOf, Variety.evalAt_apply]
  field_simp
  ring

/-- Anchoring is injective in `α`: the `α` producing a given `𝒱(z)` is unique. -/
theorem alphaOf_varietySA_evalAt (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (x : Fin k → Fin m → F) {z : Fin r → F} (hz : ∀ i, z i ∉ S) (α : Fin m → F) :
    alphaOf S E x z ((varietySA S E x α).evalAt z) = α := by
  have hZ : MvPolynomial.eval z (zS (r := r) S) ≠ 0 := eval_zS_ne_zero hz
  funext i
  rw [alphaOf, varietySA_evalAt]
  simp only [Variety.evalAt_apply]
  field_simp
  ring

/-- **Proof of Claim 12: "reinterpreting the randomness".**  For `z ∈ (𝔽 - S)^r`, the map `a ↦ α` of
step 2 of the MIP verifier is a bijection of `𝔽^m`, with inverse `α ↦ 𝒱_{S,α,x⃗}(z)`.  Hence picking
`a ∈ 𝔽^m` uniformly and solving for `α` has the same distribution as picking `α ∈ 𝔽^m` uniformly and
setting `a = 𝒱(z)`.  Valid exactly because `Z_S(z) ≠ 0` off the grid. -/
def anchorAlphaEquiv (S : Finset F) (E : Fin k ↪ (Fin r → S)) (x : Fin k → Fin m → F)
    {z : Fin r → F} (hz : ∀ i, z i ∉ S) : (Fin m → F) ≃ (Fin m → F) where
  toFun a := alphaOf S E x z a
  invFun α := (varietySA S E x α).evalAt z
  left_inv a := varietySA_evalAt_alphaOf S E x hz a
  right_inv α := alphaOf_varietySA_evalAt S E x hz α

end

end
end PCP.HarshaSudan
