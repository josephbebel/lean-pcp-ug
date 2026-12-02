import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Data.ZMod.Basic

/-!
# Håstad–Wigderson Section 3.4: linearity testing over Z_p

This file formalizes Section 3.4 of Håstad–Wigderson, "Simple analysis of graph tests for
linearity and PCP", extending the Boolean linearity-testing analysis (Sections 3.2–3.3) to the
prime field `Z_p` for any prime `p`.

## Setup

In the paper, `Z_p` is written multiplicatively as the group of `p`-th
roots of unity `μ_p ⊆ ℂ`.  We model the additive `Z_p` structure via
`ZMod p` and the multiplicative embedding into `μ_p` via the primitive
additive character
`ψ p = AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)`.

Linear functions on `n` variables are characters `x^α = ∏ x_i^{α(i)}`
indexed by `α : Fin n → ZMod p`.  In our additive notation,
`α(x) := ∑ α(i) · x(i)` and `linChi α x := ψ(α(x))`.

A function `f : (Fin n → ZMod p) → ZMod p` (in additive notation) has
complex Fourier coefficients
```
linFhat f α := p^{-n} · ∑_x ψ(f(x) - α(x))
```
which agrees with the paper's `(1/p^n) ∑_x f(x) · x^{-α}` after the
`ψ` identification of `Z_p` with `μ_p`.

## Main statements

* **Lemma 3.10** (`zmod_geom_sum_eq`) — for any `z ∈ ZMod p`,
  `∑_{i : ZMod p} ψ p (i · z) = p` if `z = 0` and `0` otherwise.
* **Definition 3.12** (`RespectsExp`) — `f(x)^a = f(x^a)` for all
  `a ∈ {1, …, p−1}`, equivalently in additive notation
  `a · f(x) = f(a · x)`.
* **Lemma 3.13** (`linFhat_real_of_respectsExp`) — for `f` respecting
  exponentiation, every Fourier coefficient `linFhat f α` is real.
* **Lemma 3.14** (`zpBLRBasicAcceptance_le`) — BLR basic test
  acceptance over `Z_p` is at most
  `(1/p) (1 + (p−1) · d(f))` where `d(f) = max_α |linFhat f α|`.
* `zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp` — the `Z_p` analogue of the
  multi-variable Lemma 3.1.
* `zpGraphTestAcceptance_le` — the `Z_p` analogue of Theorem 3.2: for `f` respecting
  exponentiation, the graph test on an antisymmetric, self-loop-free edge set accepts with
  probability at most `(1/p)^|E| + d(f)`.
* `zpGraphTestAcceptance_le_completeBipartite` — despite its name, the same basic bound
  `(1/p)^|E| + d` for any antisymmetric, self-loop-free edge set.  Neither the complete-graph
  specialization with its edge count nor the improved term of Theorem 3.15 is stated here;
  the induced-matching bounds are in `PCP.HastadWigderson.ZpImprovedAnalysis`.
-/

namespace PCP.HastadWigderson
section
namespace ZpGraphTest

open scoped BigOperators

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-! ### Type-level setup -/

/-- The `n`-dimensional `Z_p`-cube: `Fin n → ZMod p`. -/
abbrev ZpCube (n : ℕ) := Fin n → ZMod p

/-- The primitive additive character `ψ : ZMod p → ℂ`. -/
def psi : AddChar (ZMod p) ℂ :=
  AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)

variable {p}

/-- Linear function on `ZpCube p n` indexed by `α : Fin n → ZMod p`:
`α(x) = ∑ α(i) · x(i)`. -/
def linearOf {n : ℕ} (α : Fin n → ZMod p) (x : ZpCube p n) : ZMod p :=
  ∑ i : Fin n, α i * x i

/-- Complex linear character on `ZpCube p n` at exponent `α`:
`linChi α x := ψ(α(x))`. -/
def linChi {n : ℕ} (α : Fin n → ZMod p) (x : ZpCube p n) : ℂ :=
  psi p (linearOf α x)

/-- Complex Fourier coefficient of `f : ZpCube p n → ZMod p` at
exponent `α`.  We work in additive notation:
`linFhat f α := (1/p^n) · ∑_x ψ(f(x) − α(x))`. -/
def linFhat {n : ℕ} (f : ZpCube p n → ZMod p) (α : Fin n → ZMod p) : ℂ :=
  (1 / (Fintype.card (ZpCube p n) : ℂ)) *
    ∑ x : ZpCube p n, psi p (f x - linearOf α x)

/-! ### Lemma 3.10: orthogonality of `p`-th roots of unity. -/

variable (p) in
/-- **Lemma 3.10, nonzero case.**  For any nonzero `z ∈ ZMod p`,
`∑_{i : ZMod p} ψ(i·z) = 0`.

This is the orthogonality of nontrivial additive characters
(`AddChar.sum_eq_zero_of_ne_one`) applied to the shifted character
`mulShift (psi p) z`, which is nontrivial when `z ≠ 0` (by primitivity
of `psi p`). -/
theorem zmod_geom_sum_eq_zero_of_ne_zero {z : ZMod p} (hz : z ≠ 0) :
    (∑ i : ZMod p, psi p (i * z)) = 0 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h_prim : (psi p).IsPrimitive := by
    unfold psi
    exact AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _
  -- `i ↦ ψ(i · z)` is the shifted character `mulShift (psi p) z`.
  rw [show (fun i : ZMod p => psi p (i * z)) =
        fun i => (psi p).mulShift z i from funext fun i => by
    show psi p (i * z) = (psi p).mulShift z i
    rw [AddChar.mulShift_apply, mul_comm]]
  exact AddChar.sum_eq_zero_of_ne_one (h_prim hz)

variable (p) in
/-- **Lemma 3.10, zero case.**  For `z = 0`, the sum is just
`∑_i ψ(0) = ∑_i 1 = p`. -/
theorem zmod_geom_sum_eq_card_of_eq_zero :
    (∑ i : ZMod p, psi p (i * (0 : ZMod p))) =
      (Fintype.card (ZMod p) : ℂ) := by
  simp [Finset.sum_const, Finset.card_univ]

/-! ### Lemma 3.11: agreement-fraction formula via Fourier twists. -/

/-- The `a`-twisted Fourier coefficient of `f` at `α`:
`(1/p^n) · Σ_x ψ(a · (f(x) − α(x)))`.  For `a = 1` this is `linFhat f α`.

This corresponds to the Galois twist `σ_a(linFhat f α)` from the paper,
where `σ_a` is the field automorphism `ζ ↦ ζ^a` on the cyclotomic field
`ℚ(ζ_p)`. In our additive presentation, since `ψ` is a character with
`ψ(z)^a = ψ(a·z)`, the twist `σ_a(linFhat f α)` is obtained by
replacing the character `ψ(·)` with `ψ(a·)`. -/
noncomputable def linFhatTwisted {n : ℕ} (a : ZMod p) (f : ZpCube p n → ZMod p)
    (α : Fin n → ZMod p) : ℂ :=
  (1 / (Fintype.card (ZpCube p n) : ℂ)) *
    ∑ x : ZpCube p n, psi p (a * (f x - linearOf α x))

/-- `linFhatTwisted 1 f α = linFhat f α`: the `a = 1` twist is the
ordinary Fourier coefficient. -/
lemma linFhatTwisted_one {n : ℕ} (f : ZpCube p n → ZMod p)
    (α : Fin n → ZMod p) :
    linFhatTwisted 1 f α = linFhat f α := by
  unfold linFhatTwisted linFhat
  simp

/-- **Lemma 3.11** (HW): Let `f : ZpCube p n → ZMod p` and
`α : Fin n → ZMod p`.  The fraction of inputs `x` on which `f` agrees
with the linear function `linearOf α` (i.e., `f x = linearOf α x`) is
```
(1 / p) · (1 + Σ_{a ≠ 0} σ_a(f̂_α))
```
where `σ_a(f̂_α) = linFhatTwisted a f α` corresponds to the Galois
twist `ζ ↦ ζ^a` on the cyclotomic field `ℚ(ζ_p)`.

*Proof:* Expand the indicator `𝟙[f(x) = α(x)] = 𝟙[f(x) − α(x) = 0]`
using the orthogonality formula (Lemma 3.10):
`𝟙[z = 0] = (1/p) · Σ_a ψ(a · z)`.
Sum over `x`, swap the order of summation, and split off the `a = 0`
contribution (which gives `1` after normalization).  The remaining
`a ≠ 0` terms are exactly the twisted Fourier coefficients. -/
theorem zpAgreementRate {n : ℕ} (f : ZpCube p n → ZMod p) (α : Fin n → ZMod p) :
    ((Finset.univ.filter (fun x : ZpCube p n => f x = linearOf α x)).card : ℂ) /
        (Fintype.card (ZpCube p n) : ℂ) =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        ((1 : ℂ) +
          ∑ a ∈ (Finset.univ.erase (0 : ZMod p)), linFhatTwisted a f α) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  classical
  have hp_ne : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hcube_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (ZpCube p n) := Fintype.card_pos
    exact_mod_cast this.ne'
  -- Step 1: rewrite the count as a sum of complex indicators.
  rw [show ((Finset.univ.filter
              (fun x : ZpCube p n => f x = linearOf α x)).card : ℂ) =
        ∑ x : ZpCube p n,
          (if f x = linearOf α x then (1 : ℂ) else 0) from by
    rw [← Finset.sum_boole]]
  -- Step 2: orthogonality identity for the indicator.
  have h_ind : ∀ x : ZpCube p n,
      (if f x = linearOf α x then (1 : ℂ) else 0) =
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p, psi p (a * (f x - linearOf α x)) := by
    intro x
    by_cases hx : f x = linearOf α x
    · have hz : f x - linearOf α x = 0 := sub_eq_zero.mpr hx
      rw [ite_eq_left hx, hz]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
    · have hz : f x - linearOf α x ≠ 0 := sub_ne_zero.mpr hx
      rw [ite_eq_right hx, zmod_geom_sum_eq_zero_of_ne_zero (p := p) hz]
      simp
  rw [Finset.sum_congr rfl (fun x _ => h_ind x)]
  -- Step 3: pull `(1 / p)` out and swap the two summations.
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [Finset.sum_comm]
  rw [← Finset.insert_erase (Finset.mem_univ (0 : ZMod p)),
      Finset.sum_insert (Finset.notMem_erase _ _)]
  -- The a = 0 inner sum is Σ_x ψ(0) = p^n; dividing by p^n gives 1.
  have h_zero_inner :
      (∑ x : ZpCube p n,
          psi p ((0 : ZMod p) * (f x - linearOf α x))) =
        (Fintype.card (ZpCube p n) : ℂ) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [add_div]
  rw [h_zero_inner, div_self hcube_ne]
  congr 1
  rw [Finset.erase_insert (Finset.notMem_erase _ _)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold linFhatTwisted
  rw [one_div, ← div_eq_inv_mul]

/-- **Definition 3.12.**  A function `f : ZpCube p n → ZMod p` *respects
exponentiation* if, in multiplicative notation,
`f(x)^a = f(x^a)` for every nonzero `a ∈ Z_p` and every `x`.

In additive notation: `a · f(x) = f(a · x)`. -/
def RespectsExp {n : ℕ} (f : ZpCube p n → ZMod p) : Prop :=
  ∀ (a : ZMod p), a ≠ 0 → ∀ (x : ZpCube p n), a * f x = f (fun i => a * x i)

/-! ### Lemma 3.13: respects-exponentiation tables have real Fourier
coefficients. -/

/-- Auxiliary: the primitive character `psi p` has unit modulus,
hence `psi p (-z) = conj (psi p z)` for every `z ∈ ZMod p`. -/
theorem psi_neg_eq_conj (z : ZMod p) :
    psi p (-z) = starRingEnd ℂ (psi p z) := by
  rw [AddChar.map_neg_eq_inv]
  have h_norm : ‖psi p z‖ = 1 := AddChar.norm_apply (psi p) z
  exact Complex.inv_eq_conj h_norm

/-- Auxiliary: negation `x ↦ −x` is a bijection on the `Z_p`-cube. -/
def negEquiv (n : ℕ) : ZpCube p n ≃ ZpCube p n where
  toFun x := fun i => -(x i)
  invFun x := fun i => -(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp]
theorem negEquiv_apply {n : ℕ} (x : ZpCube p n) (i : Fin n) :
    negEquiv n x i = -(x i) := rfl

/-- **Lemma 3.13.**  If `f : ZpCube p n → ZMod p` respects exponentiation,
then every Fourier coefficient `linFhat f α` is real (`(·).im = 0`).

*Proof:*  The cleanest argument uses only `a = −1`, which is nonzero
in `ZMod p` for every prime `p ≥ 2`.  Reindex the Fourier sum by the
involution `x ↦ −x`.  Then
* `f(−x) = (−1) · f(x) = −f(x)` by `RespectsExp` with `a = −1`,
* `linearOf α (−x) = −linearOf α x` by linearity of `α`,
* hence `(f(−x) − α(−x)) = −(f(x) − α(x))`, so
  `ψ(f(−x) − α(−x)) = ψ(−(f(x) − α(x))) = conj(ψ(f(x) − α(x)))`
  by `psi_neg_eq_conj`.

Reindexing gives `linFhat f α = conj(linFhat f α)`, hence the imaginary
part vanishes by `Complex.conj_eq_iff_im`. -/
theorem linFhat_real_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) (α : Fin n → ZMod p) :
    (linFhat f α).im = 0 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h_neg_one_ne_zero : (-1 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]
    exact one_ne_zero
  -- The substitution `x ↦ -x` on the cube; using `negEquiv`.
  have h_f_neg : ∀ y : ZpCube p n, f ((negEquiv n) y) = -(f y) := by
    intro y
    have h := hf (-1) h_neg_one_ne_zero y
    have h_arg_eq : (fun i => (-1 : ZMod p) * y i) = (negEquiv n) y := by
      funext i
      show (-1 : ZMod p) * y i = -(y i)
      ring
    rw [h_arg_eq] at h
    rw [← h]
    ring
  have h_α_neg : ∀ y : ZpCube p n,
      linearOf α ((negEquiv n) y) = -(linearOf α y) := by
    intro y
    show (∑ i, α i * -(y i)) = -(∑ i, α i * y i)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  -- Key transform: ψ(f(-y) - α(-y)) = conj(ψ(f(y) - α(y))).
  have h_psi_neg : ∀ y : ZpCube p n,
      psi p (f ((negEquiv n) y) - linearOf α ((negEquiv n) y)) =
        starRingEnd ℂ (psi p (f y - linearOf α y)) := by
    intro y
    rw [h_f_neg, h_α_neg]
    rw [show -(f y) - -(linearOf α y) = -(f y - linearOf α y) by ring]
    exact psi_neg_eq_conj _
  have h_conj_linFhat : starRingEnd ℂ (linFhat f α) = linFhat f α := by
    unfold linFhat
    rw [map_mul]
    rw [show starRingEnd ℂ
              (∑ x : ZpCube p n, psi p (f x - linearOf α x)) =
            ∑ x : ZpCube p n, starRingEnd ℂ (psi p (f x - linearOf α x)) from
      map_sum (starRingEnd ℂ) _ _]
    -- conj(1/N) = 1/N (since N is real).
    have h_conj_one_div :
        starRingEnd ℂ (1 / (Fintype.card (ZpCube p n) : ℂ)) =
          1 / (Fintype.card (ZpCube p n) : ℂ) := by
      simp only [map_div₀, map_one, Complex.conj_natCast]
    rw [h_conj_one_div]
    congr 1
    -- conj of each summand: conj(ψ(f x - α(x))) = ψ(-(f x - α(x))).
    -- Then reindex x ↦ -x to get back the original sum.
    calc (∑ x : ZpCube p n, starRingEnd ℂ (psi p (f x - linearOf α x)))
        = ∑ x : ZpCube p n,
            psi p (f ((negEquiv n) x) - linearOf α ((negEquiv n) x)) := by
          refine Finset.sum_congr rfl ?_
          intro x _; exact (h_psi_neg x).symm
      _ = ∑ y : ZpCube p n, psi p (f y - linearOf α y) := by
          exact Equiv.sum_comp (negEquiv n)
            (fun y => psi p (f y - linearOf α y))
  exact Complex.conj_eq_iff_im.mp h_conj_linFhat

/-! ### Lemma 3.14: BLR basic test over Z_p. -/

/-- The Z_p basic linearity test acceptance: `f(x) · f(y) = f(x+y)`,
expressed as the expected indicator
`(1/p) · ∑_{a : ZMod p} ψ(a · (f(x) + f(y) − f(x+y)))`. -/
def zpBLRAcceptance {n : ℕ} (f : ZpCube p n → ZMod p) : ℂ :=
  (1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ)) *
    ∑ xy : ZpCube p n × ZpCube p n,
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        ∑ a : ZMod p,
          psi p (a * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i)))

/-! ### Helper: Z_p scaling and the `T_a = T_1` reduction -/

/-- Scaling each coordinate by a nonzero `a ∈ ZMod p` is a bijection
of the `Z_p`-cube. -/
def mulEquiv {n : ℕ} (a : ZMod p) (ha : a ≠ 0) : ZpCube p n ≃ ZpCube p n where
  toFun x i := a * x i
  invFun x i := a⁻¹ * x i
  left_inv x := by
    funext i
    show a⁻¹ * (a * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv x := by
    funext i
    show a * (a⁻¹ * x i) = x i
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

@[simp]
theorem mulEquiv_apply {n : ℕ} (a : ZMod p) (ha : a ≠ 0)
    (x : ZpCube p n) (i : Fin n) :
    mulEquiv a ha x i = a * x i := rfl

/-- The "BLR character term" at exponent `a ∈ ZMod p`:
`T_a(f) := 𝔼_{x,y} ψ(a · (f(x) + f(y) − f(x+y)))`. -/
def zpBLRTerm {n : ℕ} (f : ZpCube p n → ZMod p) (a : ZMod p) : ℂ :=
  (1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ)) *
    ∑ xy : ZpCube p n × ZpCube p n,
      psi p (a * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i)))

/-- **`T_a = T_1` reduction.**  For a function respecting exponentiation
and any nonzero `a ∈ ZMod p`, the `a`-exponent BLR character term
equals the `a = 1` term.

*Proof:*  Substitute `(u, v) = (a · x, a · y)` (a bijection by
`mulEquiv a ha`).  Using `RespectsExp`, `a · f(x) = f(a · x) = f(u)`,
and similarly for `y`; for the third factor,
`a · f(x + y) = f(a · (x + y)) = f(u + v)` (since multiplication by `a`
distributes over addition coordinatewise).  Hence the integrand at
`(x, y)` equals the `a = 1` integrand at `(u, v) = (a·x, a·y)`. -/
theorem zpBLRTerm_eq_one_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {a : ZMod p} (ha : a ≠ 0) :
    zpBLRTerm f a = zpBLRTerm f 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold zpBLRTerm
  congr 1
  -- `f (a · y) = a · f y`, by `RespectsExp`.
  have h_f_scale : ∀ y : ZpCube p n, f (mulEquiv a ha y) = a * f y := by
    intro y
    have h := hf a ha y
    exact h.symm
  -- The product reindex (x, y) ↦ (a·x, a·y).
  set e : ZpCube p n × ZpCube p n ≃ ZpCube p n × ZpCube p n :=
    (mulEquiv a ha).prodCongr (mulEquiv a ha)
  -- Integrand identity: at each xy, the a-integrand equals the 1-integrand at e xy.
  have h_integrand : ∀ xy : ZpCube p n × ZpCube p n,
      psi p (a * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i))) =
        psi p (1 * (f (e xy).1 + f (e xy).2 -
          f (fun i => (e xy).1 i + (e xy).2 i))) := by
    intro xy
    have h_e1 : (e xy).1 = mulEquiv a ha xy.1 := rfl
    have h_e2 : (e xy).2 = mulEquiv a ha xy.2 := rfl
    rw [h_e1, h_e2]
    have h_sum_inside :
        (fun i => mulEquiv a ha xy.1 i + mulEquiv a ha xy.2 i) =
          mulEquiv a ha (fun i => xy.1 i + xy.2 i) := by
      funext i
      show a * xy.1 i + a * xy.2 i = a * (xy.1 i + xy.2 i)
      ring
    rw [h_sum_inside, h_f_scale xy.1, h_f_scale xy.2, h_f_scale]
    congr 1
    ring
  -- Combine: ∑ xy a-integrand = ∑ xy (1-integrand at e xy) = ∑ uv 1-integrand.
  calc (∑ xy : ZpCube p n × ZpCube p n,
          psi p (a * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i))))
      = ∑ xy : ZpCube p n × ZpCube p n,
          psi p (1 * (f (e xy).1 + f (e xy).2 -
            f (fun i => (e xy).1 i + (e xy).2 i))) := by
        refine Finset.sum_congr rfl ?_
        intro xy _; exact h_integrand xy
    _ = ∑ uv : ZpCube p n × ZpCube p n,
          psi p (1 * (f uv.1 + f uv.2 - f (fun i => uv.1 i + uv.2 i))) := by
          exact Equiv.sum_comp e
            (fun uv : ZpCube p n × ZpCube p n =>
              psi p (1 * (f uv.1 + f uv.2 - f (fun i => uv.1 i + uv.2 i))))

/-- `zpBLRAcceptance f` reformulated as a sum-over-`a` of BLR character
terms, with the `a = 0` term contributing exactly `1/p`. -/
theorem zpBLRAcceptance_eq_sum {n : ℕ} (f : ZpCube p n → ZMod p) :
    zpBLRAcceptance f =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        ∑ a : ZMod p, zpBLRTerm f a := by
  classical
  unfold zpBLRAcceptance zpBLRTerm
  -- Swap the `a`- and `xy`-sums.
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro xy _
  ring

/-- The `a = 0` BLR character term is exactly `1`:
`T_0(f) = 𝔼_{x,y} ψ(0) = 𝔼[1] = 1`. -/
theorem zpBLRTerm_zero {n : ℕ} (f : ZpCube p n → ZMod p) :
    zpBLRTerm f 0 = 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold zpBLRTerm
  have h_eq :
      (fun xy : ZpCube p n × ZpCube p n =>
        psi p (0 * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i)))) =
        fun _ : ZpCube p n × ZpCube p n => (1 : ℂ) := by
    funext xy
    rw [zero_mul]
    simp [AddChar.map_zero_eq_one]
  rw [h_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h_card_ne : (Fintype.card (ZpCube p n × ZpCube p n) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p n × ZpCube p n) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

/-- **Closed-form for `zpBLRAcceptance` under respects-exp.**
Combining `zpBLRAcceptance_eq_sum`, `zpBLRTerm_zero`, and
`zpBLRTerm_eq_one_of_respectsExp`, we get
```
zpBLRAcceptance f = (1/p) · (1 + (p − 1) · T_1(f))
```
for `f` respecting exponentiation. -/
theorem zpBLRAcceptance_eq_one_plus_term {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) :
    zpBLRAcceptance f =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        (1 + ((Fintype.card (ZMod p) : ℂ) - 1) * zpBLRTerm f 1) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  rw [zpBLRAcceptance_eq_sum]
  congr 1
  -- ∑_a T_a = T_0 + ∑_{a ≠ 0} T_a = 1 + (p-1) · T_1.
  have h_zero_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun a => zpBLRTerm f a)
    h_zero_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [zpBLRTerm_zero]
  -- Each `T_a` with `a ≠ 0` equals `T_1`.
  have h_nonzero_sum :
      (∑ a ∈ (Finset.univ : Finset (ZMod p)) \ {0}, zpBLRTerm f a) =
        ((((Finset.univ : Finset (ZMod p)) \ {0}).card : ℂ)) * zpBLRTerm f 1 := by
    rw [show (∑ a ∈ (Finset.univ : Finset (ZMod p)) \ {0}, zpBLRTerm f a) =
            ∑ a ∈ (Finset.univ : Finset (ZMod p)) \ {0}, zpBLRTerm f 1 from
      Finset.sum_congr rfl (fun a ha => by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at ha
        exact zpBLRTerm_eq_one_of_respectsExp hf ha.2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_nonzero_sum]
  -- Card of (univ \ {0}) in ZMod p is p - 1.
  have h_card_diff :
      (((Finset.univ : Finset (ZMod p)) \ {0}).card : ℂ) =
        (Fintype.card (ZMod p) : ℂ) - 1 := by
    have h_subset : ({0} : Finset (ZMod p)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have h_card_diff_nat :
        ((Finset.univ : Finset (ZMod p)) \ {0}).card =
          Fintype.card (ZMod p) - 1 := by
      rw [Finset.card_sdiff_of_subset h_subset, Finset.card_singleton]
      rfl
    have h_card_ge_one : 1 ≤ Fintype.card (ZMod p) := Fintype.card_pos
    rw [h_card_diff_nat, Nat.cast_sub h_card_ge_one]
    push_cast; ring
  rw [h_card_diff]

/-- **`T_1` is real under respects-exp.**

The substitution `(x, y) ↦ (−x, −y)` on the cube (using
`negEquiv` componentwise) sends the integrand at `(x, y)` to its
complex conjugate (via `RespectsExp` at `a = −1`).  Hence the BLR
character term `T_1(f)` equals its own complex conjugate, i.e., it is
real.  This is the `T_1` analog of Lemma 3.13. -/
theorem zpBLRTerm_one_real_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) :
    (zpBLRTerm f 1).im = 0 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  -- The product of negations on the cube.
  set e : ZpCube p n × ZpCube p n ≃ ZpCube p n × ZpCube p n :=
    (negEquiv n).prodCongr (negEquiv n)
  -- f respects -1: f(-x) = -(f x).
  have h_neg_one_ne_zero : (-1 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]; exact one_ne_zero
  have h_f_neg : ∀ y : ZpCube p n, f (negEquiv n y) = -(f y) := by
    intro y
    have h := hf (-1) h_neg_one_ne_zero y
    -- negEquiv n y = fun i => -(y i) = fun i => -1 * y i
    have h_arg_eq :
        (fun i => -(y i)) = (fun i => (-1 : ZMod p) * y i) := by
      funext i; ring
    show f (fun i => -(y i)) = -(f y)
    rw [h_arg_eq, ← h]
    ring
  -- The integrand at e(xy) is the conjugate of the integrand at xy.
  have h_integrand_conj : ∀ xy : ZpCube p n × ZpCube p n,
      psi p (1 * (f (e xy).1 + f (e xy).2 -
        f (fun i => (e xy).1 i + (e xy).2 i))) =
      starRingEnd ℂ
        (psi p (1 * (f xy.1 + f xy.2 -
          f (fun i => xy.1 i + xy.2 i)))) := by
    intro xy
    have h_e1 : (e xy).1 = negEquiv n xy.1 := rfl
    have h_e2 : (e xy).2 = negEquiv n xy.2 := rfl
    rw [h_e1, h_e2]
    have h_sum_inside :
        (fun i => negEquiv n xy.1 i + negEquiv n xy.2 i) =
          negEquiv n (fun i => xy.1 i + xy.2 i) := by
      funext i
      show -(xy.1 i) + -(xy.2 i) = -(xy.1 i + xy.2 i)
      ring
    rw [h_sum_inside, h_f_neg, h_f_neg, h_f_neg]
    rw [show 1 * (-(f xy.1) + -(f xy.2) -
          -(f (fun i => xy.1 i + xy.2 i))) =
          -(1 * (f xy.1 + f xy.2 -
            f (fun i => xy.1 i + xy.2 i))) by ring]
    exact (psi_neg_eq_conj _)
  -- conj(T_1) = T_1 by reindexing.
  have h_conj_T1 :
      starRingEnd ℂ (zpBLRTerm f 1) = zpBLRTerm f 1 := by
    unfold zpBLRTerm
    rw [map_mul]
    rw [map_sum]
    have h_conj_card :
        starRingEnd ℂ (1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ)) =
          1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ) := by
      simp only [map_div₀, map_one, Complex.conj_natCast]
    rw [h_conj_card]
    congr 1
    calc (∑ xy : ZpCube p n × ZpCube p n,
            starRingEnd ℂ (psi p (1 * (f xy.1 + f xy.2 -
              f (fun i => xy.1 i + xy.2 i)))))
        = ∑ xy : ZpCube p n × ZpCube p n,
            psi p (1 * (f (e xy).1 + f (e xy).2 -
              f (fun i => (e xy).1 i + (e xy).2 i))) := by
          refine Finset.sum_congr rfl ?_
          intro xy _; exact (h_integrand_conj xy).symm
      _ = ∑ uv : ZpCube p n × ZpCube p n,
            psi p (1 * (f uv.1 + f uv.2 -
              f (fun i => uv.1 i + uv.2 i))) := by
          exact Equiv.sum_comp e
            (fun uv : ZpCube p n × ZpCube p n =>
              psi p (1 * (f uv.1 + f uv.2 -
                f (fun i => uv.1 i + uv.2 i))))
  exact Complex.conj_eq_iff_im.mp h_conj_T1

/-- **`zpBLRAcceptance` is a real number under respects-exp.** -/
theorem zpBLRAcceptance_real_of_respectsExp
    {n : ℕ} {f : ZpCube p n → ZMod p} (hf : RespectsExp f) :
    (zpBLRAcceptance f).im = 0 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  rw [zpBLRAcceptance_eq_one_plus_term hf]
  -- T_1 is real (by zpBLRTerm_one_real_of_respectsExp); (1/p) and (p-1) are real;
  -- the whole expression has zero imaginary part.
  have h_T1_real := zpBLRTerm_one_real_of_respectsExp hf
  simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.div_im,
    Complex.one_im, Complex.natCast_im, Complex.one_re,
    Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.div_re,
    Complex.natCast_re]
  rw [h_T1_real]
  ring

/-! ### Fourier inversion and Parseval on `ZpCube p n` -/

/-- The `ZMod p`-additive character `psi p` distributes over finite sums:
`ψ(∑ x_i) = ∏ ψ(x_i)`. -/
theorem psi_sum_eq_prod {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    psi p (∑ i ∈ s, g i) = ∏ i ∈ s, psi p (g i) := by
  classical
  refine s.induction_on ?_ ?_
  · simp [AddChar.map_zero_eq_one]
  · intros a s' hns ih
    rw [Finset.sum_insert hns, Finset.prod_insert hns,
        AddChar.map_add_eq_mul, ih]

/-- **Character orthogonality on `ZpCube p n`.**
`∑_{α : Fin n → ZMod p} ψ(α(z)) = p^n · [z = 0]`.

Proof:  `ψ(α(z)) = ∏_i ψ(α(i) · z(i))` via `psi_sum_eq_prod`; the sum
over `α : Fin n → ZMod p` is a sum over function space, which by
`Finset.prod_univ_sum` equals `∏_i ∑_{a : ZMod p} ψ(a · z(i))`.
By `zmod_geom_sum_eq_zero_of_ne_zero` / `_card_of_eq_zero`, the inner
sum is `p` if `z(i) = 0` and `0` otherwise, giving the result. -/
theorem sum_psi_orth {n : ℕ} (z : ZpCube p n) :
    (∑ α : Fin n → ZMod p, psi p (linearOf α z)) =
      if z = 0 then ((p : ℂ) ^ n) else 0 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  -- Step 1: ψ(linearOf α z) = ∏_i ψ(α(i) · z(i)).
  have h_factor : ∀ α : Fin n → ZMod p,
      psi p (linearOf α z) = ∏ i : Fin n, psi p (α i * z i) := by
    intro α
    exact psi_sum_eq_prod _ _
  rw [show (∑ α : Fin n → ZMod p, psi p (linearOf α z)) =
        ∑ α : Fin n → ZMod p, ∏ i : Fin n, psi p (α i * z i) from
    Finset.sum_congr rfl (fun α _ => h_factor α)]
  -- Step 2: swap sum/product.
  rw [show (∑ α : Fin n → ZMod p, ∏ i : Fin n, psi p (α i * z i)) =
        ∏ i : Fin n, ∑ a : ZMod p, psi p (a * z i) from by
      rw [show (∑ α : Fin n → ZMod p, ∏ i : Fin n, psi p (α i * z i)) =
              ∑ α ∈ Fintype.piFinset
                (fun (_ : Fin n) => (Finset.univ : Finset (ZMod p))),
                ∏ i : Fin n, psi p (α i * z i) from by
          rw [Fintype.piFinset_univ]]
      exact (Finset.prod_univ_sum
        (fun (_ : Fin n) => (Finset.univ : Finset (ZMod p)))
        (fun (i : Fin n) (a : ZMod p) => psi p (a * z i))).symm]
  -- Step 3: compute the inner sum.
  have h_inner : ∀ i : Fin n,
      (∑ a : ZMod p, psi p (a * z i)) = if z i = 0 then (p : ℂ) else 0 := by
    intro i
    by_cases hzi : z i = 0
    · rw [hzi, ite_eq_left rfl]
      have : ∀ a : ZMod p, psi p (a * 0) = 1 := by
        intro a; rw [mul_zero]; exact AddChar.map_zero_eq_one (psi p)
      rw [show (∑ a : ZMod p, psi p (a * 0)) = ∑ _a : ZMod p, (1 : ℂ) from
        Finset.sum_congr rfl (fun a _ => this a)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card]
    · rw [ite_eq_right hzi]
      exact zmod_geom_sum_eq_zero_of_ne_zero p hzi
  rw [show (∏ i : Fin n, ∑ a : ZMod p, psi p (a * z i)) =
        ∏ i : Fin n, if z i = 0 then (p : ℂ) else 0 from
    Finset.prod_congr rfl (fun i _ => h_inner i)]
  -- Step 4: ∏ i (if z(i) = 0 then p else 0) = p^n · [z = 0].
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl]
    rw [show (∏ i : Fin n, if (0 : ZpCube p n) i = 0 then (p : ℂ) else 0) =
              ∏ _i : Fin n, (p : ℂ) from
      Finset.prod_congr rfl (fun i _ => by
        have h0i : (0 : ZpCube p n) i = 0 := Pi.zero_apply i
        rw [h0i, ite_eq_left rfl])]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hz]
    rcases Function.ne_iff.mp hz with ⟨i, hi⟩
    have hi' : z i ≠ 0 := by
      intro h
      apply hi
      show z i = (0 : ZpCube p n) i
      rw [h, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi')

/-- **Fourier inversion on `ZpCube p n`** for `g : ZpCube p n → ℂ`:
```
g(x) = ∑_α  ĝ(α) · χ_α(x)
```
where `ĝ(α) := (1/N) · ∑_y g(y) · ψ(−α(y))` and `χ_α(x) := ψ(α(x))`.

Proof: substitute `ĝ`, combine `ψ` factors via `AddChar.map_add_eq_mul`,
swap inner sums, and use character orthogonality `sum_psi_orth` to
collapse `∑_α ψ(α(x − y))` to `p^n · [x = y]`. -/
theorem fourier_inversion {n : ℕ} (g : ZpCube p n → ℂ) (x : ZpCube p n) :
    (∑ α : Fin n → ZMod p,
        ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ y : ZpCube p n, g y * psi p (-linearOf α y)) *
        psi p (linearOf α x)) = g x := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h_card_nat : Fintype.card (ZpCube p n) = p ^ n := by
    simp [ZpCube, ZMod.card]
  have h_card_eq : (Fintype.card (ZpCube p n) : ℂ) = (p : ℂ) ^ n := by
    rw [h_card_nat]
    push_cast
    rfl
  have hp_pow_ne : ((p : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
  -- Helper: α(x) - α(y) = α(x - y) by linearity of α.
  have h_lin_sub : ∀ (α : Fin n → ZMod p) (y : ZpCube p n),
      linearOf α x - linearOf α y = linearOf α (x - y) := by
    intro α y
    show (∑ i, α i * x i) - (∑ i, α i * y i) = ∑ i, α i * (x - y) i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    show α i * x i - α i * y i = α i * (x i - y i)
    ring
  -- Step 1: pull (1/N) out and combine ψ factors.
  rw [show
    (∑ α : Fin n → ZMod p,
        ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ y : ZpCube p n, g y * psi p (-linearOf α y)) *
        psi p (linearOf α x)) =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ α : Fin n → ZMod p,
          ∑ y : ZpCube p n, g y * psi p (linearOf α (x - y)) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [mul_assoc]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [show -linearOf α y + linearOf α x =
            linearOf α x - linearOf α y from by ring]
    exact h_lin_sub α y]
  -- Step 2: swap inner sums.
  rw [show (∑ α : Fin n → ZMod p,
              ∑ y : ZpCube p n, g y * psi p (linearOf α (x - y))) =
            ∑ y : ZpCube p n,
              g y * ∑ α : Fin n → ZMod p, psi p (linearOf α (x - y)) from by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.mul_sum]]
  -- Step 3: apply orthogonality.
  rw [show (∑ y : ZpCube p n,
              g y * ∑ α : Fin n → ZMod p, psi p (linearOf α (x - y))) =
            ∑ y : ZpCube p n,
              g y * (if x - y = 0 then ((p : ℂ) ^ n) else 0) from
    Finset.sum_congr rfl (fun y _ => by rw [sum_psi_orth])]
  -- Step 4: only y = x contributes.
  rw [show (∑ y : ZpCube p n,
              g y * (if x - y = 0 then ((p : ℂ) ^ n) else 0)) =
            (p : ℂ) ^ n * g x from by
    rw [Finset.sum_eq_single x]
    · have : x - x = (0 : ZpCube p n) := sub_self x
      rw [this, ite_eq_left rfl]
      ring
    · intros y _ hyx
      have h_sub : x - y ≠ 0 := by
        intro h
        apply hyx
        have : y = x := by linear_combination -h
        exact this
      rw [ite_eq_right h_sub, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h]
  -- Step 5: combine to get g(x).
  rw [h_card_eq]
  field_simp

/-- **Parseval identity on `ZpCube p n`** for `f : ZpCube p n → ZMod p`:
the sum of squared Fourier-coefficient moduli equals `1`.

Proof: same character-orthogonality argument as `fourier_inversion`,
this time applied to `∑_α |A_α|² = ∑_α A_α · conj(A_α)`.  Using
`psi_neg_eq_conj`, expanding and swapping sums, the inner
`∑_α ψ(α(x − y))` collapses to `N · [x = y]` by `sum_psi_orth`, and
the `|ψ(f x − f x)|² = ψ(0) = 1` step closes the calculation. -/
theorem sum_normSq_linFhat_eq_one {n : ℕ} (f : ZpCube p n → ZMod p) :
    (∑ α : Fin n → ZMod p,
        linFhat f α * starRingEnd ℂ (linFhat f α)) = 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h_card_nat : Fintype.card (ZpCube p n) = p ^ n := by
    simp [ZpCube, ZMod.card]
  have h_card_eq : (Fintype.card (ZpCube p n) : ℂ) = (p : ℂ) ^ n := by
    rw [h_card_nat]; push_cast; rfl
  have hp_pow_ne : ((p : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
  have h_lin_sub : ∀ (α : Fin n → ZMod p) (x y : ZpCube p n),
      linearOf α x - linearOf α y = linearOf α (x - y) := by
    intro α x y
    show (∑ i, α i * x i) - (∑ i, α i * y i) = ∑ i, α i * (x - y) i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    show α i * x i - α i * y i = α i * (x i - y i)
    ring
  -- Step 1: unfold linFhat and combine conj.
  unfold linFhat
  rw [show (∑ α : Fin n → ZMod p,
            (1 / (Fintype.card (ZpCube p n) : ℂ) *
              ∑ x : ZpCube p n, psi p (f x - linearOf α x)) *
            starRingEnd ℂ
              (1 / (Fintype.card (ZpCube p n) : ℂ) *
                ∑ x : ZpCube p n, psi p (f x - linearOf α x))) =
          (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ α : Fin n → ZMod p,
              ∑ x : ZpCube p n, ∑ y : ZpCube p n,
                psi p ((f x - f y) - linearOf α (x - y)) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [map_mul, map_div₀, map_one]
    -- conj(card) = card (real).
    rw [show starRingEnd ℂ ((Fintype.card (ZpCube p n) : ℂ)) =
              (Fintype.card (ZpCube p n) : ℂ) from Complex.conj_natCast _]
    rw [map_sum]
    rw [mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [← psi_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    rw [show (f x - linearOf α x) + -(f y - linearOf α y) =
            (f x - f y) - (linearOf α x - linearOf α y) by ring]
    rw [h_lin_sub]]
  -- Step 2: swap inner sums to put ∑_α innermost.
  rw [show
    ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
      ∑ α : Fin n → ZMod p, ∑ x : ZpCube p n, ∑ y : ZpCube p n,
        psi p ((f x - f y) - linearOf α (x - y))) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) *
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
      ∑ x : ZpCube p n, ∑ y : ZpCube p n,
        psi p (f x - f y) *
          ∑ α : Fin n → ZMod p, psi p (-(linearOf α (x - y))) from by
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    -- ψ((fx - fy) - α(x - y)) = ψ(fx - fy) · ψ(-α(x - y)).
    rw [show (f x - f y) - linearOf α (x - y) =
            (f x - f y) + -(linearOf α (x - y)) from by ring]
    rw [AddChar.map_add_eq_mul]]
  -- Step 3: the inner ∑_α ψ(-α(x - y)) = ∑_β ψ(β(x - y)) (sub β = -α) = N · [x = y].
  rw [show
    (∑ x : ZpCube p n, ∑ y : ZpCube p n,
        psi p (f x - f y) *
          ∑ α : Fin n → ZMod p, psi p (-(linearOf α (x - y)))) =
    ∑ x : ZpCube p n, ∑ y : ZpCube p n,
        psi p (f x - f y) *
          (if x - y = 0 then ((p : ℂ) ^ n) else 0) from by
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    congr 1
    -- ∑_α ψ(-α(x-y)) = ∑_β ψ(β(x-y)) via reindex β = -α.
    rw [show (∑ α : Fin n → ZMod p, psi p (-(linearOf α (x - y)))) =
            ∑ α : Fin n → ZMod p, psi p (linearOf (-α) (x - y)) from
      Finset.sum_congr rfl (fun α _ => by
        congr 1
        show -(linearOf α (x - y)) = linearOf (-α) (x - y)
        unfold linearOf
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        show -(α i * (x - y) i) = (-α) i * (x - y) i
        rw [Pi.neg_apply]
        ring)]
    let negAlphaEquiv : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
      { toFun := fun α => -α
        invFun := fun α => -α
        left_inv := fun α => by funext i; show -(-α i) = α i; ring
        right_inv := fun α => by funext i; show -(-α i) = α i; ring }
    rw [show (∑ α : Fin n → ZMod p, psi p (linearOf (-α) (x - y))) =
            ∑ β : Fin n → ZMod p, psi p (linearOf β (x - y)) from by
      have := Equiv.sum_comp negAlphaEquiv
        (fun β : Fin n → ZMod p => psi p (linearOf β (x - y)))
      exact this]
    exact sum_psi_orth (x - y)]
  -- Step 4: only y = x contributes (then x - y = 0).
  rw [show
    (∑ x : ZpCube p n, ∑ y : ZpCube p n,
        psi p (f x - f y) *
          (if x - y = 0 then ((p : ℂ) ^ n) else 0)) =
      (p : ℂ) ^ n * (Fintype.card (ZpCube p n) : ℂ) from by
    rw [show
      (∑ x : ZpCube p n, ∑ y : ZpCube p n,
          psi p (f x - f y) *
            (if x - y = 0 then ((p : ℂ) ^ n) else 0)) =
        ∑ x : ZpCube p n,
          (psi p (f x - f x) * ((p : ℂ) ^ n)) from by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_eq_single x]
      · simp [sub_self]
      · intros y _ hyx
        have h_sub : x - y ≠ 0 := by
          intro h
          apply hyx
          have : y = x := by linear_combination -h
          exact this
        rw [ite_eq_right h_sub, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h]
    rw [show (∑ x : ZpCube p n, psi p (f x - f x) * ((p : ℂ) ^ n)) =
            ∑ x : ZpCube p n, (1 : ℂ) * ((p : ℂ) ^ n) from
      Finset.sum_congr rfl (fun x _ => by
        rw [sub_self, AddChar.map_zero_eq_one])]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, mul_comm]]
  -- Step 5: combine: (1/N) · (1/N) · N · N = 1.
  rw [h_card_eq]
  field_simp

/-- **`T_1` in Fourier-expanded form.**  For any `f : ZpCube p n → ZMod p`,
```
zpBLRTerm f 1  =  ∑_α  (linFhat f α · conj(linFhat f α)) · linFhat f α
              =  ∑_α  |A_α|² · A_α.
```

Proof: expand the three `linFhat` factors into triple sums over `x, y, z`,
combine the inner `ψ` factors via `AddChar.map_add_eq_mul` and
`psi_neg_eq_conj`, then push the outer `∑_α` to the innermost position.
Character orthogonality (`sum_psi_orth`) collapses the inner sum to
`N · [y = x + z]`, which restricts the triple sum to a double sum
matching `T_1`'s definition. -/
theorem zpBLRTerm_one_eq_sum_normSq_mul_linFhat
    {n : ℕ} (f : ZpCube p n → ZMod p) :
    zpBLRTerm f 1 =
      ∑ α : Fin n → ZMod p,
        (linFhat f α * (starRingEnd ℂ (linFhat f α))) * linFhat f α := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h_card_nat : Fintype.card (ZpCube p n) = p ^ n := by
    simp [ZpCube, ZMod.card]
  have h_card_eq : (Fintype.card (ZpCube p n) : ℂ) = (p : ℂ) ^ n := by
    rw [h_card_nat]; push_cast; rfl
  have h_card_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    rw [h_card_eq]
    exact pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
  -- Linearity: -α(x) + α(y) - α(z) = α(-x + y - z).
  have h_lin_combo : ∀ (α : Fin n → ZMod p) (x y z : ZpCube p n),
      -(linearOf α x) + linearOf α y - linearOf α z =
        linearOf α (fun i => -(x i) + y i - z i) := by
    intro α x y z
    show -(∑ i, α i * x i) + (∑ i, α i * y i) - (∑ i, α i * z i) =
      ∑ i, α i * (- (x i) + y i - z i)
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    show -(α i * x i) + α i * y i - α i * z i =
      α i * (-(x i) + y i - z i)
    ring
  -- Step A: expand RHS to triple sum, push the (1/N)³ factor out.
  rw [show (∑ α : Fin n → ZMod p,
          (linFhat f α * (starRingEnd ℂ (linFhat f α))) * linFhat f α) =
        (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
          ∑ α : Fin n → ZMod p,
          ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
            psi p ((f x - f y + f z) +
              linearOf α (fun i => -(x i) + y i - z i)) from by
    unfold linFhat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [map_mul, map_div₀, map_one]
    rw [show starRingEnd ℂ ((Fintype.card (ZpCube p n) : ℂ)) =
              (Fintype.card (ZpCube p n) : ℂ) from Complex.conj_natCast _]
    rw [map_sum]
    rw [show (1 / (Fintype.card (ZpCube p n) : ℂ) *
              ∑ x : ZpCube p n, psi p (f x - linearOf α x)) *
            (1 / (Fintype.card (ZpCube p n) : ℂ) *
              ∑ y : ZpCube p n,
                starRingEnd ℂ (psi p (f y - linearOf α y))) *
            (1 / (Fintype.card (ZpCube p n) : ℂ) *
              ∑ z : ZpCube p n, psi p (f z - linearOf α z)) =
          (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
            ((∑ x : ZpCube p n, psi p (f x - linearOf α x)) *
             (∑ y : ZpCube p n,
                starRingEnd ℂ (psi p (f y - linearOf α y))) *
             (∑ z : ZpCube p n, psi p (f z - linearOf α z))) from by ring]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    -- Two applications of `sum_mul_sum` give
    --   ∑ x, ∑ z, (∑ y, ψ_x · conj(ψ_y)) · ψ_z
    -- Push ψ_z inside the y-sum and swap the z/y order to obtain
    --   ∑ x, ∑ y, ∑ z, ψ_x · conj(ψ_y) · ψ_z.
    rw [show
      (∑ x : ZpCube p n, ∑ z : ZpCube p n,
          (∑ y : ZpCube p n,
              psi p (f x - linearOf α x) *
                starRingEnd ℂ (psi p (f y - linearOf α y))) *
            psi p (f z - linearOf α z)) =
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x - linearOf α x) *
            starRingEnd ℂ (psi p (f y - linearOf α y)) *
            psi p (f z - linearOf α z) from by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [show
        (∑ z : ZpCube p n,
            (∑ y : ZpCube p n,
                psi p (f x - linearOf α x) *
                  starRingEnd ℂ (psi p (f y - linearOf α y))) *
              psi p (f z - linearOf α z)) =
          ∑ z : ZpCube p n, ∑ y : ZpCube p n,
            psi p (f x - linearOf α x) *
              starRingEnd ℂ (psi p (f y - linearOf α y)) *
              psi p (f z - linearOf α z) from by
        refine Finset.sum_congr rfl ?_
        intro z _
        rw [Finset.sum_mul]]
      exact Finset.sum_comm]
    -- Combine the inner ψ factors inside each (x, y, z).
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    refine Finset.sum_congr rfl ?_
    intro z _
    -- ψ(fx - αx) · conj(ψ(fy - αy)) · ψ(fz - αz)
    -- = ψ(fx - αx) · ψ(-(fy - αy)) · ψ(fz - αz)
    -- = ψ((fx - αx) + (-(fy - αy)) + (fz - αz))
    -- = ψ((fx - fy + fz) + (-αx + αy - αz))
    -- = ψ((fx - fy + fz) + α(-x + y - z))   [by linearity]
    rw [← psi_neg_eq_conj]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    rw [show (f x - linearOf α x) + -(f y - linearOf α y) +
             (f z - linearOf α z) =
          (f x - f y + f z) +
            (-(linearOf α x) + linearOf α y - linearOf α z) by ring]
    rw [h_lin_combo]]
  -- Step B: swap ∑_α to innermost.
  rw [show
    ((1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        ∑ α : Fin n → ZMod p,
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p ((f x - f y + f z) +
            linearOf α (fun i => -(x i) + y i - z i))) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x - f y + f z) *
            ∑ α : Fin n → ZMod p,
              psi p (linearOf α (fun i => -(x i) + y i - z i)) from by
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [AddChar.map_add_eq_mul]]
  -- Step C: apply orthogonality on the inner ∑_α.
  rw [show
    ((1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x - f y + f z) *
            ∑ α : Fin n → ZMod p,
              psi p (linearOf α (fun i => -(x i) + y i - z i))) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x - f y + f z) *
            (if (fun i => -(x i) + y i - z i) = 0
              then ((p : ℂ) ^ n) else 0) from by
    apply congrArg (((1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3) * ·)
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    refine Finset.sum_congr rfl ?_
    intro z _
    apply congrArg (psi p (f x - f y + f z) * ·)
    exact sum_psi_orth _]
  -- Step D: the indicator picks y = x + z.  Restrict accordingly.
  rw [show
    ((1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        ∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x - f y + f z) *
            (if (fun i => -(x i) + y i - z i) = 0
              then ((p : ℂ) ^ n) else 0)) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 3 *
        (((p : ℂ) ^ n) *
          ∑ x : ZpCube p n, ∑ z : ZpCube p n,
            psi p (f x + f z - f (fun i => x i + z i))) from by
    congr 1
    rw [show
      (∑ x : ZpCube p n, ∑ y : ZpCube p n, ∑ z : ZpCube p n,
        psi p (f x - f y + f z) *
          (if (fun i => -(x i) + y i - z i) = 0
            then ((p : ℂ) ^ n) else 0)) =
      ∑ x : ZpCube p n, ∑ z : ZpCube p n,
        psi p (f x - f (fun i => x i + z i) + f z) *
          ((p : ℂ) ^ n) from by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro z _
      -- ∑_y ψ(fx - fy + fz) · [(-x + y - z = 0) ? p^n : 0]
      -- Only y = x + z contributes.
      rw [Finset.sum_eq_single (fun i => x i + z i)]
      · have h_eq : (fun i => -(x i) + (x i + z i) - z i) = (0 : ZpCube p n) := by
          funext i
          show -(x i) + (x i + z i) - z i = 0
          ring
        rw [ite_eq_left h_eq]
      · intros y _ hy
        have h_ne : (fun i => -(x i) + y i - z i) ≠ (0 : ZpCube p n) := by
          intro h
          apply hy
          funext i
          have := congrFun h i
          show y i = x i + z i
          have h0 : (0 : ZpCube p n) i = 0 := Pi.zero_apply i
          rw [h0] at this
          linear_combination this
        rw [ite_eq_right h_ne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h]
    rw [show
      (∑ x : ZpCube p n, ∑ z : ZpCube p n,
        psi p (f x - f (fun i => x i + z i) + f z) * ((p : ℂ) ^ n)) =
      ((p : ℂ) ^ n) *
        ∑ x : ZpCube p n, ∑ z : ZpCube p n,
          psi p (f x + f z - f (fun i => x i + z i)) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [show f x - f (fun i => x i + z i) + f z =
              f x + f z - f (fun i => x i + z i) from by ring]
      ring]]
  -- Step E: rewrite zpBLRTerm f 1 to match.
  unfold zpBLRTerm
  rw [show
    (1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ)) *
      ∑ xy : ZpCube p n × ZpCube p n,
        psi p (1 * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i))) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 2 *
      ∑ x : ZpCube p n, ∑ z : ZpCube p n,
        psi p (f x + f z - f (fun i => x i + z i)) from by
    rw [show
      (1 / (Fintype.card (ZpCube p n × ZpCube p n) : ℂ)) =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) ^ 2 from by
      rw [Fintype.card_prod]
      push_cast
      ring]
    congr 1
    rw [show ∑ xy : ZpCube p n × ZpCube p n,
            psi p (1 * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i))) =
          ∑ x : ZpCube p n, ∑ z : ZpCube p n,
            psi p (1 * (f x + f z - f (fun i => x i + z i))) from by
      exact Fintype.sum_prod_type
        (fun xy : ZpCube p n × ZpCube p n =>
          psi p (1 * (f xy.1 + f xy.2 - f (fun i => xy.1 i + xy.2 i))))]
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [one_mul]]
  -- Step F: combine: (1/N)² = (1/N)³ · N, so we factor out.
  rw [h_card_eq]
  have hp_ne : ((p : ℂ)) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hp_pow_ne : ((p : ℂ)) ^ n ≠ 0 := pow_ne_zero _ hp_ne
  have h_pow_collapse :
      (1 / ((p : ℂ)) ^ n) ^ 2 = (1 / ((p : ℂ)) ^ n) ^ 3 * ((p : ℂ)) ^ n := by
    field_simp
  rw [h_pow_collapse]
  ring

/-- **Lemma 3.14, algebraic core.**  Once the `T_1` bound `‖T_1 f‖ ≤ d`
is supplied, the Lemma 3.14 conclusion follows from the closed-form
identity `zpBLRAcceptance_eq_one_plus_term` and triangle inequality. -/
theorem zpBLRAcceptance_le_of_T1_bound {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {d : ℝ}
    (h_T1 : ‖zpBLRTerm f 1‖ ≤ d) :
    ‖zpBLRAcceptance f‖ ≤
      (1 / (p : ℝ)) * (1 + (p - 1 : ℝ) * d) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  rw [zpBLRAcceptance_eq_one_plus_term hf]
  have hp_pos : 0 < (p : ℝ) := by
    have := Nat.Prime.pos (Fact.out : Nat.Prime p); exact_mod_cast this
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by
    have := Nat.Prime.one_lt (Fact.out : Nat.Prime p); exact_mod_cast this.le
  -- Identify ‖1/p‖ = 1/p in ℂ.
  have h_norm_inv_p :
      ‖(1 / (Fintype.card (ZMod p) : ℂ))‖ = 1 / (p : ℝ) := by
    rw [norm_div, norm_one]
    congr 1
    rw [Complex.norm_natCast, ZMod.card]
  rw [norm_mul, h_norm_inv_p]
  -- Triangle inequality on 1 + (p-1) · T_1.
  have h_triangle :
      ‖(1 : ℂ) +
          ((Fintype.card (ZMod p) : ℂ) - 1) * zpBLRTerm f 1‖ ≤
        1 + (p - 1 : ℝ) * d := by
    have h_step1 :
        ‖(1 : ℂ) +
            ((Fintype.card (ZMod p) : ℂ) - 1) * zpBLRTerm f 1‖ ≤
          ‖(1 : ℂ)‖ +
            ‖((Fintype.card (ZMod p) : ℂ) - 1) * zpBLRTerm f 1‖ :=
      norm_add_le _ _
    have h_norm_one : ‖(1 : ℂ)‖ = 1 := norm_one
    have h_norm_p_minus_one :
        ‖((Fintype.card (ZMod p) : ℂ) - 1)‖ = (p - 1 : ℝ) := by
      rw [ZMod.card]
      rw [show ((p : ℕ) : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (by linarith)
    have h_step2 :
        ‖((Fintype.card (ZMod p) : ℂ) - 1) * zpBLRTerm f 1‖ ≤
          (p - 1 : ℝ) * d := by
      rw [norm_mul, h_norm_p_minus_one]
      have h_p_minus_one_nn : 0 ≤ (p - 1 : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h_T1 h_p_minus_one_nn
    linarith
  have h_inv_p_nn : 0 ≤ (1 / (p : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left h_triangle h_inv_p_nn

/-- **Lemma 3.14.**  For `f` respecting exponentiation, the basic BLR
test acceptance over `Z_p` is at most
```
(1/p) · (1 + (p − 1) · max_α |linFhat f α|).
```

*Proof sketch* (paper, with our reduction):  By
`zpBLRAcceptance_eq_one_plus_term`, the acceptance reduces to
`(1/p) · (1 + (p − 1) · T_1)`.  By triangle inequality (cf.
`zpBLRAcceptance_le_of_T1_bound`), it suffices to bound `‖T_1‖ ≤ d`.

The remaining step `‖T_1‖ ≤ d := max_α |linFhat f α|` follows from the
identity (`zpBLRTerm_one_eq_sum_normSq_mul_linFhat` below)
```
T_1(f) = ∑_α (linFhat f α · conj(linFhat f α)) · linFhat f α
       = ∑_α |A_α|² · A_α
```
plus the Parseval identity `∑_α |A_α|² = 1` and the triangle bound. -/
theorem zpBLRAcceptance_le {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {d : ℝ}
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d) :
    ‖zpBLRAcceptance f‖ ≤
      (1 / (p : ℝ)) * (1 + (p - 1 : ℝ) * d) := by
  -- The `‖T_1‖ ≤ d` step:  combining the closed-form
  -- T_1 = ∑_α |A_α|² · A_α with Parseval ∑_α |A_α|² = 1 yields
  -- ‖T_1‖ ≤ ∑_α |A_α|² · ‖A_α‖ ≤ d · ∑ |A_α|² = d.
  apply zpBLRAcceptance_le_of_T1_bound hf
  -- Substitute the closed form of `T_1`.
  rw [zpBLRTerm_one_eq_sum_normSq_mul_linFhat]
  -- Triangle inequality.
  refine (norm_sum_le _ _).trans ?_
  -- Simplify each summand: ‖(A · conj A) · A‖ = normSq A · ‖A‖.
  have h_summand_eq : ∀ α : Fin n → ZMod p,
      ‖(linFhat f α * starRingEnd ℂ (linFhat f α)) * linFhat f α‖ =
        Complex.normSq (linFhat f α) * ‖linFhat f α‖ := by
    intro α
    rw [norm_mul, Complex.mul_conj]
    congr 1
    rw [Complex.norm_real]
    exact abs_of_nonneg (Complex.normSq_nonneg _)
  simp_rw [h_summand_eq]
  -- Bound ‖A_α‖ ≤ d.
  have h_normSq_nn : ∀ α : Fin n → ZMod p, 0 ≤ Complex.normSq (linFhat f α) :=
    fun α => Complex.normSq_nonneg _
  refine (Finset.sum_le_sum (fun α _ =>
      mul_le_mul_of_nonneg_left (hf_dist α) (h_normSq_nn α))).trans ?_
  -- ∑ α normSq A_α · d = d · ∑ α normSq A_α = d · 1 = d (Parseval).
  rw [← Finset.sum_mul]
  have h_parseval :
      ∑ α : Fin n → ZMod p, Complex.normSq (linFhat f α) = 1 := by
    have hcomplex := sum_normSq_linFhat_eq_one f
    have h_step :
        (∑ α : Fin n → ZMod p,
            (Complex.normSq (linFhat f α) : ℂ)) = 1 := by
      rw [← hcomplex]
      refine Finset.sum_congr rfl ?_
      intro α _
      rw [Complex.mul_conj]
    have h_cast :
        ((∑ α : Fin n → ZMod p, Complex.normSq (linFhat f α) : ℝ) : ℂ) = 1 := by
      push_cast
      exact h_step
    exact_mod_cast h_cast
  rw [h_parseval, one_mul]

/-! ### Z_p Fourier expansion of `ψ ∘ (c · f)` and Plancherel

For `c ≠ 0` with `RespectsExp f`, the function `z ↦ ψ(c · f(z))` admits
the Fourier expansion
```
ψ(c · f(z)) = ∑_α linFhat f (c⁻¹ · α) · ψ(linearOf α z)
```
with bounded Fourier coefficients `|linFhat f (c⁻¹ · α)| ≤ d(f)`.

We also need a general Plancherel-style bound for arbitrary
`g : ZpCube p n → ℂ`:
```
∑_α |g_Fhat(α)|² = (1/N) · ∑_x |g(x)|²
```
where `g_Fhat(α) := (1/N) · ∑_y g(y) · ψ(-linearOf α y)`.

These together with Cauchy–Schwarz give the **Z_p three-function bound**:
```
‖(1/N²) · ∑_{u, v} ψ(c · f(u+v)) · g(u) · h(v)‖ ≤ d(f)
```
for unit-modulus `g, h`. -/

/-- Z_p Fourier coefficient of `ψ ∘ (c · f)` for `c ≠ 0` and
`RespectsExp f`:
```
(1/N) · ∑_y ψ(c · f(y) - linearOf α y) = linFhat f (c⁻¹ · α).
```
Proved by the substitution `x = c · y` (a bijection by `mulEquiv c hc`)
and `RespectsExp`. -/
theorem linFhat_scale_eq {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {c : ZMod p} (hc : c ≠ 0)
    (α : Fin n → ZMod p) :
    linFhat f (fun i => c⁻¹ * α i) =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ y : ZpCube p n, psi p (c * f y - linearOf α y) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold linFhat
  congr 1
  -- Reindex via `mulEquiv c hc` : x ↦ c · x.
  rw [show (∑ x : ZpCube p n,
            psi p (f x - linearOf (fun i => c⁻¹ * α i) x)) =
          ∑ y : ZpCube p n,
            psi p (f (mulEquiv c hc y) -
              linearOf (fun i => c⁻¹ * α i) (mulEquiv c hc y)) from
    (Equiv.sum_comp (mulEquiv c hc)
      (fun x => psi p (f x -
        linearOf (fun i => c⁻¹ * α i) x))).symm]
  refine Finset.sum_congr rfl ?_
  intro y _
  -- f (c · y) = c · f y (RespectsExp).
  have h_f : f (mulEquiv c hc y) = c * f y := (hf c hc y).symm
  -- linearOf (c⁻¹ · α) (c · y) = linearOf α y (scaling cancels).
  have h_lin :
      linearOf (fun i => c⁻¹ * α i) (mulEquiv c hc y) = linearOf α y := by
    show ∑ i, (c⁻¹ * α i) * (c * y i) = ∑ i, α i * y i
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (c⁻¹ * α i) * (c * y i) = (c⁻¹ * c) * (α i * y i) by ring]
    rw [inv_mul_cancel₀ hc, one_mul]
  rw [h_f, h_lin]

/-- **Z_p Fourier expansion of `ψ ∘ (c · f)`.**  For `c ≠ 0` and
`RespectsExp f`,
```
ψ(c · f(x)) = ∑_α linFhat f (c⁻¹ · α) · ψ(linearOf α x).
```
Proof: apply `fourier_inversion` to `z ↦ ψ(c · f(z))` and identify the
Fourier coefficient via `linFhat_scale_eq`. -/
theorem psi_c_f_fourier_expand {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {c : ZMod p} (hc : c ≠ 0) (x : ZpCube p n) :
    psi p (c * f x) =
      ∑ α : Fin n → ZMod p,
        linFhat f (fun i => c⁻¹ * α i) * psi p (linearOf α x) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h_inv := fourier_inversion (fun z => psi p (c * f z)) x
  rw [← h_inv]
  refine Finset.sum_congr rfl ?_
  intro α _
  congr 1
  rw [linFhat_scale_eq hf hc α]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [show psi p (c * f y) * psi p (-linearOf α y) =
        psi p (c * f y + -linearOf α y) from
      (AddChar.map_add_eq_mul (psi p) _ _).symm]
  congr 1
  show c * f y + -linearOf α y = c * f y - linearOf α y
  ring

/-- Bound on Fourier coefficients of `ψ ∘ (c · f)`:  for `c ≠ 0` and
`RespectsExp f`, every Fourier coefficient is bounded by `d(f)`. -/
theorem psi_c_f_fhat_norm_le {n : ℕ} {f : ZpCube p n → ZMod p}
    {d : ℝ} (hd : ∀ α, ‖linFhat f α‖ ≤ d)
    {c : ZMod p} (α : Fin n → ZMod p) :
    ‖linFhat f (fun i => c⁻¹ * α i)‖ ≤ d := hd _

/-- The "shifted-character Fourier coefficient" `gPHat(α) :=
(1/N) · ∑_x g(x) · ψ(linearOf α x)`.  Differs from `linFhat`-style
coefficients by a sign in the character argument. -/
noncomputable def gPHat {n : ℕ} (g : ZpCube p n → ℂ) (α : Fin n → ZMod p) : ℂ :=
  (1 / (Fintype.card (ZpCube p n) : ℂ)) *
    ∑ x : ZpCube p n, g x * psi p (linearOf α x)

/-- **Plancherel for `gPHat`.**  For any `g : ZpCube p n → ℂ`,
```
∑_α |gPHat(α)|² = (1/N) · ∑_x |g(x)|².
```
Proof mirrors `sum_normSq_linFhat_eq_one`: expand `gPHat(α) · conj(gPHat(α))`
into a triple sum, combine `ψ · conj(ψ) = ψ · ψ(-·)` via `psi_neg_eq_conj`,
swap `∑_α` to innermost, apply `sum_psi_orth` and filter to `y = x`. -/
theorem sum_normSq_gPHat_eq {n : ℕ} (g : ZpCube p n → ℂ) :
    (∑ α : Fin n → ZMod p, gPHat g α * starRingEnd ℂ (gPHat g α)) =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h_card_nat : Fintype.card (ZpCube p n) = p ^ n := by
    simp [ZpCube, ZMod.card]
  have h_card_eq : (Fintype.card (ZpCube p n) : ℂ) = (p : ℂ) ^ n := by
    rw [h_card_nat]; push_cast; rfl
  have h_card_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    rw [h_card_eq]
    exact pow_ne_zero _ (by exact_mod_cast hp_pos.ne')
  -- Step 1: unfold gPHat and combine conj.
  unfold gPHat
  rw [show (∑ α : Fin n → ZMod p,
            ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
              ∑ x : ZpCube p n, g x * psi p (linearOf α x)) *
            starRingEnd ℂ
              ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
                ∑ x : ZpCube p n, g x * psi p (linearOf α x))) =
          (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ α : Fin n → ZMod p,
              ∑ x : ZpCube p n, ∑ y : ZpCube p n,
                g x * starRingEnd ℂ (g y) *
                  psi p (linearOf α (x - y)) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [map_mul, map_div₀, map_one]
    rw [show starRingEnd ℂ ((Fintype.card (ZpCube p n) : ℂ)) =
              (Fintype.card (ZpCube p n) : ℂ) from Complex.conj_natCast _]
    rw [map_sum]
    rw [mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [map_mul]
    rw [show starRingEnd ℂ (psi p (linearOf α y)) =
            psi p (-linearOf α y) from (psi_neg_eq_conj _).symm]
    rw [show (g x * psi p (linearOf α x)) *
            (starRingEnd ℂ (g y) * psi p (-linearOf α y)) =
          (g x * starRingEnd ℂ (g y)) *
            (psi p (linearOf α x) * psi p (-linearOf α y)) from by ring]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    show linearOf α x + -linearOf α y = linearOf α (x - y)
    show (∑ i, α i * x i) + -(∑ i, α i * y i) = ∑ i, α i * (x - y) i
    rw [show (∑ i, α i * x i) + -(∑ i, α i * y i) =
            (∑ i, α i * x i) - (∑ i, α i * y i) from by ring]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    show α i * x i - α i * y i = α i * (x i - y i)
    ring]
  -- Step 2: swap ∑_α to innermost.
  rw [show
    (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ α : Fin n → ZMod p,
          ∑ x : ZpCube p n, ∑ y : ZpCube p n,
            g x * starRingEnd ℂ (g y) * psi p (linearOf α (x - y)) =
    (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, ∑ y : ZpCube p n,
          g x * starRingEnd ℂ (g y) *
            ∑ α : Fin n → ZMod p, psi p (linearOf α (x - y)) from by
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.mul_sum]]
  -- Step 3: ∑_α ψ(α(x-y)) = N · [x = y] via sum_psi_orth.
  rw [show
    (∑ x : ZpCube p n, ∑ y : ZpCube p n,
        g x * starRingEnd ℂ (g y) *
          ∑ α : Fin n → ZMod p, psi p (linearOf α (x - y))) =
    ∑ x : ZpCube p n, ∑ y : ZpCube p n,
        g x * starRingEnd ℂ (g y) *
          (if x - y = 0 then ((p : ℂ) ^ n) else 0) from by
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    congr 1
    exact sum_psi_orth _]
  -- Step 4: only y = x contributes.
  rw [show (∑ x : ZpCube p n, ∑ y : ZpCube p n,
        g x * starRingEnd ℂ (g y) *
          (if x - y = 0 then ((p : ℂ) ^ n) else 0)) =
      ((p : ℂ) ^ n) * ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x) from by
    rw [show (∑ x : ZpCube p n, ∑ y : ZpCube p n,
            g x * starRingEnd ℂ (g y) *
              (if x - y = 0 then ((p : ℂ) ^ n) else 0)) =
          ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x) * ((p : ℂ) ^ n) from by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_eq_single x]
      · simp [sub_self]
      · intros y _ hyx
        have h_sub : x - y ≠ 0 := by
          intro h
          apply hyx
          have : y = x := by linear_combination -h
          exact this
        rw [ite_eq_right h_sub, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _; ring]
  -- Step 5: combine (1/N)² · N · (sum) = (1/N) · (sum).
  rw [h_card_eq]
  rw [show
    (1 / ((p : ℂ) ^ n)) * (1 / ((p : ℂ) ^ n)) *
      (((p : ℂ) ^ n) *
        ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x)) =
    (1 / ((p : ℂ) ^ n)) *
      ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x) from by
    field_simp]

/-- Plancherel for unit-modulus `g`:  `∑_α |gPHat(α)|² ≤ 1`. -/
theorem sum_normSq_gPHat_le_one_of_unit_modulus {n : ℕ}
    (g : ZpCube p n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (∑ α : Fin n → ZMod p, ‖gPHat g α‖^2) ≤ 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  -- By `sum_normSq_gPHat_eq`, it suffices that `(1/N) · ∑ ‖g x‖² ≤ 1`.
  have h_re_eq : (∑ α : Fin n → ZMod p,
        (gPHat g α * starRingEnd ℂ (gPHat g α)).re) =
      ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x)).re := by
    rw [← sum_normSq_gPHat_eq]
    rw [Complex.re_sum]
  -- Each summand is the real-valued normSq.
  have h_summand : ∀ α : Fin n → ZMod p,
      (gPHat g α * starRingEnd ℂ (gPHat g α)).re = ‖gPHat g α‖^2 := by
    intro α
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_eq_norm_sq _
  have h_lhs :
      (∑ α : Fin n → ZMod p, ‖gPHat g α‖^2) =
        (∑ α : Fin n → ZMod p,
          (gPHat g α * starRingEnd ℂ (gPHat g α)).re) := by
    refine Finset.sum_congr rfl ?_
    intro α _; exact (h_summand α).symm
  rw [h_lhs, h_re_eq]
  -- Compute (1/N · sum g · conj g).re = (1/N) · ∑ |g x|².
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have h_card_nat : Fintype.card (ZpCube p n) = p ^ n := by
    simp [ZpCube, ZMod.card]
  have h_card_real_pos : (0 : ℝ) < (Fintype.card (ZpCube p n) : ℝ) := by
    rw [h_card_nat]; exact_mod_cast pow_pos hp_pos _
  -- (1/N · sum g · conj g) is a real number ((1/N) · ∑ |g x|²) cast to ℂ.
  have h_eq_real :
      ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x)).re =
        (1 / (Fintype.card (ZpCube p n) : ℝ)) *
          ∑ x : ZpCube p n, ‖g x‖^2 := by
    rw [show
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, g x * starRingEnd ℂ (g x) =
      ((1 / (Fintype.card (ZpCube p n) : ℝ) *
        ∑ x : ZpCube p n, ‖g x‖^2 : ℝ) : ℂ) from by
      push_cast
      refine congr_arg₂ _ rfl ?_
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Complex.mul_conj]
      rw [Complex.normSq_eq_norm_sq]
      push_cast
      rfl]
    rw [Complex.ofReal_re]
  rw [h_eq_real]
  -- Bound (1/N) · ∑ |g x|² ≤ (1/N) · N · 1 = 1.
  have h_sum_le :
      ∑ x : ZpCube p n, ‖g x‖^2 ≤ (Fintype.card (ZpCube p n) : ℝ) := by
    have h_bound : ∀ x : ZpCube p n, ‖g x‖^2 ≤ 1 := by
      intro x
      have := hg x
      nlinarith [norm_nonneg (g x)]
    calc
      ∑ x : ZpCube p n, ‖g x‖^2 ≤ ∑ _x : ZpCube p n, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => h_bound x)
      _ = (Fintype.card (ZpCube p n) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  calc
    (1 / (Fintype.card (ZpCube p n) : ℝ)) * ∑ x : ZpCube p n, ‖g x‖^2
        ≤ (1 / (Fintype.card (ZpCube p n) : ℝ)) *
            (Fintype.card (ZpCube p n) : ℝ) :=
          mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = 1 := by field_simp

/-- AM–GM: for arbitrary `gPHat`, `hPHat`,
`∑_α |gPHat(α)| · |hPHat(α)| ≤ (∑_α |gPHat(α)|² + ∑_α |hPHat(α)|²) / 2`. -/
lemma sum_mul_le_sum_sq_div_two {n : ℕ}
    (a b : (Fin n → ZMod p) → ℝ) :
    ∑ α : Fin n → ZMod p, a α * b α ≤
      (∑ α : Fin n → ZMod p, (a α)^2 + ∑ α : Fin n → ZMod p, (b α)^2) / 2 := by
  have h_pointwise : ∀ α : Fin n → ZMod p,
      a α * b α ≤ ((a α)^2 + (b α)^2) / 2 := by
    intro α
    have h := sq_nonneg (a α - b α)
    nlinarith
  calc
    ∑ α : Fin n → ZMod p, a α * b α
        ≤ ∑ α : Fin n → ZMod p, ((a α)^2 + (b α)^2) / 2 :=
          Finset.sum_le_sum (fun α _ => h_pointwise α)
    _ = (∑ α : Fin n → ZMod p, (a α)^2 +
          ∑ α : Fin n → ZMod p, (b α)^2) / 2 := by
          rw [← Finset.sum_div, ← Finset.sum_add_distrib]

/-- For unit-modulus `g, h`,
`∑_α ‖gPHat(α)‖ · ‖hPHat(α)‖ ≤ 1` via AM–GM + Plancherel. -/
theorem sum_norm_gPHat_mul_hPHat_le_one {n : ℕ}
    (g h : ZpCube p n → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    (∑ α : Fin n → ZMod p, ‖gPHat g α‖ * ‖gPHat h α‖) ≤ 1 := by
  have h_amgm := sum_mul_le_sum_sq_div_two
    (fun α => ‖gPHat g α‖) (fun α => ‖gPHat h α‖)
  have hg_parseval := sum_normSq_gPHat_le_one_of_unit_modulus g hg
  have hh_parseval := sum_normSq_gPHat_le_one_of_unit_modulus h hh
  linarith

/-! ### Z_p three-function identity and bound -/

/-- **Z_p three-function Fourier identity.**  For `c ≠ 0`,
`RespectsExp f`, and arbitrary `g, h : ZpCube p n → ℂ`,
```
(1/N²) · ∑_{u, v} ψ(c · f(u+v)) · g(u) · h(v)
  = ∑_α linFhat f (c⁻¹ · α) · gPHat g α · gPHat h α.
```

Z_p analog of `cube_avg_three_eq_sum_fhat`.  Proof: substitute the
Fourier expansion `ψ(c · f(u+v)) = ∑_α linFhat f (c⁻¹ · α) · ψ(α · u) ·
ψ(α · v)` and pull the α-sum out via Fubini. -/
theorem zp_three_function_expand {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {c : ZMod p} (hc : c ≠ 0)
    (g h : ZpCube p n → ℂ) :
    (1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
      ∑ u : ZpCube p n, ∑ v : ZpCube p n,
        psi p (c * f (fun i => u i + v i)) * g u * h v =
    ∑ α : Fin n → ZMod p,
      linFhat f (fun i => c⁻¹ * α i) * gPHat g α * gPHat h α := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  -- Substitute the Fourier expansion of ψ(c · f(u+v)).
  rw [show
    (fun u : ZpCube p n =>
      ∑ v : ZpCube p n, psi p (c * f (fun i => u i + v i)) * g u * h v) =
    (fun u =>
      ∑ v : ZpCube p n,
        (∑ α : Fin n → ZMod p,
          linFhat f (fun i => c⁻¹ * α i) *
            psi p (linearOf α (fun i => u i + v i))) *
          g u * h v) from by
    funext u
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [psi_c_f_fourier_expand hf hc]]
  rw [show
    (fun u : ZpCube p n =>
      ∑ v : ZpCube p n,
        (∑ α : Fin n → ZMod p,
          linFhat f (fun i => c⁻¹ * α i) *
            psi p (linearOf α (fun i => u i + v i))) *
          g u * h v) =
    (fun u =>
      ∑ v : ZpCube p n,
        ∑ α : Fin n → ZMod p,
          linFhat f (fun i => c⁻¹ * α i) *
            psi p (linearOf α u) *
            psi p (linearOf α v) * g u * h v) from by
    funext u
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro α _
    -- ψ(α · (u + v)) = ψ(α · u + α · v) = ψ(α · u) · ψ(α · v)
    rw [show linearOf α (fun i => u i + v i) =
            linearOf α u + linearOf α v from by
      show ∑ i, α i * (u i + v i) = (∑ i, α i * u i) + ∑ i, α i * v i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring]
    rw [AddChar.map_add_eq_mul]
    ring]
  rw [show
    (1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
      ∑ u : ZpCube p n,
        ∑ v : ZpCube p n,
          ∑ α : Fin n → ZMod p,
            linFhat f (fun i => c⁻¹ * α i) *
              psi p (linearOf α u) *
              psi p (linearOf α v) * g u * h v =
    ∑ α : Fin n → ZMod p,
      linFhat f (fun i => c⁻¹ * α i) *
        ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ u : ZpCube p n, g u * psi p (linearOf α u)) *
        ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ v : ZpCube p n, h v * psi p (linearOf α v)) from by
    -- Swap ∑_α outside: ∑u∑v∑α → ∑u∑α∑v → ∑α∑u∑v.
    rw [show
      (∑ u : ZpCube p n,
          ∑ v : ZpCube p n,
            ∑ α : Fin n → ZMod p,
              linFhat f (fun i => c⁻¹ * α i) *
                psi p (linearOf α u) *
                psi p (linearOf α v) * g u * h v) =
        ∑ α : Fin n → ZMod p,
          ∑ u : ZpCube p n,
            ∑ v : ZpCube p n,
              linFhat f (fun i => c⁻¹ * α i) *
                psi p (linearOf α u) *
                psi p (linearOf α v) * g u * h v from by
      rw [show
        (∑ u : ZpCube p n, ∑ v : ZpCube p n, ∑ α : Fin n → ZMod p,
            linFhat f (fun i => c⁻¹ * α i) *
              psi p (linearOf α u) *
              psi p (linearOf α v) * g u * h v) =
        ∑ u : ZpCube p n, ∑ α : Fin n → ZMod p, ∑ v : ZpCube p n,
            linFhat f (fun i => c⁻¹ * α i) *
              psi p (linearOf α u) *
              psi p (linearOf α v) * g u * h v from by
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [Finset.sum_comm]]
      rw [Finset.sum_comm]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α _
    -- For each α, split the (u, v) sum into u-sum · v-sum.
    rw [show
        ∑ u : ZpCube p n, ∑ v : ZpCube p n,
          linFhat f (fun i => c⁻¹ * α i) *
            psi p (linearOf α u) *
            psi p (linearOf α v) * g u * h v =
        linFhat f (fun i => c⁻¹ * α i) *
          ((∑ u : ZpCube p n, g u * psi p (linearOf α u)) *
            (∑ v : ZpCube p n, h v * psi p (linearOf α v))) from by
      rw [Finset.sum_mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v _
      ring]
    -- (1/N²) · linFhat · (sum_u · sum_v) = linFhat · (1/N · sum_u) · (1/N · sum_v)
    ring]
  -- Identify gPHat g α and gPHat h α.
  refine Finset.sum_congr rfl ?_
  intro α _
  rfl

/-- **Z_p three-function bound.**  For `c ≠ 0`, `RespectsExp f`, and
unit-modulus `g, h`:
```
‖(1/N²) · ∑_{u, v} ψ(c · f(u+v)) · g(u) · h(v)‖ ≤ d
```
where `d` bounds `max_α ‖linFhat f α‖`.

Z_p analog of `abs_cube_avg_three_le_of_pm_one`.  Proof: apply
`zp_three_function_expand` and bound the resulting sum via
triangle + `psi_c_f_fhat_norm_le` + `sum_norm_gPHat_mul_hPHat_le_one`. -/
theorem zp_three_function_bound {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {c : ZMod p} (hc : c ≠ 0)
    {d : ℝ} (hd_nn : 0 ≤ d) (hd : ∀ α, ‖linFhat f α‖ ≤ d)
    (g h : ZpCube p n → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) (hh : ∀ v, ‖h v‖ ≤ 1) :
    ‖(1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
      ∑ u : ZpCube p n, ∑ v : ZpCube p n,
        psi p (c * f (fun i => u i + v i)) * g u * h v‖ ≤ d := by
  classical
  rw [zp_three_function_expand hf hc g h]
  -- ‖∑_α linFhat f (c⁻¹·α) · gPHat g α · gPHat h α‖
  --   ≤ ∑_α ‖linFhat f (c⁻¹·α)‖ · ‖gPHat g α‖ · ‖gPHat h α‖
  --   ≤ d · (∑_α ‖gPHat g α‖ · ‖gPHat h α‖) ≤ d.
  refine (norm_sum_le _ _).trans ?_
  have h_summand_bound : ∀ α : Fin n → ZMod p,
      ‖linFhat f (fun i => c⁻¹ * α i) * gPHat g α * gPHat h α‖ ≤
        d * (‖gPHat g α‖ * ‖gPHat h α‖) := by
    intro α
    rw [norm_mul, norm_mul]
    have h_d : ‖linFhat f (fun i => c⁻¹ * α i)‖ ≤ d :=
      psi_c_f_fhat_norm_le hd α
    have h_g_nn : 0 ≤ ‖gPHat g α‖ := norm_nonneg _
    have h_h_nn : 0 ≤ ‖gPHat h α‖ := norm_nonneg _
    have h_gh_nn : 0 ≤ ‖gPHat g α‖ * ‖gPHat h α‖ :=
      mul_nonneg h_g_nn h_h_nn
    calc
      ‖linFhat f (fun i => c⁻¹ * α i)‖ * ‖gPHat g α‖ * ‖gPHat h α‖
          = ‖linFhat f (fun i => c⁻¹ * α i)‖ *
              (‖gPHat g α‖ * ‖gPHat h α‖) := by ring
        _ ≤ d * (‖gPHat g α‖ * ‖gPHat h α‖) :=
            mul_le_mul_of_nonneg_right h_d h_gh_nn
  refine (Finset.sum_le_sum (fun α _ => h_summand_bound α)).trans ?_
  rw [← Finset.mul_sum]
  -- ≤ d · ∑_α ‖gPHat g α‖ · ‖gPHat h α‖ ≤ d · 1 = d.
  have h_sum_le := sum_norm_gPHat_mul_hPHat_le_one g h hg hh
  have h_step : d * ∑ α : Fin n → ZMod p, ‖gPHat g α‖ * ‖gPHat h α‖ ≤ d * 1 :=
    mul_le_mul_of_nonneg_left h_sum_le hd_nn
  linarith

/-! ### The Z_p graph test

The Z_p graph test on a graph `(Fin k, E)` runs an independent BLR-style
character test on each edge.  By the standard product expansion, the
acceptance is bounded by `(1/p)^|E| + d(f)` (Theorem 3.2 Z_p analog),
provided each non-trivial coefficient vector `aVec : ↥E → ZMod p` (i.e.,
not the all-zero vector) satisfies the multi-edge bound
`‖zpKCubeAvg [∏_e ψ(aVec e · h_e(x))]‖ ≤ d(f)` (Lemma 3.1 Z_p analog). -/

/-- The `Z_p`-graph-test acceptance on a graph `(Fin k, E)`:
each edge `(i, j) ∈ E` performs the basic test
`f(x_i) · f(x_j) = f(x_i + x_j)`, accepting iff all edges succeed. -/
def zpGraphTestAcceptance {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) : ℂ :=
  (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
    ∑ x : Fin k → ZpCube p n,
      ∏ e ∈ E,
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p,
            psi p
              (a * (f (x e.1) + f (x e.2) -
                f (fun i => x e.1 i + x e.2 i)))

/-! ### Structural infrastructure for the Z_p analog of Theorem 3.2.

We introduce a `zpKCubeAvg` finite expectation operator, the per-edge
factor `zpEdgeFactor`, and the coefficient-vector integrand
`zpAVecIntegrand` indexed by `aVec : ↥E → ZMod p`.  The main structural
result is the *aVec expansion*

  `zpGraphTestAcceptance E f =
     (1/p)^|E| · ∑_{aVec : ↥E → ZMod p}
       zpKCubeAvg [zpAVecIntegrand E f aVec]`

which reduces bounding the graph-test acceptance to bounding each
per-`aVec` expectation. -/

/-- The Z_p analog of `kCubeAvg`:  finite expectation over `Fin k → ZpCube p n`. -/
noncomputable def zpKCubeAvg {k n : ℕ}
    (g : (Fin k → ZpCube p n) → ℂ) : ℂ :=
  (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
    ∑ x : Fin k → ZpCube p n, g x

/-- `zpKCubeAvg` of a constant. -/
lemma zpKCubeAvg_const {k n : ℕ} (c : ℂ) [NeZero p] :
    zpKCubeAvg (fun _ : Fin k → ZpCube p n => c) = c := by
  unfold zpKCubeAvg
  have hcard_pos : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
  have hcard_ne : (Fintype.card (Fin k → ZpCube p n) : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `zpKCubeAvg` distributes over scalar multiplication on the left. -/
lemma zpKCubeAvg_const_mul {k n : ℕ} (c : ℂ)
    (g : (Fin k → ZpCube p n) → ℂ) :
    zpKCubeAvg (fun x => c * g x) = c * zpKCubeAvg g := by
  unfold zpKCubeAvg
  rw [← Finset.mul_sum]
  ring

/-- The integrand `∏_{e ∈ E} ψ(aVec e · h_e(x))` for a coefficient vector
`aVec : ↥E → ZMod p`. -/
noncomputable def zpAVecIntegrand {k n : ℕ}
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) (x : Fin k → ZpCube p n) : ℂ :=
  ∏ e ∈ E.attach,
    psi p
      (aVec e *
        (f (x e.val.1) + f (x e.val.2) -
          f (fun i => x e.val.1 i + x e.val.2 i)))

/-- Pointwise expansion of the per-edge factor product as a sum over
coefficient vectors `aVec : ↥E → ZMod p`.  This is the combinatorial
identity behind the Z_p Theorem 3.2 expansion. -/
lemma prod_zpEdgeFactor_pointwise_expand {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (x : Fin k → ZpCube p n) :
    (∏ e ∈ E,
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p,
            psi p
              (a * (f (x e.1) + f (x e.2) -
                f (fun i => x e.1 i + x e.2 i)))) =
      (1 / (Fintype.card (ZMod p) : ℂ)) ^ E.card *
        ∑ aVec : ↥E → ZMod p, zpAVecIntegrand E f aVec x := by
  classical
  -- Step 1: factor out the (1/p) constants.
  rw [show (∏ e ∈ E,
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p,
            psi p
              (a * (f (x e.1) + f (x e.2) -
                f (fun i => x e.1 i + x e.2 i)))) =
      (∏ _e ∈ E, (1 / (Fintype.card (ZMod p) : ℂ))) *
        (∏ e ∈ E,
          ∑ a : ZMod p,
            psi p
              (a * (f (x e.1) + f (x e.2) -
                f (fun i => x e.1 i + x e.2 i)))) from
    Finset.prod_mul_distrib]
  rw [Finset.prod_const]
  -- Step 2: convert ∏ over E to ∏ over E.attach (= ∏ univ over ↥E).
  rw [show (∏ e ∈ E,
        ∑ a : ZMod p,
          psi p
            (a * (f (x e.1) + f (x e.2) -
              f (fun i => x e.1 i + x e.2 i)))) =
      (∏ e ∈ E.attach,
        ∑ a : ZMod p,
          psi p
            (a * (f (x e.val.1) + f (x e.val.2) -
              f (fun i => x e.val.1 i + x e.val.2 i)))) from by
    rw [← Finset.prod_attach E
        (fun e => ∑ a : ZMod p,
          psi p
            (a * (f (x e.1) + f (x e.2) -
              f (fun i => x e.1 i + x e.2 i))))]]
  -- Step 3: apply Finset.prod_univ_sum with E.attach = (univ : Finset ↥E).
  rw [show E.attach = (Finset.univ : Finset ↥E) from rfl]
  rw [Finset.prod_univ_sum
        (fun (_ : ↥E) => (Finset.univ : Finset (ZMod p)))
        (fun (e : ↥E) (a : ZMod p) =>
          psi p
            (a *
              (f (x e.val.1) + f (x e.val.2) -
                f (fun i => x e.val.1 i + x e.val.2 i))))]
  -- The piFinset over (↥E → ZMod p) is `Finset.univ`.
  rw [show (Fintype.piFinset
            (fun (_ : ↥E) => (Finset.univ : Finset (ZMod p)))) =
        (Finset.univ : Finset (↥E → ZMod p)) from by
    ext aVec
    simp]
  unfold zpAVecIntegrand
  rfl

/-- The aVec expansion: graph-test acceptance equals
`(1/p)^|E| · ∑_aVec zpKCubeAvg [zpAVecIntegrand]`. -/
lemma zpGraphTestAcceptance_eq_aVec_sum {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p) :
    zpGraphTestAcceptance E f =
      (1 / (Fintype.card (ZMod p) : ℂ)) ^ E.card *
        ∑ aVec : ↥E → ZMod p,
          zpKCubeAvg (zpAVecIntegrand E f aVec) := by
  classical
  unfold zpGraphTestAcceptance zpKCubeAvg
  -- Substitute the pointwise expansion of the edge-factor product.
  rw [show (fun x : Fin k → ZpCube p n =>
        ∏ e ∈ E,
          (1 / (Fintype.card (ZMod p) : ℂ)) *
            ∑ a : ZMod p,
              psi p
                (a * (f (x e.1) + f (x e.2) -
                  f (fun i => x e.1 i + x e.2 i)))) =
      (fun x =>
        (1 / (Fintype.card (ZMod p) : ℂ)) ^ E.card *
          ∑ aVec : ↥E → ZMod p, zpAVecIntegrand E f aVec x) from by
    funext x
    exact prod_zpEdgeFactor_pointwise_expand E f x]
  -- (1/N) * ∑ x, ((1/p)^|E| * ∑ aVec, F) = (1/p)^|E| * ∑ aVec, (1/N) * ∑ x, F.
  rw [← Finset.mul_sum]           -- pull (1/p)^|E| out of ∑ x
  rw [mul_left_comm]              -- (1/N) * (c * X) → c * ((1/N) * X)
  congr 1
  rw [Finset.sum_comm]            -- swap ∑ x and ∑ aVec
  rw [Finset.mul_sum]             -- push (1/N) into ∑ aVec

/-- When `aVec = 0`, the integrand is identically 1. -/
lemma zpKCubeAvg_zpAVecIntegrand_zero {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p) :
    zpKCubeAvg (zpAVecIntegrand E f (0 : ↥E → ZMod p)) = 1 := by
  classical
  unfold zpAVecIntegrand
  have h_integrand_one :
      (fun x : Fin k → ZpCube p n =>
        ∏ e ∈ E.attach,
          psi p
            ((0 : ↥E → ZMod p) e *
              (f (x e.val.1) + f (x e.val.2) -
                f (fun i => x e.val.1 i + x e.val.2 i)))) =
      (fun _ : Fin k → ZpCube p n => (1 : ℂ)) := by
    funext x
    refine Finset.prod_eq_one ?_
    intro e _
    show psi p ((0 : ↥E → ZMod p) e * _) = 1
    rw [show ((0 : ↥E → ZMod p) e : ZMod p) = 0 from rfl]
    rw [zero_mul, AddChar.map_zero_eq_one]
  rw [h_integrand_one]
  exact zpKCubeAvg_const (p := p) 1

/-- The integrand `∏_e ψ(aVec e · h_e(x))` has unit-modulus pointwise. -/
lemma norm_zpAVecIntegrand_le_one {k n : ℕ}
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) (x : Fin k → ZpCube p n) :
    ‖zpAVecIntegrand E f aVec x‖ ≤ 1 := by
  classical
  unfold zpAVecIntegrand
  rw [norm_prod]
  refine Finset.prod_le_one₀ ?_ ?_
  · intro e _; exact norm_nonneg _
  · intro e _; exact (AddChar.norm_apply (psi p) _).le

/-- The Z_p analog of `‖kCubeAvg [∏_e t_e]‖ ≤ 1`. -/
lemma norm_zpKCubeAvg_zpAVecIntegrand_le_one {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) :
    ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ 1 := by
  classical
  unfold zpKCubeAvg
  rw [norm_mul]
  have hcard_pos : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
  have hcard_real_pos : (0 : ℝ) < (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    exact_mod_cast hcard_pos
  have h_norm_inv :
      ‖(1 / (Fintype.card (Fin k → ZpCube p n) : ℂ))‖ =
        1 / ((Fintype.card (Fin k → ZpCube p n) : ℝ)) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h_norm_inv]
  have h_sum_norm :
      ‖∑ x : Fin k → ZpCube p n, zpAVecIntegrand E f aVec x‖ ≤
        ((Fintype.card (Fin k → ZpCube p n) : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ x : Fin k → ZpCube p n, ‖zpAVecIntegrand E f aVec x‖
          ≤ ∑ _x : Fin k → ZpCube p n, (1 : ℝ) :=
            Finset.sum_le_sum
              (fun x _ => norm_zpAVecIntegrand_le_one E f aVec x)
      _ = (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  calc
    1 / ((Fintype.card (Fin k → ZpCube p n) : ℝ)) *
        ‖∑ x : Fin k → ZpCube p n, zpAVecIntegrand E f aVec x‖
        ≤ 1 / ((Fintype.card (Fin k → ZpCube p n) : ℝ)) *
            ((Fintype.card (Fin k → ZpCube p n) : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_norm (by positivity)
    _ = 1 := by field_simp

/-! ### Abstract Z_p Theorem 3.2

Given a per-`aVec` bound (Lemma 3.1 hypothesis), the Z_p graph-test
acceptance is bounded by `(1/p)^|E| + d(f)`. -/

theorem zpGraphTestAcceptance_le_of_aVec_bound {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p) {d : ℝ}
    (hd_nn : 0 ≤ d)
    (h_aVec : ∀ aVec : ↥E → ZMod p, aVec ≠ 0 →
        ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d) :
    ‖zpGraphTestAcceptance E f‖ ≤ (1 / (p : ℝ)) ^ E.card + d := by
  classical
  have hp_pos : 0 < p := Nat.pos_of_neZero p
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_ne : ((p : ℂ)) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hp_card_ne : ((Fintype.card (ZMod p) : ℂ)) ≠ 0 := by
    rw [ZMod.card]; exact hp_ne
  -- Step 1: expand via the aVec sum.
  rw [zpGraphTestAcceptance_eq_aVec_sum E f]
  -- Step 2: peel the aVec = 0 term out of the sum.
  have h_zero_mem : (0 : ↥E → ZMod p) ∈ (Finset.univ : Finset (↥E → ZMod p)) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase (Finset.univ : Finset (↥E → ZMod p))
      (fun aVec => zpKCubeAvg (zpAVecIntegrand E f aVec)) h_zero_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [zpKCubeAvg_zpAVecIntegrand_zero E f]
  -- Step 3: triangle inequality on (1/p)^|E| · (1 + ∑_{aVec ≠ 0} ...).
  rw [norm_mul]
  have h_norm_pow :
      ‖((1 : ℂ) / (Fintype.card (ZMod p) : ℂ)) ^ E.card‖ =
        (1 / (p : ℝ)) ^ E.card := by
    rw [norm_pow, norm_div, norm_one, Complex.norm_natCast, ZMod.card]
  rw [h_norm_pow]
  -- Step 4: bound the (1 + ∑_{aVec ≠ 0}) part.
  have h_card_sdiff_real :
      (((Finset.univ : Finset (↥E → ZMod p)) \
        {(0 : ↥E → ZMod p)}).card : ℝ) =
        ((p : ℝ) ^ E.card - 1) := by
    have h_card_univ :
        (Finset.univ : Finset (↥E → ZMod p)).card = p ^ E.card := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have h_card_sdiff_nat :
        ((Finset.univ : Finset (↥E → ZMod p)) \ {(0 : ↥E → ZMod p)}).card =
          (Finset.univ : Finset (↥E → ZMod p)).card - 1 := by
      rw [Finset.card_univ_sdiff, Finset.card_singleton, Finset.card_univ]
    have hp_pow_pos : 1 ≤ p ^ E.card := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ hp_pos.ne')
    rw [h_card_sdiff_nat, h_card_univ, Nat.cast_sub hp_pow_pos]
    push_cast
    ring
  have h_sum_norm :
      ‖∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
          {(0 : ↥E → ZMod p)}),
          zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤
        ((p : ℝ) ^ E.card - 1) * d := by
    refine (norm_sum_le _ _).trans ?_
    have h_bound : ∀ aVec ∈
        ((Finset.univ : Finset (↥E → ZMod p)) \ {(0 : ↥E → ZMod p)}),
        ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d := by
      intro aVec hMem
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hMem
      exact h_aVec aVec hMem.2
    refine (Finset.sum_le_sum h_bound).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, h_card_sdiff_real]
  have h_one_plus_sum :
      ‖(1 : ℂ) +
          ∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
            {(0 : ↥E → ZMod p)}),
            zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤
        1 + ((p : ℝ) ^ E.card - 1) * d := by
    have h_tri := norm_add_le (1 : ℂ)
      (∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
        {(0 : ↥E → ZMod p)}),
        zpKCubeAvg (zpAVecIntegrand E f aVec))
    rw [norm_one] at h_tri
    linarith
  refine (mul_le_mul_of_nonneg_left h_one_plus_sum (by positivity)).trans ?_
  -- Step 5: (1/p)^|E| · (1 + (p^|E| - 1) · d) = (1/p)^|E| + (1 - (1/p)^|E|) · d ≤ (1/p)^|E| + d.
  have h_pow_nn : 0 ≤ (1 / (p : ℝ)) ^ E.card := by positivity
  have h_pow_le_one : (1 / (p : ℝ)) ^ E.card ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hp_real_pos]
    have : (1 : ℝ) ≤ (p : ℝ) := by
      have := Nat.Prime.one_lt (Fact.out : Nat.Prime p); exact_mod_cast this.le
    linarith
  have h_pow_inv :
      (1 / (p : ℝ)) ^ E.card * ((p : ℝ) ^ E.card - 1) =
        1 - (1 / (p : ℝ)) ^ E.card := by
    have h_mul_pow :
        (1 / (p : ℝ)) ^ E.card * ((p : ℝ)) ^ E.card = 1 := by
      rw [← mul_pow]
      rw [show (1 / (p : ℝ)) * ((p : ℝ)) = 1 from by
        field_simp]
      rw [one_pow]
    linarith [h_mul_pow]
  calc
    (1 / (p : ℝ)) ^ E.card * (1 + ((p : ℝ) ^ E.card - 1) * d)
        = (1 / (p : ℝ)) ^ E.card +
            (1 / (p : ℝ)) ^ E.card * (((p : ℝ) ^ E.card - 1) * d) := by ring
    _ = (1 / (p : ℝ)) ^ E.card +
            (1 - (1 / (p : ℝ)) ^ E.card) * d := by
          rw [← mul_assoc, h_pow_inv]
    _ ≤ (1 / (p : ℝ)) ^ E.card + 1 * d := by
          have h_factor_le : (1 - (1 / (p : ℝ)) ^ E.card) ≤ 1 := by linarith
          have h_factor_nn : 0 ≤ (1 - (1 / (p : ℝ)) ^ E.card) := by linarith
          nlinarith
    _ = (1 / (p : ℝ)) ^ E.card + d := by ring


/-! ### Z_p Fubini machinery: splitting `zpKCubeAvg` at one or two indices

The Boolean `kCubeAvg_split_at_index` and `kCubeAvg_split_at_two_indices`
are mirrored here, replacing `Boolean.Cube.avg` (single-variable real Boolean
cube average) with `zpCubeAvg` (single-variable complex Z_p cube average). -/

/-- Single-variable expectation over `ZpCube p n`. -/
noncomputable def zpCubeAvg {n : ℕ} (g : ZpCube p n → ℂ) : ℂ :=
  (1 / (Fintype.card (ZpCube p n) : ℂ)) * ∑ x : ZpCube p n, g x

/-- `zpCubeAvg` of a constant is the constant. -/
lemma zpCubeAvg_const {n : ℕ} (c : ℂ) [NeZero p] :
    zpCubeAvg (fun _ : ZpCube p n => c) = c := by
  unfold zpCubeAvg
  have hcard_pos : 0 < Fintype.card (ZpCube p n) := Fintype.card_pos
  have hcard_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `zpCubeAvg` distributes over scalar multiplication. -/
lemma zpCubeAvg_const_mul {n : ℕ} (c : ℂ) (g : ZpCube p n → ℂ) :
    zpCubeAvg (fun x => c * g x) = c * zpCubeAvg g := by
  unfold zpCubeAvg
  rw [← Finset.mul_sum]
  ring

/-- **Single-variable split for `zpKCubeAvg`.**  Averaging over a fresh
sample `u` (replacing position `i`) commutes with the multi-variable
expectation.  Z_p analog of `kCubeAvg_split_at_index`. -/
theorem zpKCubeAvg_split_at_index {k n : ℕ} (i : Fin k)
    (F : (Fin k → ZpCube p n) → ℂ) :
    zpCubeAvg (fun u : ZpCube p n =>
      zpKCubeAvg (fun x : Fin k → ZpCube p n => F (Function.update x i u))) =
      zpKCubeAvg F := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card (ZpCube p n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ZpCube p n))
  have hΩ_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p n) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hX_pos : (0 : ℝ) < (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → ZpCube p n))
  have hX_ne : (Fintype.card (Fin k → ZpCube p n) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
    exact_mod_cast h.ne'
  -- Bijection: (y, b) ↦ (y i, update y i b).
  let e : (Fin k → ZpCube p n) × ZpCube p n ≃
      ZpCube p n × (Fin k → ZpCube p n) :=
  { toFun := fun pr => (pr.1 i, Function.update pr.1 i pr.2)
    invFun := fun pr => (Function.update pr.2 i pr.1, pr.2 i)
    left_inv := by
      rintro ⟨y, b⟩
      refine Prod.ext ?_ ?_
      · change Function.update (Function.update y i b) i (y i) = y
        rw [Function.update_idem, Function.update_eq_self]
      · change (Function.update y i b) i = b
        exact Function.update_self i b y
    right_inv := by
      rintro ⟨u, x⟩
      refine Prod.ext ?_ ?_
      · change (Function.update x i u) i = u
        exact Function.update_self i u x
      · change Function.update (Function.update x i u) i (x i) = x
        rw [Function.update_idem, Function.update_eq_self] }
  have hkey :
      ∑ u : ZpCube p n, ∑ x : Fin k → ZpCube p n, F (Function.update x i u) =
        Fintype.card (ZpCube p n) • (∑ y : Fin k → ZpCube p n, F y) := by
    rw [Finset.sum_comm]
    rw [show (∑ x : Fin k → ZpCube p n, ∑ u : ZpCube p n,
              F (Function.update x i u)) =
            ∑ pr : (Fin k → ZpCube p n) × ZpCube p n,
              F (Function.update pr.1 i pr.2) from
      (Fintype.sum_prod_type' (fun x u => F (Function.update x i u))).symm]
    have hreindex :
        (∑ pr : (Fin k → ZpCube p n) × ZpCube p n,
            F (Function.update pr.1 i pr.2)) =
          (∑ q : ZpCube p n × (Fin k → ZpCube p n), F q.2) := by
      apply Finset.sum_bij (fun pr _ => e pr)
      · intro pr _; exact Finset.mem_univ _
      · intro pr _ pr' _ h; exact e.injective h
      · intro q _
        exact ⟨e.symm q, Finset.mem_univ _, e.apply_symm_apply q⟩
      · intro pr _
        show F (Function.update pr.1 i pr.2) = F (e pr).2
        rfl
    rw [hreindex]
    rw [show (∑ q : ZpCube p n × (Fin k → ZpCube p n), F q.2) =
            ∑ u : ZpCube p n, ∑ y : Fin k → ZpCube p n, F y from
      Fintype.sum_prod_type (fun q : ZpCube p n × (Fin k → ZpCube p n) => F q.2)]
    rw [Finset.sum_const, Finset.card_univ]
  unfold zpKCubeAvg zpCubeAvg
  have h_lhs_eq :
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        (∑ u : ZpCube p n,
          (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
            ∑ x : Fin k → ZpCube p n, F (Function.update x i u)) =
      (1 / ((Fintype.card (ZpCube p n) : ℂ) *
        (Fintype.card (Fin k → ZpCube p n) : ℂ))) *
        ∑ u : ZpCube p n,
          ∑ x : Fin k → ZpCube p n, F (Function.update x i u) := by
    rw [show (∑ u : ZpCube p n,
          (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
            ∑ x : Fin k → ZpCube p n, F (Function.update x i u)) =
        (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
          ∑ u : ZpCube p n,
            ∑ x : Fin k → ZpCube p n, F (Function.update x i u) from by
      rw [Finset.mul_sum]]
    ring
  rw [h_lhs_eq, hkey, nsmul_eq_mul]
  field_simp

/-- **Two-variable Fubini split for `zpKCubeAvg`.**  For distinct indices
`i ≠ j`, the multi-variable expectation factors through a double average
over fresh samples `u` (replacing position `i`) and `v` (replacing
position `j`).  Z_p analog of `kCubeAvg_split_at_two_indices`. -/
theorem zpKCubeAvg_split_at_two_indices {k n : ℕ} {i j : Fin k} (hij : i ≠ j)
    (F : (Fin k → ZpCube p n) → ℂ) :
    zpCubeAvg (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun x : Fin k → ZpCube p n =>
          F (Function.update (Function.update x i u) j v)))) =
      zpKCubeAvg F := by
  classical
  rw [← zpKCubeAvg_split_at_index i F]
  apply congrArg
  funext u
  rw [← zpKCubeAvg_split_at_index j
      (fun y : Fin k → ZpCube p n => F (Function.update y i u))]
  apply congrArg
  funext v
  apply congrArg
  funext x
  exact congrArg F (Function.update_comm hij u v x)

/-- **Commutation of `zpCubeAvg` with `zpKCubeAvg`.**  Z_p analog of
`cube_avg_kCubeAvg_comm`. -/
theorem zpCubeAvg_zpKCubeAvg_comm {k n : ℕ}
    (F : ZpCube p n → (Fin k → ZpCube p n) → ℂ) :
    zpCubeAvg (fun u : ZpCube p n =>
      zpKCubeAvg (fun y : Fin k → ZpCube p n => F u y)) =
      zpKCubeAvg (fun y : Fin k → ZpCube p n =>
        zpCubeAvg (fun u : ZpCube p n => F u y)) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hΩ_ne : (Fintype.card (ZpCube p n) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p n) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hX_ne : (Fintype.card (Fin k → ZpCube p n) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
    exact_mod_cast h.ne'
  unfold zpKCubeAvg zpCubeAvg
  -- Both sides expand to (1/(N · N_k)) · ∑_x ∑_y F x y (after Finset.sum_comm).
  have h_lhs :
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ u : ZpCube p n,
          (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
            ∑ y : Fin k → ZpCube p n, F u y =
      (1 / ((Fintype.card (ZpCube p n) : ℂ) *
        (Fintype.card (Fin k → ZpCube p n) : ℂ))) *
        ∑ u : ZpCube p n, ∑ y : Fin k → ZpCube p n, F u y := by
    rw [show (∑ u : ZpCube p n,
          (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
            ∑ y : Fin k → ZpCube p n, F u y) =
        (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
          ∑ u : ZpCube p n, ∑ y : Fin k → ZpCube p n, F u y from by
      rw [Finset.mul_sum]]
    ring
  have h_rhs :
      (1 / (Fintype.card (Fin k → ZpCube p n) : ℂ)) *
        ∑ y : Fin k → ZpCube p n,
          (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ u : ZpCube p n, F u y =
      (1 / ((Fintype.card (ZpCube p n) : ℂ) *
        (Fintype.card (Fin k → ZpCube p n) : ℂ))) *
        ∑ u : ZpCube p n, ∑ y : Fin k → ZpCube p n, F u y := by
    rw [show (∑ y : Fin k → ZpCube p n,
          (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ u : ZpCube p n, F u y) =
        (1 / (Fintype.card (ZpCube p n) : ℂ)) *
          ∑ y : Fin k → ZpCube p n,
            ∑ u : ZpCube p n, F u y from by
      rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    ring
  rw [h_lhs, h_rhs]

/-! ### Generic factored multi-variable bound (Z_p analog of
`abs_kCubeAvg_le_of_factor`).

If an integrand `T : (Fin k → ZpCube p n) → ℂ` factors at the special
edge `(i₀, j₀)` as
```
T (update (update y i₀ u) j₀ v) = ψ(c · f(u + v)) · g(y, u) · h(y, v) · K(y)
```
with `g, h, K` of unit modulus and `c ≠ 0`, then by Fubini + the
Z_p three-function bound, `‖zpKCubeAvg T‖ ≤ d`.

The Z_p Lemma 3.1 follows by exhibiting a factorization of the BLR
integrand `∏_e ψ(aVec e · h_e(x))` in this shape, proved below by
`zp_blr_prod_factorize` and used in
`zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp`. -/

/-- **Z_p factored multi-variable Fourier bound** (Z_p analog of
`abs_kCubeAvg_le_of_factor`).  For `c ≠ 0` and `RespectsExp f` with
bounded Fourier coefficients, any integrand `T` admitting the
`ψ(c · f(u+v)) · g · h · K` factorization at `(i₀, j₀)` satisfies
`‖zpKCubeAvg T‖ ≤ d`. -/
theorem zp_norm_zpKCubeAvg_le_of_factor {k n : ℕ} [NeZero p]
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    {f : ZpCube p n → ZMod p} (hf : RespectsExp f)
    {d : ℝ} (hd_nn : 0 ≤ d) (hd : ∀ α, ‖linFhat f α‖ ≤ d)
    {c : ZMod p} (hc : c ≠ 0)
    (g h : (Fin k → ZpCube p n) → ZpCube p n → ℂ)
    (K : (Fin k → ZpCube p n) → ℂ)
    (T : (Fin k → ZpCube p n) → ℂ)
    (hg : ∀ y u, ‖g y u‖ ≤ 1)
    (hh : ∀ y v, ‖h y v‖ ≤ 1)
    (hK : ∀ y, ‖K y‖ ≤ 1)
    (h_factor : ∀ y u v,
      T (Function.update (Function.update y i₀ u) j₀ v) =
        psi p (c * f (fun i => u i + v i)) * g y u * h y v * K y) :
    ‖zpKCubeAvg T‖ ≤ d := by
  classical
  have : NeZero p := ‹_›
  -- Step 1: split kCubeAvg at (i₀, j₀).
  rw [← zpKCubeAvg_split_at_two_indices hij T]
  -- Step 2: use h_factor pointwise to rewrite the integrand.
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          T (Function.update (Function.update y i₀ u) j₀ v)))) =
    (fun u =>
      zpCubeAvg (fun v =>
        zpKCubeAvg (fun y =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) from by
    funext u
    apply congrArg
    funext v
    apply congrArg
    funext y
    exact h_factor y u v]
  -- Step 3: commute the integrations to put zpKCubeAvg outside.
  -- zpCubeAvg u (zpCubeAvg v (zpKCubeAvg y, H(u, v, y)))
  --   = zpKCubeAvg y, zpCubeAvg u (zpCubeAvg v, H(u, v, y))
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) =
    (fun u =>
      zpKCubeAvg (fun y =>
        zpCubeAvg (fun v =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) from by
    funext u
    rw [zpCubeAvg_zpKCubeAvg_comm
      (fun v y => psi p (c * f (fun i => u i + v i)) *
        g y u * h y v * K y)]]
  rw [zpCubeAvg_zpKCubeAvg_comm
    (fun u y => zpCubeAvg (fun v =>
      psi p (c * f (fun i => u i + v i)) *
        g y u * h y v * K y))]
  -- Step 4: pointwise bound on the inner expectation.
  -- For each fixed y, the inner expectation is at most d (via 3-function bound).
  unfold zpKCubeAvg
  rw [norm_mul]
  have hcard_pos : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
  have hcard_real_pos : (0 : ℝ) < (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    exact_mod_cast hcard_pos
  have h_norm_inv :
      ‖(1 / (Fintype.card (Fin k → ZpCube p n) : ℂ))‖ =
        1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h_norm_inv]
  -- Inner: ‖∑_y zpCubeAvg u (zpCubeAvg v, ...)‖ ≤ ∑_y ‖inner(y)‖.
  have h_inner_le : ∀ y : Fin k → ZpCube p n,
      ‖zpCubeAvg (fun u : ZpCube p n =>
        zpCubeAvg (fun v : ZpCube p n =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))‖ ≤ d := by
    intro y
    -- Pull K(y) outside.
    rw [show (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y)) =
        (fun u =>
          K y *
            zpCubeAvg (fun v =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v)) from by
      funext u
      rw [show (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y) =
          (fun v => K y *
            (psi p (c * f (fun i => u i + v i)) *
              g y u * h y v)) from by
        funext v; ring]
      rw [zpCubeAvg_const_mul]]
    rw [zpCubeAvg_const_mul]
    rw [norm_mul]
    -- ‖K y‖ ≤ 1, then ‖inner‖ ≤ d via 3-function bound.
    have h_K_y : ‖K y‖ ≤ 1 := hK y
    have h_inner :
        ‖zpCubeAvg (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v))‖ ≤ d := by
      -- Rewrite zpCubeAvg of zpCubeAvg as (1/N²) ∑_u ∑_v.
      unfold zpCubeAvg
      rw [show (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ u : ZpCube p n,
              (1 / (Fintype.card (ZpCube p n) : ℂ)) *
                ∑ v : ZpCube p n,
                  psi p (c * f (fun i => u i + v i)) *
                    g y u * h y v =
          (1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
            ∑ u : ZpCube p n, ∑ v : ZpCube p n,
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v from by
        rw [show (∑ u : ZpCube p n,
              (1 / (Fintype.card (ZpCube p n) : ℂ)) *
                ∑ v : ZpCube p n,
                  psi p (c * f (fun i => u i + v i)) *
                    g y u * h y v) =
            (1 / (Fintype.card (ZpCube p n) : ℂ)) *
              ∑ u : ZpCube p n, ∑ v : ZpCube p n,
                psi p (c * f (fun i => u i + v i)) *
                  g y u * h y v from by
          rw [Finset.mul_sum]]
        ring]
      exact zp_three_function_bound hf hc hd_nn hd
        (g y) (h y) (hg y) (hh y)
    nlinarith [norm_nonneg (zpCubeAvg (fun u =>
      zpCubeAvg (fun v : ZpCube p n =>
        psi p (c * f (fun i => u i + v i)) *
          g y u * h y v)))]
  -- Outer: ‖(1/N^k) ∑_y inner(y)‖ ≤ (1/N^k) ∑_y ‖inner(y)‖ ≤ (1/N^k) · N^k · d = d.
  have h_sum_le :
      ‖∑ y : Fin k → ZpCube p n,
        zpCubeAvg (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y))‖ ≤
        ((Fintype.card (Fin k → ZpCube p n) : ℝ)) * d := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ y : Fin k → ZpCube p n,
          ‖zpCubeAvg (fun u : ZpCube p n =>
            zpCubeAvg (fun v : ZpCube p n =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v * K y))‖
          ≤ ∑ _y : Fin k → ZpCube p n, d :=
            Finset.sum_le_sum (fun y _ => h_inner_le y)
      _ = (Fintype.card (Fin k → ZpCube p n) : ℝ) * d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_outer_le :
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ‖∑ y : Fin k → ZpCube p n,
          zpCubeAvg (fun u : ZpCube p n =>
            zpCubeAvg (fun v : ZpCube p n =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v * K y))‖ ≤
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ((Fintype.card (Fin k → ZpCube p n) : ℝ) * d) :=
    mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  have h_simp :
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ((Fintype.card (Fin k → ZpCube p n) : ℝ) * d) = d := by
    field_simp
  linarith

/-! ### Multi-edge Z_p Lemma 3.1 (Lemma 3.1 Z_p analog)

The Z_p analog of `abs_kCubeAvg_blr_prod_le_of_pm_one` (Boolean Lemma 3.1):
for any non-trivial coefficient vector `aVec` on a non-empty edge set `S`
with at least one "good" edge (no self-loop, no antisymmetric partner),
the multi-edge integrand expectation has norm at most `d`.

The full proof mirrors the Boolean chain
(`blrG`/`blrH`/`blrK` factorization → `abs_kCubeAvg_le_of_factor` →
Cauchy–Schwarz on the 3-function-with-K integrand) using
`ψ`-characters in place of `±1` multiplication. The factor decomposition
and its application to the multi-edge bound are proved below. -/

/-! ### BLR factor decomposition for Z_p

We define `zpBlrG, zpBlrH, zpBlrK`: the partition of the per-edge
`ψ(aVec e · h_e(x))` factors into "touches `i₀` only", "touches `j₀`
only", and "touches neither" groups.  Under antisymmetry + no-self-loop,
the "touches both" partition reduces to `{(i₀, j₀)}` (the picked edge).
-/

/-- Z_p analog of `blrG`:  the product over edges in `S \ {(i₀, j₀)}`
that touch `i₀` (and, under antisymmetry + no-self-loop, automatically
not `j₀`), of the BLR `ψ`-factor, times the leftover `ψ(a · f(u))` from
the special edge.  Evaluated at `y` with position `i₀` overridden to `u`. -/
noncomputable def zpBlrG {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (a : ZMod p)
    (y : Fin k → ZpCube p n) (u : ZpCube p n) : ℂ :=
  psi p (a * f u) *
    ∏ e ∈ (E.attach.erase e₀).filter
        (fun e => e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1),
      psi p
        (aVec e *
          (f ((Function.update y e₀.val.1 u) e.val.1) +
            f ((Function.update y e₀.val.1 u) e.val.2) -
            f (fun i =>
              (Function.update y e₀.val.1 u) e.val.1 i +
              (Function.update y e₀.val.1 u) e.val.2 i)))

/-- Z_p analog of `blrH`:  the product over edges in `S \ {(i₀, j₀)}`
that touch `j₀` but NOT `i₀`, times the leftover `ψ(a · f(v))` from
the special edge. -/
noncomputable def zpBlrH {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (a : ZMod p)
    (y : Fin k → ZpCube p n) (v : ZpCube p n) : ℂ :=
  psi p (a * f v) *
    ∏ e ∈ (E.attach.erase e₀).filter
        (fun e => ¬(e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1) ∧
                   (e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2)),
      psi p
        (aVec e *
          (f ((Function.update y e₀.val.2 v) e.val.1) +
            f ((Function.update y e₀.val.2 v) e.val.2) -
            f (fun i =>
              (Function.update y e₀.val.2 v) e.val.1 i +
              (Function.update y e₀.val.2 v) e.val.2 i)))

/-- Z_p analog of `blrK`:  the product over edges in `S \ {(i₀, j₀)}`
touching neither `i₀` nor `j₀`. -/
noncomputable def zpBlrK {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (y : Fin k → ZpCube p n) : ℂ :=
  ∏ e ∈ (E.attach.erase e₀).filter
      (fun e => ¬(e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1) ∧
                 ¬(e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2)),
    psi p
      (aVec e *
        (f (y e.val.1) + f (y e.val.2) -
          f (fun i => y e.val.1 i + y e.val.2 i)))

/-- Each Z_p BLR `ψ`-factor has unit modulus. -/
lemma norm_zpBlrG_le_one {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (a : ZMod p)
    (y : Fin k → ZpCube p n) (u : ZpCube p n) :
    ‖zpBlrG E f aVec e₀ a y u‖ ≤ 1 := by
  classical
  unfold zpBlrG
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · exact (AddChar.norm_apply (psi p) _).le
  · rw [norm_prod]
    refine Finset.prod_le_one₀ ?_ ?_
    · intros _ _; exact norm_nonneg _
    · intros _ _; exact (AddChar.norm_apply (psi p) _).le

/-- Each Z_p BLR `ψ`-factor has unit modulus (for `zpBlrH`). -/
lemma norm_zpBlrH_le_one {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (a : ZMod p)
    (y : Fin k → ZpCube p n) (v : ZpCube p n) :
    ‖zpBlrH E f aVec e₀ a y v‖ ≤ 1 := by
  classical
  unfold zpBlrH
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · exact (AddChar.norm_apply (psi p) _).le
  · rw [norm_prod]
    refine Finset.prod_le_one₀ ?_ ?_
    · intros _ _; exact norm_nonneg _
    · intros _ _; exact (AddChar.norm_apply (psi p) _).le

/-- Each Z_p BLR `ψ`-factor has unit modulus (for `zpBlrK`). -/
lemma norm_zpBlrK_le_one {k n : ℕ} (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (y : Fin k → ZpCube p n) :
    ‖zpBlrK E f aVec e₀ y‖ ≤ 1 := by
  classical
  unfold zpBlrK
  rw [norm_prod]
  refine Finset.prod_le_one₀ ?_ ?_
  · intros _ _; exact norm_nonneg _
  · intros _ _; exact (AddChar.norm_apply (psi p) _).le

/-- The special-edge factor evaluation:  at `x = update (update y i₀ u) j₀ v`
with `i₀ ≠ j₀`, the ψ-factor `ψ(a · h_{(i₀, j₀)}(x))` decomposes as
`ψ(a · f(u)) · ψ(a · f(v)) · ψ(-a · f(u + v))`. -/
lemma zp_blr_special_eval {n : ℕ} {k : ℕ}
    (f : ZpCube p n → ZMod p) (y : Fin k → ZpCube p n)
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (a : ZMod p) (u v : ZpCube p n) :
    psi p
      (a *
        (f ((Function.update (Function.update y i₀ u) j₀ v) i₀) +
          f ((Function.update (Function.update y i₀ u) j₀ v) j₀) -
          f (fun i =>
            (Function.update (Function.update y i₀ u) j₀ v) i₀ i +
            (Function.update (Function.update y i₀ u) j₀ v) j₀ i))) =
      psi p (a * f u) * psi p (a * f v) * psi p (-a * f (fun i => u i + v i)) := by
  have h_i₀ : (Function.update (Function.update y i₀ u) j₀ v) i₀ = u := by
    rw [Function.update_of_ne hij]
    exact Function.update_self i₀ u y
  have h_j₀ : (Function.update (Function.update y i₀ u) j₀ v) j₀ = v :=
    Function.update_self j₀ v (Function.update y i₀ u)
  rw [h_i₀, h_j₀]
  rw [show a * (f u + f v - f (fun i => u i + v i)) =
        a * f u + a * f v + -a * f (fun i => u i + v i) by ring]
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

/-- Edge factor doesn't depend on the `j₀`-update when the edge doesn't touch `j₀`. -/
lemma zp_blr_factor_drop_j {n : ℕ} {k : ℕ}
    (f : ZpCube p n → ZMod p)
    (y : Fin k → ZpCube p n) (i₀ j₀ : Fin k) (u v : ZpCube p n)
    (e : Fin k × Fin k) (he : ¬(e.1 = j₀ ∨ e.2 = j₀)) (c : ZMod p) :
    psi p
      (c *
        (f ((Function.update (Function.update y i₀ u) j₀ v) e.1) +
          f ((Function.update (Function.update y i₀ u) j₀ v) e.2) -
          f (fun i =>
            (Function.update (Function.update y i₀ u) j₀ v) e.1 i +
            (Function.update (Function.update y i₀ u) j₀ v) e.2 i))) =
      psi p
        (c *
          (f ((Function.update y i₀ u) e.1) +
            f ((Function.update y i₀ u) e.2) -
            f (fun i =>
              (Function.update y i₀ u) e.1 i +
              (Function.update y i₀ u) e.2 i))) := by
  push Not at he
  obtain ⟨hne1, hne2⟩ := he
  rw [Function.update_of_ne hne1, Function.update_of_ne hne2]

/-- Edge factor doesn't depend on the `i₀`-update when the edge doesn't touch `i₀`. -/
lemma zp_blr_factor_drop_i {n : ℕ} {k : ℕ}
    (f : ZpCube p n → ZMod p)
    (y : Fin k → ZpCube p n) {i₀ j₀ : Fin k} (u v : ZpCube p n)
    (e : Fin k × Fin k) (he : ¬(e.1 = i₀ ∨ e.2 = i₀)) (c : ZMod p) :
    psi p
      (c *
        (f ((Function.update (Function.update y i₀ u) j₀ v) e.1) +
          f ((Function.update (Function.update y i₀ u) j₀ v) e.2) -
          f (fun i =>
            (Function.update (Function.update y i₀ u) j₀ v) e.1 i +
            (Function.update (Function.update y i₀ u) j₀ v) e.2 i))) =
      psi p
        (c *
          (f ((Function.update y j₀ v) e.1) +
            f ((Function.update y j₀ v) e.2) -
            f (fun i =>
              (Function.update y j₀ v) e.1 i +
              (Function.update y j₀ v) e.2 i))) := by
  push Not at he
  obtain ⟨hne1, hne2⟩ := he
  -- Function.update (Function.update y i₀ u) j₀ v at e.1 = Function.update y j₀ v at e.1
  -- since e.1 ≠ i₀.
  have h_e1 : (Function.update (Function.update y i₀ u) j₀ v) e.1 =
      (Function.update y j₀ v) e.1 := by
    by_cases he1j : e.1 = j₀
    · rw [he1j, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he1j, Function.update_of_ne hne1,
          Function.update_of_ne he1j]
  have h_e2 : (Function.update (Function.update y i₀ u) j₀ v) e.2 =
      (Function.update y j₀ v) e.2 := by
    by_cases he2j : e.2 = j₀
    · rw [he2j, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he2j, Function.update_of_ne hne2,
          Function.update_of_ne he2j]
  rw [h_e1, h_e2]

/-- Edge factor doesn't depend on either update when the edge touches neither. -/
lemma zp_blr_factor_drop_both {n : ℕ} {k : ℕ}
    (f : ZpCube p n → ZMod p)
    (y : Fin k → ZpCube p n) (i₀ j₀ : Fin k) (u v : ZpCube p n)
    (e : Fin k × Fin k)
    (heI : ¬(e.1 = i₀ ∨ e.2 = i₀))
    (heJ : ¬(e.1 = j₀ ∨ e.2 = j₀)) (c : ZMod p) :
    psi p
      (c *
        (f ((Function.update (Function.update y i₀ u) j₀ v) e.1) +
          f ((Function.update (Function.update y i₀ u) j₀ v) e.2) -
          f (fun i =>
            (Function.update (Function.update y i₀ u) j₀ v) e.1 i +
            (Function.update (Function.update y i₀ u) j₀ v) e.2 i))) =
      psi p
        (c *
          (f (y e.1) + f (y e.2) -
            f (fun i => y e.1 i + y e.2 i))) := by
  push Not at heI
  push Not at heJ
  obtain ⟨hI1, hI2⟩ := heI
  obtain ⟨hJ1, hJ2⟩ := heJ
  rw [Function.update_of_ne hJ1, Function.update_of_ne hI1,
      Function.update_of_ne hJ2, Function.update_of_ne hI2]

/-- Under antisymmetry + no-self-loop, edges in `S.erase (i₀, j₀)` touching
`i₀` cannot touch `j₀`. -/
lemma zp_touchesI_not_touchesJ {k : ℕ}
    (E : Finset (Fin k × Fin k)) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (h_no_rev : (j₀, i₀) ∉ E)
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (e : Fin k × Fin k) (he : e ∈ E.erase (i₀, j₀))
    (he_touchI : e.1 = i₀ ∨ e.2 = i₀) :
    ¬(e.1 = j₀ ∨ e.2 = j₀) := by
  intro he_touchJ
  rw [Finset.mem_erase] at he
  obtain ⟨he_ne, he_mem⟩ := he
  have h_no_self_loop : e.1 ≠ e.2 := hE_no_self_loop e he_mem
  rcases he_touchI with h1I | h2I
  · -- e.1 = i₀
    rcases he_touchJ with h1J | h2J
    · -- e.1 = j₀: contradiction since i₀ ≠ j₀.
      exact hij (h1I.symm.trans h1J)
    · -- e.2 = j₀, so e = (i₀, j₀).
      apply he_ne
      exact Prod.ext h1I h2J
  · -- e.2 = i₀
    rcases he_touchJ with h1J | h2J
    · -- e.1 = j₀ ∧ e.2 = i₀: this is (j₀, i₀), but (j₀, i₀) ∉ E.
      apply h_no_rev
      have h_eq : e = (j₀, i₀) := Prod.ext h1J h2I
      exact h_eq ▸ he_mem
    · -- e.2 = j₀: contradiction since e.2 = i₀ ≠ j₀.
      exact hij (h2I.symm.trans h2J)

/-- **Z_p BLR product factorization.**  For `e₀ ∈ E.attach` with
`i₀ := e₀.val.1, j₀ := e₀.val.2`, the integrand factors at the
two-variable update as
```
zpAVecIntegrand E f aVec (update (update y i₀ u) j₀ v) =
  zpBlrG E f aVec e₀ a y u · zpBlrH E f aVec e₀ a y v · zpBlrK E f aVec e₀ y ·
  ψ(-a · f(u + v))
```
where `a := aVec e₀`. -/
lemma zp_blr_prod_factorize {k n : ℕ}
    {E : Finset (Fin k × Fin k)}
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p) (e₀ : ↥E)
    (y : Fin k → ZpCube p n) (u v : ZpCube p n) :
    zpAVecIntegrand E f aVec
      (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) =
    zpBlrG E f aVec e₀ (aVec e₀) y u *
      zpBlrH E f aVec e₀ (aVec e₀) y v *
      zpBlrK E f aVec e₀ y *
      psi p (-aVec e₀ * f (fun i => u i + v i)) := by
  classical
  set i₀ := e₀.val.1 with hi₀_def
  set j₀ := e₀.val.2 with hj₀_def
  have hij : i₀ ≠ j₀ := hE_no_self_loop e₀.val e₀.property
  have h_no_rev : (j₀, i₀) ∉ E := hE_antisymm e₀.val e₀.property
  -- Step 1: pull out the e₀ factor from the product.
  unfold zpAVecIntegrand
  rw [← Finset.mul_prod_erase E.attach _ (Finset.mem_attach E e₀)]
  -- Step 2: evaluate the e₀ factor.
  rw [zp_blr_special_eval f y hij (aVec e₀) u v]
  -- Step 3: partition E.attach.erase e₀ into 3 subsets.
  set s := E.attach.erase e₀ with hs_def
  -- Touches i₀ only (by zp_touchesI_not_touchesJ, automatically ¬touches j₀):
  have hG_eq :
      (∏ e ∈ s.filter (fun e => e.val.1 = i₀ ∨ e.val.2 = i₀),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) =
      (∏ e ∈ s.filter (fun e => e.val.1 = i₀ ∨ e.val.2 = i₀),
        psi p
          (aVec e *
            (f ((Function.update y i₀ u) e.val.1) +
              f ((Function.update y i₀ u) e.val.2) -
              f (fun i =>
                (Function.update y i₀ u) e.val.1 i +
                (Function.update y i₀ u) e.val.2 i)))) := by
    refine Finset.prod_congr rfl ?_
    intro e he_filter
    rw [Finset.mem_filter] at he_filter
    obtain ⟨he_mem_s, he_touchI⟩ := he_filter
    have he_mem : e.val ∈ E.erase (i₀, j₀) := by
      rw [Finset.mem_erase]
      refine ⟨?_, e.property⟩
      intro h_eq_e₀_val
      have : e = e₀ := Subtype.ext (h_eq_e₀_val.trans (Prod.mk.eta).symm)
      exact (Finset.mem_erase.mp (hs_def ▸ he_mem_s)).1 this
    have h_not_touchJ :
        ¬(e.val.1 = j₀ ∨ e.val.2 = j₀) := by
      apply zp_touchesI_not_touchesJ E hij h_no_rev hE_no_self_loop e.val he_mem
      exact he_touchI
    exact zp_blr_factor_drop_j f y i₀ j₀ u v e.val h_not_touchJ (aVec e)
  -- Touches j₀ only:
  have hH_eq :
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     (e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) =
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     (e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f ((Function.update y j₀ v) e.val.1) +
              f ((Function.update y j₀ v) e.val.2) -
              f (fun i =>
                (Function.update y j₀ v) e.val.1 i +
                (Function.update y j₀ v) e.val.2 i)))) := by
    refine Finset.prod_congr rfl ?_
    intro e he_filter
    rw [Finset.mem_filter] at he_filter
    obtain ⟨_, ⟨he_not_touchI, _⟩⟩ := he_filter
    exact zp_blr_factor_drop_i f y u v e.val he_not_touchI (aVec e)
  -- Touches neither:
  have hK_eq :
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     ¬(e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) =
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     ¬(e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f (y e.val.1) + f (y e.val.2) -
              f (fun i => y e.val.1 i + y e.val.2 i)))) := by
    refine Finset.prod_congr rfl ?_
    intro e he_filter
    rw [Finset.mem_filter] at he_filter
    obtain ⟨_, ⟨he_not_touchI, he_not_touchJ⟩⟩ := he_filter
    exact zp_blr_factor_drop_both f y i₀ j₀ u v e.val
      he_not_touchI he_not_touchJ (aVec e)
  -- Partition s into the 3 disjoint subsets.
  have h_partition :
      (∏ e ∈ s,
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) =
      (∏ e ∈ s.filter (fun e => e.val.1 = i₀ ∨ e.val.2 = i₀),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) *
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     (e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) *
      (∏ e ∈ s.filter
          (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀) ∧
                     ¬(e.val.1 = j₀ ∨ e.val.2 = j₀)),
        psi p
          (aVec e *
            (f ((Function.update (Function.update y i₀ u) j₀ v) e.val.1) +
              f ((Function.update (Function.update y i₀ u) j₀ v) e.val.2) -
              f (fun i =>
                (Function.update (Function.update y i₀ u) j₀ v) e.val.1 i +
                (Function.update (Function.update y i₀ u) j₀ v) e.val.2 i)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s
      (fun e => e.val.1 = i₀ ∨ e.val.2 = i₀)]
    rw [← Finset.prod_filter_mul_prod_filter_not
      (s.filter (fun e => ¬(e.val.1 = i₀ ∨ e.val.2 = i₀)))
      (fun e => e.val.1 = j₀ ∨ e.val.2 = j₀)]
    rw [Finset.filter_filter, Finset.filter_filter]
    ring
  rw [h_partition, hG_eq, hH_eq, hK_eq]
  -- Identify each partition product with zpBlrG/H/K.
  unfold zpBlrG zpBlrH zpBlrK
  ring

/-- **Z_p Lemma 3.1.** Given a self-loop-free, antisymmetric edge set `E`
and any non-trivial coefficient vector
`aVec : ↥E → ZMod p`, the multi-edge integrand expectation has norm
bounded by `d := max_α ‖linFhat f α‖`.

The proof mirrors the Boolean `abs_kCubeAvg_blr_prod_le_of_pm_one`,
factoring the integrand at the special edge into `ψ(-a · f(x_{i₀} +
x_{j₀})) · g(y, x_{i₀}) · h(y, x_{j₀}) · K(y)` with `g, h, K` of unit
modulus, then bounding via the Z_p three-function inequality.

It supplies the per-`aVec` hypothesis of `zpGraphTestAcceptance_le_of_aVec_bound`, which
gives `zpGraphTestAcceptance_le`. -/
theorem zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp
    {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ}
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d)
    (aVec : ↥E → ZMod p) (hNeZero : aVec ≠ 0) :
    ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d := by
  classical
  -- Step 1: pick an edge e₀ with aVec e₀ ≠ 0.
  have h_exists_nonzero : ∃ e : ↥E, aVec e ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeZero (funext h)
  obtain ⟨e₀, h_a_ne⟩ := h_exists_nonzero
  set i₀ := e₀.val.1 with hi₀_def
  set j₀ := e₀.val.2 with hj₀_def
  set a := aVec e₀ with ha_def
  have hij : i₀ ≠ j₀ := hE_no_self_loop e₀.val e₀.property
  have h_neg_a_ne : -a ≠ 0 := neg_ne_zero.mpr h_a_ne
  -- Step 2: derive d ≥ 0 from hf_dist.
  have hd_nn : 0 ≤ d := (norm_nonneg _).trans (hf_dist 0)
  -- Step 3: apply zp_norm_zpKCubeAvg_le_of_factor with g, h, K from zpBlrG/H/K.
  apply zp_norm_zpKCubeAvg_le_of_factor (k := k) (n := n) (p := p)
    hij hf hd_nn hf_dist h_neg_a_ne
    (g := fun y u => zpBlrG E f aVec e₀ a y u)
    (h := fun y v => zpBlrH E f aVec e₀ a y v)
    (K := fun y => zpBlrK E f aVec e₀ y)
    (T := zpAVecIntegrand E f aVec)
    (hg := fun y u => norm_zpBlrG_le_one E f aVec e₀ a y u)
    (hh := fun y v => norm_zpBlrH_le_one E f aVec e₀ a y v)
    (hK := fun y => norm_zpBlrK_le_one E f aVec e₀ y)
  intro y u v
  rw [zp_blr_prod_factorize hE_no_self_loop hE_antisymm f aVec e₀ y u v]
  ring

/-! ### Theorem 3.2 (Z_p analog): main graph-test bound -/

/-- **Theorem 3.2 (Z_p analog).**  Over `Z_p`, the linearity graph test
on a graph `(Fin k, E)` with no self-loops and antisymmetric edges
applied to a function respecting exponentiation has acceptance norm at
most `(1/p)^|E| + d(f)`.

Mirrors the Boolean `graphTestAcceptance_le`.  Combines the abstract
`zpGraphTestAcceptance_le_of_aVec_bound` with the multi-edge Lemma 3.1
(`zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp`). -/
theorem zpGraphTestAcceptance_le {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ} (hd_nn : 0 ≤ d)
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d) :
    ‖zpGraphTestAcceptance E f‖ ≤ (1 / (p : ℝ)) ^ E.card + d := by
  apply zpGraphTestAcceptance_le_of_aVec_bound E f hd_nn
  intro aVec hNeZero
  exact zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp
    E hE_no_self_loop hE_antisymm f hf hf_dist aVec hNeZero

/-- **Generic basic graph-test bound over `Z_p`.** Despite the declaration
name, `E` is arbitrary subject to antisymmetry and absence of self-loops;
the conclusion is `(1/p)^|E| + d` under the stated `RespectsExp` and
Fourier-coefficient bounds. A complete-graph specialization and its edge
cardinality calculation are not encoded here, nor is the improved
asymptotic estimate of Theorem 3.15. The induced-matching step is developed
separately in `PCP.HastadWigderson.ZpImprovedAnalysis`. -/
theorem zpGraphTestAcceptance_le_completeBipartite
    {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ} (hd_nn : 0 ≤ d)
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d) :
    ‖zpGraphTestAcceptance E f‖ ≤ (1 / (p : ℝ)) ^ E.card + d :=
  zpGraphTestAcceptance_le E hE_no_self_loop hE_antisymm f hf hd_nn hf_dist

end

end ZpGraphTest
end
end PCP.HastadWigderson
