import PCP.HastadWigderson.PCPGraphTest
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Håstad–Wigderson Section 4.4: PCPs in larger fields `Z_p`

This file formalizes the `Z_p`-extension (Section 4.4) of the PCP analysis in Håstad–Wigderson
(HW), "Simple analysis of graph tests for linearity and PCP", for prime `p ≥ 2`.  The Boolean
(`p = 2`) versions of all results are in `PCP.HastadWigderson.PCPGraphTest`.

## Setup

In the paper, `Z_p` is written multiplicatively as the group of
`p`-th roots of unity `μ_p ⊆ ℂ`.  Long-`p`-codes are tables `A` indexed
by functions `f : (Z_p)^n → Z_p`, with values either in `Z_p` (when `A`
is a long code) or in `ℂ` (for Fourier analysis of arbitrary tables).

We model the additive structure of `Z_p` via `ZMod p`; the multiplicative
encoding into `μ_p ⊆ ℂ` is supplied by the primitive additive character
`ψ = AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)`.  Then
`z ↦ ψ z` is an isomorphism of `Z_p` onto `μ_p`.  In particular,
* "`z · f`" of the paper corresponds to `fun x => z + f x` in additive
  notation (the action of the cyclic group on the long-code function).
* The character `χ_α(f) = ∏_x f(x)^{α(x)}` (paper) corresponds to
  `ψ (∑_x α(x) * f(x))` in additive notation.

## Main definitions

* `PCube p n`: the additive group `(ZMod p)^n`, modelled as `Fin n → ZMod p`.
* `PCubeFn p n`: the long-code function space `PCube p n → ZMod p`.
* `pScale`: the cyclic scaling action `z · f := λ x, z + f x`.
* `pAndH`: the conditioning operation `(f ∧ h)(x) = f(x) if h(x) else 0`.
* `IsPFolded`: `A(z · f) = ψ(z) · A(f)` for every `z` and `f`.
* `IsPConditioned`: `A(f) = A(f ∧ h)` for every `f`.

## Main statements

* `isPFolded_pFhat_sum_alpha_eq_one_of_ne_zero`, **Lemma 4.13**: if `A` is
  `p`-folded and the Fourier coefficient `pFhat A α ≠ 0`, then
  `∑_x α(x) ≡ 1 (mod p)`.
* `isPConditioned_pFhat_eq_zero_of_h_false`, **Lemma 4.14**: if `A` is
  conditioned upon `h` and some `x₀` has `α(x₀) ≠ 0` while `h(x₀)` is
  false, then `pFhat A α = 0`.
* `hwTheorem415_abstract`, `hwTheorem415_paperForm`, **Theorem 4.15**, abstract form: if
  the acceptance probability of the `Z_p` PCP graph test has the product expansion
  `(1/p)^|E| · ∑_{S ⊆ E} δ S` with `δ ∅ = 1`, then it is at most `(1/p)^|E| + M` under a
  per-term bound `δ S ≤ M`, and at most `(1/p)^|E| · (1 + ε)` under a sum bound
  `∑_{S ≠ ∅} δ S ≤ ε`.  The `Z_p` analogue of Lemma 4.6 that supplies these bounds is not
  formalized.

Both lemmas are proved by a cyclic-shift reindexing: a bijective shift `f ↦ shift f` on the
long-code input space expresses the Fourier sum as `ψ(c) · (Fourier sum)` for some
`c ∈ ZMod p`.  Primitivity of `ψ` (Mathlib's
`AddChar.IsPrimitive.zmod_char_eq_one_iff`) then forces either `c = 0`
or the Fourier sum is `0`.  For Lemma 4.13 the shift is the global
`pScale 1`; for Lemma 4.14 it is `Function.update _ x₀ (· + 1)`.
-/

namespace PCP.HastadWigderson
section
namespace PCPLargerFields

open scoped BigOperators

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-! ### Type-level setup -/

/-- The `n`-dimensional `Z_p`-cube, additively: `Fin n → ZMod p`. -/
abbrev PCube (n : ℕ) := Fin n → ZMod p

/-- A long-`p`-code function: a map from `n`-dim `Z_p`-cube points to
`Z_p`.  In the paper's multiplicative notation, the value lives in
`μ_p ⊆ ℂ`. -/
abbrev PCubeFn (n : ℕ) := PCube p n → ZMod p

instance (n : ℕ) : Fintype (PCubeFn p n) := by
  unfold PCubeFn; infer_instance

instance (n : ℕ) : DecidableEq (PCubeFn p n) := by
  unfold PCubeFn; infer_instance

/-- The primitive additive character `ψ : ZMod p → ℂ`, embedding `Z_p`
into the unit circle as the standard `p`-th roots of unity. -/
def psi : AddChar (ZMod p) ℂ :=
  AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)

variable {p}

/-- Cyclic scaling of a long-code function: `(pScale z f)(x) = z + f(x)`.
In the paper's multiplicative notation, this is `(z · f)(x) = z · f(x)`. -/
def pScale {n : ℕ} (z : ZMod p) (f : PCubeFn p n) : PCubeFn p n :=
  fun x => z + f x

@[simp]
theorem pScale_apply {n : ℕ} (z : ZMod p) (f : PCubeFn p n) (x : PCube p n) :
    pScale z f x = z + f x := rfl

/-- Conditioning a long-code function by a Boolean witness `h`:
`(pAndH h f)(x) = f(x) if h(x) else 0`.  Returning `0` at the `h`-false
positions models the paper's "returning `1` (multiplicative)" since
`ψ 0 = 1` under the multiplicative identification. -/
def pAndH {n : ℕ} (h : PCube p n → Bool) (f : PCubeFn p n) : PCubeFn p n :=
  fun x => if h x then f x else 0

@[simp]
theorem pAndH_apply {n : ℕ} (h : PCube p n → Bool) (f : PCubeFn p n)
    (x : PCube p n) :
    pAndH h f x = (if h x then f x else 0) := rfl

/-! ### Folding and conditioning -/

/-- A complex-valued long-code table `A : PCubeFn p n → ℂ` is **p-folded**
if `A(z · f) = ψ(z) · A(f)` for every `z ∈ ZMod p` and `f`. -/
def IsPFolded {n : ℕ} (A : PCubeFn p n → ℂ) : Prop :=
  ∀ (z : ZMod p) (f : PCubeFn p n), A (pScale z f) = psi p z * A f

/-- A complex-valued long-code table is **conditioned upon `h`** if
`A(f) = A(pAndH h f)` for every `f`. -/
def IsPConditioned {n : ℕ} (A : PCubeFn p n → ℂ) (h : PCube p n → Bool) :
    Prop :=
  ∀ f : PCubeFn p n, A f = A (pAndH h f)

/-! ### Z_p Fourier transform -/

/--
The character `χ_α(f) := ψ(∑_x α(x) · f(x))` on long-code inputs,
indexed by `α : PCubeFn p n` (giving the "exponent" `α(x) ∈ ZMod p`
for each coordinate `x`).

Note we treat `α(x) : ZMod p` as the multiplicative exponent of the
paper's `f(x)`; in additive form this becomes
`α(x) * f(x) : ZMod p`, summed over all `x`.
-/
def pChi {n : ℕ} (α f : PCubeFn p n) : ℂ :=
  psi p (∑ x : PCube p n, α x * f x)

/-- Fourier coefficient of a long-code table:
`Ahat α := (1/p^(p^n)) · ∑_f A(f) · χ_α(f)*`.

We use the conjugate character `ψ(−∑ α(x) f(x))` directly in place of
`starRingEnd ℂ (pChi α f)`; for unit-modulus characters these agree
(`ψ(−z) = ψ(z)⁻¹ = conj(ψ z)`), and using the additive form keeps the
algebra easier to manipulate in proofs. -/
def pFhat {n : ℕ} (A : PCubeFn p n → ℂ) (α : PCubeFn p n) : ℂ :=
  (1 / (Fintype.card (PCubeFn p n) : ℂ)) *
    ∑ f : PCubeFn p n, A f * psi p (-(∑ x : PCube p n, α x * f x))

/-! ### Lemma 4.13 — `p`-folded tables have Fourier support on
`∑_x α(x) ≡ 1 (mod p)` -/

/--
**Lemma 4.13.**  If `A` is `p`-folded and `pFhat A α ≠ 0`, then the
formal sum `∑_x α(x)` (in `ZMod p`) equals `1`.  In particular, `α` is
not identically zero.

The proof mirrors `isFolded_fhat_eq_zero_of_card_even` for `p = 2`:
reindex the Fourier sum by `pScale 1`.  Then
* `A(pScale 1 f) = ψ(1) · A(f)` (folding), and
* the character picks up a factor `ψ(−∑α(x))` (the constant from the
  shift `(pScale 1 f)(x) = 1 + f(x)`).

Together, the integrand transforms as `F(pScale 1 f) = ψ(1 − ∑α) · F(f)`.
Reindexing then gives `∑_f F(f) = ψ(1 − ∑α) · ∑_f F(f)`, so
`(1 − ψ(1 − ∑α)) · pFhat A α = 0`.  Primitivity of `ψ` forces either
`pFhat A α = 0` or `1 − ∑α = 0`; together with `pFhat A α ≠ 0`, this
gives `∑α = 1`. -/
theorem isPFolded_pFhat_sum_alpha_eq_one_of_ne_zero
    {n : ℕ} {A : PCubeFn p n → ℂ} (hA : IsPFolded A)
    {α : PCubeFn p n} (hne : pFhat A α ≠ 0) :
    (∑ x : PCube p n, α x) = 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  -- Argue by contradiction: assume ∑α ≠ 1, derive pFhat A α = 0.
  by_contra h_sum_ne_one
  apply hne
  have h_one_minus_ne : (1 - ∑ x : PCube p n, α x) ≠ 0 := by
    intro h_zero
    exact h_sum_ne_one (sub_eq_zero.mp h_zero).symm
  unfold pFhat
  -- Show the inner sum vanishes.
  suffices h_sum :
      ∑ f : PCubeFn p n, A f * psi p (-(∑ x : PCube p n, α x * f x)) = 0 by
    simp [h_sum]
  -- Set up the scale bijection: scale1 f := pScale 1 f = (fun x => 1 + f x).
  let scale1 : PCubeFn p n ≃ PCubeFn p n :=
    { toFun := pScale 1
      invFun := pScale (-1)
      left_inv := by
        intro f
        funext x
        show -1 + (1 + f x) = f x
        ring
      right_inv := by
        intro f
        funext x
        show 1 + (-1 + f x) = f x
        ring }
  set F : PCubeFn p n → ℂ :=
    fun f => A f * psi p (-(∑ x : PCube p n, α x * f x)) with hF_def
  -- The integrand transforms: F(scale1 f) = ψ(1 - ∑α) · F(f).
  have h_transform :
      ∀ f : PCubeFn p n,
        F (scale1 f) = psi p (1 - ∑ x : PCube p n, α x) * F f := by
    intro f
    -- A(scale1 f) = ψ(1) · A(f) by folding.
    have h_A : A (scale1 f) = psi p 1 * A f := hA 1 f
    -- ∑ α(x) · (scale1 f)(x) = ∑ α(x) + ∑ α(x) · f(x).
    have h_sum_eq :
        (∑ x : PCube p n, α x * (scale1 f) x) =
          (∑ x : PCube p n, α x) + ∑ x : PCube p n, α x * f x := by
      have h_term : ∀ x : PCube p n, α x * (scale1 f) x = α x + α x * f x := by
        intro x
        show α x * (1 + f x) = α x + α x * f x
        ring
      calc (∑ x : PCube p n, α x * (scale1 f) x)
          = ∑ x : PCube p n, (α x + α x * f x) :=
            Finset.sum_congr rfl (fun x _ => h_term x)
        _ = (∑ x : PCube p n, α x) + ∑ x : PCube p n, α x * f x := by
            rw [Finset.sum_add_distrib]
    -- ψ(-∑) = ψ(-∑α) · ψ(-∑α·f).
    have h_psi :
        psi p (-(∑ x : PCube p n, α x * (scale1 f) x)) =
          psi p (-(∑ x : PCube p n, α x)) *
            psi p (-(∑ x : PCube p n, α x * f x)) := by
      rw [h_sum_eq]
      rw [show -((∑ x : PCube p n, α x) + ∑ x : PCube p n, α x * f x) =
              -(∑ x : PCube p n, α x) +
                -(∑ x : PCube p n, α x * f x) by ring]
      exact AddChar.map_add_eq_mul _ _ _
    -- ψ(1) · ψ(-∑α) = ψ(1 - ∑α).
    have h_psi_combine :
        psi p 1 * psi p (-(∑ x : PCube p n, α x)) =
          psi p (1 - ∑ x : PCube p n, α x) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    show A (scale1 f) * psi p (-(∑ x : PCube p n, α x * (scale1 f) x)) =
        psi p (1 - ∑ x : PCube p n, α x) *
          (A f * psi p (-(∑ x : PCube p n, α x * f x)))
    rw [h_A, h_psi]
    rw [show psi p 1 * A f *
            (psi p (-(∑ x : PCube p n, α x)) *
              psi p (-(∑ x : PCube p n, α x * f x))) =
          (psi p 1 * psi p (-(∑ x : PCube p n, α x))) *
            (A f * psi p (-(∑ x : PCube p n, α x * f x))) by ring]
    rw [h_psi_combine]
  -- ∑ F(f) = ψ(1 - ∑α) · ∑ F(f), via reindexing by `scale1`.
  have h_S_eq :
      (∑ f : PCubeFn p n, F f) =
        psi p (1 - ∑ x : PCube p n, α x) * ∑ f : PCubeFn p n, F f := by
    calc (∑ f : PCubeFn p n, F f)
        = ∑ f : PCubeFn p n, F (scale1 f) :=
          (Equiv.sum_comp scale1 F).symm
      _ = ∑ f : PCubeFn p n, psi p (1 - ∑ x : PCube p n, α x) * F f :=
          Finset.sum_congr rfl (fun f _ => h_transform f)
      _ = psi p (1 - ∑ x : PCube p n, α x) * ∑ f : PCubeFn p n, F f := by
          rw [← Finset.mul_sum]
  -- ψ(1 - ∑α) ≠ 1 by primitivity.
  have h_prim : (psi p).IsPrimitive := by
    unfold psi
    exact AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _
  have h_psi_ne_one : psi p (1 - ∑ x : PCube p n, α x) ≠ 1 := by
    intro h_eq
    rw [AddChar.IsPrimitive.zmod_char_eq_one_iff p h_prim] at h_eq
    exact h_one_minus_ne h_eq
  -- Conclude ∑ F = 0.
  have h_factor :
      (1 - psi p (1 - ∑ x : PCube p n, α x)) * (∑ f : PCubeFn p n, F f) = 0 := by
    have hrearrange :
        (1 - psi p (1 - ∑ x : PCube p n, α x)) * (∑ f : PCubeFn p n, F f) =
          (∑ f : PCubeFn p n, F f) -
            psi p (1 - ∑ x : PCube p n, α x) * (∑ f : PCubeFn p n, F f) := by ring
    rw [hrearrange, ← h_S_eq, sub_self]
  have h_one_minus_psi_ne : (1 - psi p (1 - ∑ x : PCube p n, α x)) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm h_psi_ne_one)
  rcases mul_eq_zero.mp h_factor with hne_psi | hzero
  · exact absurd hne_psi h_one_minus_psi_ne
  · exact hzero

/-! ### Lemma 4.14 — conditioning forces Fourier support inside
`h⁻¹(true)` -/

/--
**Lemma 4.14.**  If `A` is conditioned upon `h`, `α(x₀) ≠ 0` and `h(x₀) = false`, then
`pFhat A α = 0`.  Equivalently: nonzero Fourier coefficients only occur on `α` whose support
is contained in `h⁻¹(true)`.

The proof uses a single-coordinate shift bijection on the long-code
input, mirroring `isConditioned_subset_of_h_of_fhat_ne_zero` for
`p = 2`.  Let `shift f := Function.update f x₀ (f x₀ + 1)`; this is a
bijection on `PCubeFn p n`.
* `A(shift f) = A(f)`:  via conditioning, both equal `A(pAndH h f)`,
  and `pAndH h (shift f) = pAndH h f` since `h(x₀) = false` zeroes out
  the `x₀`-coordinate regardless of `f(x₀)`.
* The character picks up a factor: writing
  `S(f) := ∑_x α(x) · f(x)`, we have `S(shift f) = α(x₀) + S(f)`,
  hence `ψ(−S(shift f)) = ψ(−α x₀) · ψ(−S(f))`.

Reindexing the Fourier sum by `shift`, we get
`∑_f F(f) = ψ(−α x₀) · ∑_f F(f)`, so `(1 − ψ(−α x₀)) · ∑_f F(f) = 0`.
Primitivity of `ψ` (Mathlib's `IsPrimitive.zmod_char_eq_one_iff`) gives
`ψ(−α x₀) = 1 ↔ α(x₀) = 0`; combined with `α(x₀) ≠ 0`, this forces
`1 − ψ(−α x₀) ≠ 0`, hence `∑_f F(f) = 0`, hence `pFhat A α = 0`. -/
theorem isPConditioned_pFhat_eq_zero_of_h_false
    {n : ℕ} {A : PCubeFn p n → ℂ} {h : PCube p n → Bool}
    (hA : IsPConditioned A h)
    {α : PCubeFn p n} {x₀ : PCube p n}
    (hα : α x₀ ≠ 0) (hh : h x₀ = false) :
    pFhat A α = 0 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold pFhat
  -- It suffices to show the inner sum vanishes.
  suffices h_sum :
      ∑ f : PCubeFn p n, A f * psi p (-(∑ x : PCube p n, α x * f x)) = 0 by
    simp [h_sum]
  -- Set up the shift bijection: shift f := update f x₀ (f x₀ + 1).
  let shift : PCubeFn p n ≃ PCubeFn p n :=
    { toFun := fun f => Function.update f x₀ (f x₀ + 1)
      invFun := fun f => Function.update f x₀ (f x₀ - 1)
      left_inv := by
        intro f
        funext x
        by_cases hx : x = x₀
        · subst hx
          simp
        · simp [Function.update_of_ne hx]
      right_inv := by
        intro f
        funext x
        by_cases hx : x = x₀
        · subst hx
          simp
        · simp [Function.update_of_ne hx] }
  -- Local abbreviation for the integrand `F f := A f · ψ(-∑ α·f)`.
  set F : PCubeFn p n → ℂ :=
    fun f => A f * psi p (-(∑ x : PCube p n, α x * f x)) with hF_def
  -- Integrand transforms: F(shift f) = ψ(-α x₀) · F(f).
  have h_transform : ∀ f, F (shift f) = psi p (-α x₀) * F f := by
    intro f
    -- A(shift f) = A(f) via conditioning (h x₀ = false makes shift invisible to pAndH).
    have h_pAndH : pAndH h (shift f) = pAndH h f := by
      funext x
      unfold pAndH
      by_cases hx : x = x₀
      · subst hx
        simp [hh]
      · show (if h x then (shift f) x else 0) = (if h x then f x else 0)
        by_cases hhx : h x
        · simp [hhx, shift, Function.update_of_ne hx]
        · simp [hhx]
    have h_A_eq : A (shift f) = A f := by
      rw [hA (shift f), h_pAndH, ← hA f]
    -- ∑ α(x) · (shift f)(x) = α x₀ + ∑ α(x) · f(x).
    have h_sum_eq :
        (∑ x : PCube p n, α x * (shift f) x) =
          α x₀ + ∑ x : PCube p n, α x * f x := by
      have h_term : ∀ x : PCube p n,
          α x * (shift f) x =
            (if x = x₀ then α x₀ else 0) + α x * f x := by
        intro x
        have h_shift_apply :
            (shift f) x = if x = x₀ then f x₀ + 1 else f x := by
          show Function.update f x₀ (f x₀ + 1) x =
              if x = x₀ then f x₀ + 1 else f x
          exact Function.update_apply f x₀ (f x₀ + 1) x
        rw [h_shift_apply]
        by_cases hx : x = x₀
        · rw [hx]
          simp
          ring
        · simp [hx]
      calc (∑ x : PCube p n, α x * (shift f) x)
          = ∑ x : PCube p n, ((if x = x₀ then α x₀ else 0) + α x * f x) := by
            exact Finset.sum_congr rfl (fun x _ => h_term x)
        _ = (∑ x : PCube p n, if x = x₀ then α x₀ else 0) +
              ∑ x : PCube p n, α x * f x := by
            rw [Finset.sum_add_distrib]
        _ = α x₀ + ∑ x : PCube p n, α x * f x := by
            congr 1
            rw [Finset.sum_eq_single x₀]
            · simp
            · intros y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ x₀) h
    -- ψ(-∑) factors as ψ(-α x₀) · ψ(-∑).
    have h_psi :
        psi p (-(∑ x : PCube p n, α x * (shift f) x)) =
          psi p (-α x₀) * psi p (-(∑ x : PCube p n, α x * f x)) := by
      rw [h_sum_eq]
      rw [show -(α x₀ + ∑ x : PCube p n, α x * f x) =
              (-α x₀) + (-(∑ x : PCube p n, α x * f x)) by ring]
      exact AddChar.map_add_eq_mul _ _ _
    show A (shift f) * psi p (-(∑ x : PCube p n, α x * (shift f) x)) =
         psi p (-α x₀) * (A f * psi p (-(∑ x : PCube p n, α x * f x)))
    rw [h_A_eq, h_psi]; ring
  -- ∑ F(f) = ψ(-α x₀) · ∑ F(f), via reindexing by `shift`.
  have h_S_eq :
      (∑ f : PCubeFn p n, F f) = psi p (-α x₀) * ∑ f : PCubeFn p n, F f := by
    calc (∑ f : PCubeFn p n, F f)
        = ∑ f : PCubeFn p n, F (shift f) := (Equiv.sum_comp shift F).symm
      _ = ∑ f : PCubeFn p n, psi p (-α x₀) * F f :=
          Finset.sum_congr rfl (fun f _ => h_transform f)
      _ = psi p (-α x₀) * ∑ f : PCubeFn p n, F f := by rw [← Finset.mul_sum]
  -- ψ(-α x₀) ≠ 1 by primitivity (since α x₀ ≠ 0).
  have h_prim : (psi p).IsPrimitive := by
    unfold psi
    exact AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _
  have h_psi_ne_one : psi p (-α x₀) ≠ 1 := by
    intro h_eq
    rw [AddChar.IsPrimitive.zmod_char_eq_one_iff p h_prim] at h_eq
    rw [neg_eq_zero] at h_eq
    exact hα h_eq
  -- Conclude ∑ F = 0:  (1 − ψ) · ∑ = ∑ − ψ · ∑ = 0 by h_S_eq.
  have h_factor :
      (1 - psi p (-α x₀)) * (∑ f : PCubeFn p n, F f) = 0 := by
    have hrearrange :
        (1 - psi p (-α x₀)) * (∑ f : PCubeFn p n, F f) =
          (∑ f : PCubeFn p n, F f) -
            psi p (-α x₀) * (∑ f : PCubeFn p n, F f) := by ring
    rw [hrearrange, ← h_S_eq, sub_self]
  have h_one_minus_ne : (1 - psi p (-α x₀)) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm h_psi_ne_one)
  rcases mul_eq_zero.mp h_factor with hne | hzero
  · exact absurd hne h_one_minus_ne
  · exact hzero

/-- **Lemma 4.14 (positive form).** If `A` is conditioned upon `h` and `pFhat A α ≠ 0`, then
`α x = 0` at every `x` with `h x = false`. -/
theorem isPConditioned_alpha_zero_of_h_false
    {n : ℕ} {A : PCubeFn p n → ℂ} {h : PCube p n → Bool}
    (hA : IsPConditioned A h)
    {α : PCubeFn p n} (hne : pFhat A α ≠ 0)
    {x : PCube p n} (hh : h x = false) :
    α x = 0 := by
  by_contra hα
  exact hne (isPConditioned_pFhat_eq_zero_of_h_false hA hα hh)

/-! ### Theorem 4.15 — `Z_p` PCP soundness -/

/--
**Theorem 4.15 (abstract form)**, mirroring `hwTheorem47_abstract`
in the `Z_p` weighting.

Assume the PCP graph test acceptance probability admits the product
expansion
```
acceptance = (1/p)^|E| · ∑_{S ⊆ E} δ S
```
with `δ ∅ = 1` and per-`S` bound `δ S ≤ M` (with `M ≥ 0`) for non-empty `S`.  Then for
any prime `p`,
```
acceptance ≤ (1/p)^|E| + M.
```
The proof bounds the `2^|E| - 1` nonempty terms by `M` and uses `2^|E| ≤ p^|E|`.

For the edge set `Fin k × Fin k` (`|E| = k²`) this gives `acceptance ≤ p^{−k²} + M`
(`hwTheorem415_completeBipartite`).  Only this abstract bound is proved; the derivation of
`M` from a `Z_p` analogue of Lemma 4.6 is not formalized. -/
theorem hwTheorem415_abstract
    {α : Type*} [DecidableEq α]
    (E : Finset α)
    (acceptance : ℝ)
    (δ : Finset α → ℝ)
    (hacceptance_eq :
      acceptance = (1 / (p : ℝ)) ^ E.card * ∑ S ∈ E.powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hδ_bound : ∀ S ∈ E.powerset, S.Nonempty → δ S ≤ M) :
    acceptance ≤ (1 / (p : ℝ)) ^ E.card + M := by
  classical
  have hp_pos : 0 < p := Nat.Prime.pos (Fact.out)
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_real_ge_two : (2 : ℝ) ≤ (p : ℝ) := by
    have := Nat.Prime.two_le (Fact.out : Nat.Prime p)
    exact_mod_cast this
  rw [hacceptance_eq]
  have h_empty_mem : (∅ : Finset α) ∈ E.powerset := Finset.empty_mem_powerset E
  have h_pow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ E.card := by positivity
  rw [← Finset.add_sum_erase E.powerset δ h_empty_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [hδ_empty]
  set A := E.powerset \ {∅} with hA_def
  -- |A| = 2^|E| - 1.
  have h_A_card_nat : A.card = 2 ^ E.card - 1 := by
    rw [hA_def]
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h_empty_mem)]
    rw [Finset.card_powerset, Finset.card_singleton]
  have h_two_pow_ge_one : 1 ≤ 2 ^ E.card := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_A_card_real : (A.card : ℝ) = (2 : ℝ) ^ E.card - 1 := by
    rw [h_A_card_nat, Nat.cast_sub h_two_pow_ge_one]
    push_cast; ring
  -- Per-term bound.
  have h_sum_le : (∑ S ∈ A, δ S) ≤ (A.card : ℝ) * M := by
    calc (∑ S ∈ A, δ S)
        ≤ ∑ _S ∈ A, M := by
          refine Finset.sum_le_sum ?_
          intro S hS
          rw [hA_def, Finset.mem_sdiff, Finset.mem_singleton] at hS
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS.2
          exact hδ_bound S hS.1 hSne
      _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  -- (1/p)^|E| · (2^|E| - 1) ≤ 1 for p ≥ 2.
  have h_p_pow_pos : (0 : ℝ) < (p : ℝ) ^ E.card := pow_pos hp_real_pos _
  have h_p_pow_ne : ((p : ℝ) ^ E.card : ℝ) ≠ 0 := ne_of_gt h_p_pow_pos
  have h_two_le_p_pow : (2 : ℝ) ^ E.card ≤ (p : ℝ) ^ E.card :=
    pow_le_pow_left₀ (by norm_num) hp_real_ge_two _
  have h_inv_p_pow_eq : (1 / (p : ℝ)) ^ E.card = 1 / (p : ℝ) ^ E.card := by
    rw [div_pow, one_pow]
  have h_step :
      (1 / (p : ℝ)) ^ E.card * ((2 : ℝ) ^ E.card - 1) ≤ 1 := by
    rw [h_inv_p_pow_eq]
    rw [div_mul_eq_mul_div, one_mul]
    rw [div_le_one h_p_pow_pos]
    linarith
  calc (1 / (p : ℝ)) ^ E.card * (1 + ∑ S ∈ A, δ S)
      ≤ (1 / (p : ℝ)) ^ E.card * (1 + (A.card : ℝ) * M) := by
        apply mul_le_mul_of_nonneg_left _ h_pow_nn
        linarith
    _ = (1 / (p : ℝ)) ^ E.card +
          (1 / (p : ℝ)) ^ E.card * (A.card : ℝ) * M := by ring
    _ = (1 / (p : ℝ)) ^ E.card +
          (1 / (p : ℝ)) ^ E.card * ((2 : ℝ) ^ E.card - 1) * M := by
          rw [h_A_card_real]
    _ ≤ (1 / (p : ℝ)) ^ E.card + 1 * M := by
        have := mul_le_mul_of_nonneg_right h_step hM_nn
        linarith
    _ = (1 / (p : ℝ)) ^ E.card + M := by ring

/--
**Theorem 4.15 for the edge set `Fin k × Fin k`** (`|E| = k²`):
`acceptance ≤ p^{−k²} + M`. -/
theorem hwTheorem415_completeBipartite
    {k : ℕ}
    (acceptance : ℝ)
    (δ : Finset (Fin k × Fin k) → ℝ)
    (hacceptance_eq :
      acceptance = (1 / (p : ℝ)) ^ (k * k) *
        ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hδ_bound :
      ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, S.Nonempty →
        δ S ≤ M) :
    acceptance ≤ (1 / (p : ℝ)) ^ (k * k) + M := by
  have h_card : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hacc :
      acceptance = (1 / (p : ℝ)) ^ (Finset.univ : Finset (Fin k × Fin k)).card *
        ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S := by
    rw [h_card]; exact hacceptance_eq
  have h := hwTheorem415_abstract (p := p)
      (Finset.univ : Finset (Fin k × Fin k)) acceptance δ hacc hδ_empty
      hM_nn hδ_bound
  rw [h_card] at h
  exact h

omit [Fact (Nat.Prime p)] in
/-- **Theorem 4.15 (the paper's bound).**

Under a bound `∑_{S nonempty} δ S ≤ ε` on the sum of the nonempty terms (rather than a bound
on each term), the acceptance probability satisfies the paper's multiplicative form
```
acceptance ≤ (1/p)^|E| · (1 + ε),
```
which is `p^{-k²} (1 + ε)` when `|E| = k²`. -/
theorem hwTheorem415_paperForm
    {α : Type*} [DecidableEq α]
    (E : Finset α)
    (acceptance : ℝ)
    (δ : Finset α → ℝ)
    (hacceptance_eq :
      acceptance = (1 / (p : ℝ)) ^ E.card * ∑ S ∈ E.powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {ε : ℝ} (_hε_nn : 0 ≤ ε)
    (hsum_bound :
      ∑ S ∈ E.powerset.filter (fun S => S.Nonempty), δ S ≤ ε) :
    acceptance ≤ (1 / (p : ℝ)) ^ E.card * (1 + ε) := by
  classical
  rw [hacceptance_eq]
  have h_pow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ E.card := by positivity
  -- Split the sum into S = ∅ (contributing 1) and nonempty S (bounded by ε).
  have h_empty_mem : (∅ : Finset α) ∈ E.powerset := Finset.empty_mem_powerset E
  rw [← Finset.add_sum_erase E.powerset δ h_empty_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [hδ_empty]
  -- E.powerset \ {∅} = E.powerset.filter (fun S => S.Nonempty).
  have h_filter_eq :
      E.powerset \ {∅} = E.powerset.filter (fun S => S.Nonempty) := by
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty]
  rw [h_filter_eq]
  apply mul_le_mul_of_nonneg_left _ h_pow_nn
  linarith

omit [Fact (Nat.Prime p)] in
/-- **Theorem 4.15 for the edge set `Fin k × Fin k`, in the paper's form**:
`acceptance ≤ p^{−k²} (1 + ε)`. -/
theorem hwTheorem415_completeBipartite_paperForm
    {k : ℕ}
    (acceptance : ℝ)
    (δ : Finset (Fin k × Fin k) → ℝ)
    (hacceptance_eq :
      acceptance = (1 / (p : ℝ)) ^ (k * k) *
        ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hsum_bound :
      ∑ S ∈ ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
          (fun S => S.Nonempty)), δ S ≤ ε) :
    acceptance ≤ (1 / (p : ℝ)) ^ (k * k) * (1 + ε) := by
  have h_card : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hacc :
      acceptance =
        (1 / (p : ℝ)) ^ (Finset.univ : Finset (Fin k × Fin k)).card *
          ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S := by
    rw [h_card]; exact hacceptance_eq
  have h := hwTheorem415_paperForm (p := p)
      (Finset.univ : Finset (Fin k × Fin k)) acceptance δ hacc hδ_empty
      hε_nn hsum_bound
  rw [h_card] at h
  exact h

end

end PCPLargerFields
end
end PCP.HastadWigderson
