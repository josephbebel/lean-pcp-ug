import PCP.LDT.Fourier.LineAverage
import PCP.HastadWigderson.ZpGraphTest
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# BSVW §2 — ε-biased sets, and the normalized inner product `⟨·,·⟩_S`

This file sets up the vocabulary of §2 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

§2.2 views a set `S ⊆ 𝔽^m` as defining a linear code `C_S ⊆ μ_p^S` by restricting characters to
`S`, and measures distance in that code by the normalized inner product (§2.2)

> `⟨x, y⟩_S := |S|⁻¹ ∑_{z ∈ S} x(z) · conj (y(z))`,   `‖x‖_S := √(⟨x, x⟩_S)`,

normalized so that every element of `μ_p^S` is a unit vector.  That is `innerS` / `normS` below.

The paper writes `S` for a *subset* of `𝔽^m`.  Following the convention used throughout this library
(as in `PCP.BGHSV04.finiteFieldSmallBias`), we present it instead as an indexed family `S : Y → …`
over a finite index type `Y`; `Y` plays the role of the paper's sample set, and averaging over `Y`
is the paper's `𝔼_{y ∈ S}`. Nothing in the analysis needs `S` to be injective.

## Main definitions

* `innerS`, `normS` — the paper's `⟨·,·⟩_S` and `‖·‖_S`.
* `zpSmallBias` — `S` is `ε`-biased (§2), stated for `ZMod p` cubes; the finite-field
  analogue is `PCP.BGHSV04.finiteFieldSmallBias`.

## Main results

* `norm_innerS_le` — Cauchy–Schwarz for `⟨·,·⟩_S`.
* `zpSmallBias_iff_sum` — agreement with the paper's unnormalized phrasing
  `|∑_{y ∈ S} χ(y)| ≤ ε|S|`.
-/

namespace PCP.BSVW03
section


open PCP.HastadWigderson.ZpGraphTest
open scoped BigOperators

noncomputable section

/-! ## The normalized inner product `⟨·,·⟩_S` -/

section InnerS

variable {S : Type*} [Fintype S]

/-- The paper's normalized inner product `⟨u, v⟩_S = |S|⁻¹ ∑_{z ∈ S} u(z) · conj (v(z))`
(§2.2).

The normalization by `|S|` is what makes every element of `μ_p^S` — indeed every function
`S → ℂ` of unit modulus — a unit vector. -/
def innerS (u v : S → ℂ) : ℂ :=
  complexAvg (fun y : S => u y * (starRingEnd ℂ) (v y))

/-- The paper's `‖u‖_S = √(⟨u, u⟩_S)` (§2.2).

Taking the real part is harmless: `innerS u u` is a nonnegative real by `innerS_self_re`. -/
def normS (u : S → ℂ) : ℝ :=
  Real.sqrt (innerS u u).re

theorem innerS_def (u v : S → ℂ) :
    innerS u v = (∑ y : S, u y * (starRingEnd ℂ) (v y)) / (Fintype.card S : ℂ) := rfl

/-- `⟨u, u⟩_S` is the average of `‖u y‖²`, in particular a nonnegative real. -/
theorem innerS_self_re (u : S → ℂ) :
    (innerS u u).re = (∑ y : S, ‖u y‖ ^ 2) / (Fintype.card S : ℝ) := by
  classical
  have hmul : ∀ y : S, u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [Complex.mul_conj, ← Complex.sq_norm]
  have hsum : (∑ y : S, u y * (starRingEnd ℂ) (u y)) = ((∑ y : S, ‖u y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => hmul y
  rw [innerS_def, hsum]
  rw [show ((Fintype.card S : ℂ)) = ((Fintype.card S : ℝ) : ℂ) by norm_cast]
  rw [← Complex.ofReal_div]
  exact Complex.ofReal_re _

theorem innerS_self_re_nonneg (u : S → ℂ) : 0 ≤ (innerS u u).re := by
  rw [innerS_self_re]
  positivity

theorem normS_nonneg (u : S → ℂ) : 0 ≤ normS u := Real.sqrt_nonneg _

/-- `‖u‖_S² = |S|⁻¹ ∑ ‖u y‖²`. -/
theorem normS_sq (u : S → ℂ) :
    normS u ^ 2 = (∑ y : S, ‖u y‖ ^ 2) / (Fintype.card S : ℝ) := by
  rw [normS, Real.sq_sqrt (innerS_self_re_nonneg u), innerS_self_re]

/-- A function of constant unit modulus is a unit vector for `‖·‖_S`.

This is the paper's remark that "all elements of `μ_p^S` are unit vectors" (§2.2),
and it is what makes the code `C_S` of restricted characters an `ε`-orthogonal code. -/
theorem normS_eq_one_of_norm_eq_one [Nonempty S] {u : S → ℂ} (hu : ∀ y : S, ‖u y‖ = 1) :
    normS u = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ y : S, ‖u y‖ ^ 2) = (Fintype.card S : ℝ) := by
    simp [hu, Finset.card_univ]
  have : normS u ^ 2 = 1 := by
    rw [normS_sq, hsum, div_self hcard.ne']
  nlinarith [normS_nonneg u, this]

/-- **Cauchy–Schwarz for `⟨·,·⟩_S`**: `|⟨u, v⟩_S| ≤ ‖u‖_S · ‖v‖_S`.

Proved by pushing the norm inside the average and applying the real Cauchy–Schwarz inequality
`Finset.sum_mul_sq_le_sq_mul_sq` to the moduli. -/
theorem norm_innerS_le (u v : S → ℂ) : ‖innerS u v‖ ≤ normS u * normS v := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · have hz : (Fintype.card S) = 0 := Fintype.card_eq_zero
    simp only [innerS_def, hz, Nat.cast_zero, div_zero, norm_zero]
    exact mul_nonneg (normS_nonneg u) (normS_nonneg v)
  have hcard : (0 : ℝ) < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- Step 1: `‖⟨u,v⟩_S‖ ≤ (∑ ‖u y‖ * ‖v y‖) / |S|`.
  have hstep1 : ‖innerS u v‖ ≤ (∑ y : S, ‖u y‖ * ‖v y‖) / (Fintype.card S : ℝ) := by
    rw [innerS_def, norm_div]
    rw [show ‖((Fintype.card S : ℂ))‖ = (Fintype.card S : ℝ) by
      simp]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun y _ => by rw [norm_mul, RCLike.norm_conj]
  -- Step 2: real Cauchy–Schwarz on the moduli.
  have hcs : (∑ y : S, ‖u y‖ * ‖v y‖) ^ 2 ≤
      (∑ y : S, ‖u y‖ ^ 2) * ∑ y : S, ‖v y‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum_nonneg : 0 ≤ ∑ y : S, ‖u y‖ * ‖v y‖ := by positivity
  -- Step 3: `∑ ‖u y‖ ‖v y‖ ≤ √((∑ ‖u y‖²)(∑ ‖v y‖²))`, and `‖u‖_S ‖v‖_S` is that root over `|S|`.
  have hroot : (∑ y : S, ‖u y‖ * ‖v y‖) ≤
      Real.sqrt ((∑ y : S, ‖u y‖ ^ 2) * ∑ y : S, ‖v y‖ ^ 2) :=
    (Real.le_sqrt hsum_nonneg (by positivity)).mpr hcs
  have hnormS_mul : normS u * normS v =
      Real.sqrt ((∑ y : S, ‖u y‖ ^ 2) * ∑ y : S, ‖v y‖ ^ 2) / (Fintype.card S : ℝ) := by
    rw [normS, normS, innerS_self_re, innerS_self_re,
      ← Real.sqrt_mul (by positivity)]
    rw [show (∑ y : S, ‖u y‖ ^ 2) / (Fintype.card S : ℝ) *
          ((∑ y : S, ‖v y‖ ^ 2) / (Fintype.card S : ℝ)) =
        ((∑ y : S, ‖u y‖ ^ 2) * ∑ y : S, ‖v y‖ ^ 2) / (Fintype.card S : ℝ) ^ 2 by ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hcard.le]
  rw [hnormS_mul]
  refine hstep1.trans ?_
  gcongr

end InnerS

/-! ## `ε`-biased sets over `ZMod p` -/

section SmallBias

variable {p : ℕ} [Fact p.Prime] {Y : Type*} [Fintype Y]

/-- **`ε`-biased set** (§2): every nontrivial character has small average over `S`.

The paper states this as `|∑_{y ∈ S} χ(y)| ≤ ε|S|`; dividing by `|S|` gives the averaged form
below, and `zpSmallBias_iff_sum` records that the two agree.

This is the `ZMod p` analogue of `PCP.BGHSV04.finiteFieldSmallBias`, which states the same
condition for the finite-field linear characters. -/
def zpSmallBias {m : ℕ} (S : Y → ZpCube p m) (ε : ℝ) : Prop :=
  ∀ α : Fin m → ZMod p, α ≠ 0 → ‖complexAvg (fun y : Y => linChi α (S y))‖ ≤ ε

/-- The paper's unnormalized phrasing of `ε`-bias: `|∑_{y ∈ S} χ_α(y)| ≤ ε|S|`. -/
theorem zpSmallBias_iff_sum [Nonempty Y] {m : ℕ} (S : Y → ZpCube p m) (ε : ℝ) :
    zpSmallBias S ε ↔
      ∀ α : Fin m → ZMod p, α ≠ 0 →
        ‖∑ y : Y, linChi α (S y)‖ ≤ ε * (Fintype.card Y : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h α hα
    have := h α hα
    rw [complexAvg, norm_div] at this
    rw [show ‖((Fintype.card Y : ℂ))‖ = (Fintype.card Y : ℝ) by simp] at this
    exact (div_le_iff₀ hcard).mp this
  · intro h α hα
    have := h α hα
    rw [complexAvg, norm_div]
    rw [show ‖((Fintype.card Y : ℂ))‖ = (Fintype.card Y : ℝ) by simp]
    exact (div_le_iff₀ hcard).mpr this

end SmallBias

end

end
end PCP.BSVW03
