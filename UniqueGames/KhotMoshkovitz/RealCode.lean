import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The real code

Reference: Subhash Khot, Dana Moshkovitz, *Candidate Hard Unique Game*, §4, equations (7)–(8).

The real code encodes an assignment `σ : Fin n → ℝ` as the function

`f_σ(x) = interval (∑ᵢ σ(i) · xᵢ)`,   `interval z = +1 on [2k, 2k+1)`, `−1 on [2k−1, 2k)`,

on `ℝⁿ` with the standard Gaussian measure.  It is designed to combine the two properties the
construction needs: like the long code it has a *unique local test*, and like the Hadamard code it
has the *sub-code covering property*.

This file gives `interval`, the encoding, and the folding identities the PCP construction
enforces — `f(…, xᵢ + 1, …) = −f(x)` for a `±1`-assignment, and oddness.  Those are exactly the
identities the paper uses to fold the proof tables, and they are proved here from the parity of
the floor function.
-/

namespace UniqueGames.KhotMoshkovitz

open scoped BigOperators

noncomputable section

/-- The interval function (eq. (7)): `+1` on `[2k, 2k+1)` and `−1` on
`[2k−1, 2k)`.  Equivalently, the parity of `⌊z⌋`. -/
def interval (z : ℝ) : ℝ := if Even ⌊z⌋ then 1 else -1

theorem interval_eq_one_iff (z : ℝ) : interval z = 1 ↔ Even ⌊z⌋ := by
  unfold interval
  by_cases h : Even ⌊z⌋
  · simp [h]
  · simp only [h, ite_false]
    norm_num

theorem interval_eq_neg_one_of_odd {z : ℝ} (h : ¬ Even ⌊z⌋) : interval z = -1 := by
  simp [interval, h]

/-- The interval function takes only the values `±1`. -/
theorem interval_sq (z : ℝ) : interval z * interval z = 1 := by
  unfold interval
  by_cases h : Even ⌊z⌋ <;> simp [h]

theorem interval_ne_zero (z : ℝ) : interval z ≠ 0 := by
  intro hz
  have := interval_sq z
  rw [hz] at this
  norm_num at this

/-- Shifting the argument by one flips the sign of the interval function. This is the source of the
folding identities below. -/
@[simp]
theorem interval_add_one (z : ℝ) : interval (z + 1) = - interval z := by
  unfold interval
  rw [Int.floor_add_one]
  by_cases h : Even ⌊z⌋
  · have : ¬ Even (⌊z⌋ + 1) := by simpa [Int.even_add_one] using h
    simp [h, this]
  · have : Even (⌊z⌋ + 1) := by simpa [Int.even_add_one] using h
    simp [h, this]

@[simp]
theorem interval_sub_one (z : ℝ) : interval (z - 1) = - interval z := by
  have h := interval_add_one (z - 1)
  rw [sub_add_cancel] at h
  linarith [h]

/-- Shifting by an integer `m` multiplies by `(−1)^m`. -/
theorem interval_add_int (z : ℝ) : ∀ m : ℕ, interval (z + m) = (-1) ^ m * interval z
  | 0 => by simp
  | (m + 1) => by
      have hstep : z + ((m : ℝ) + 1) = (z + m) + 1 := by ring
      rw [Nat.cast_add, Nat.cast_one, hstep, interval_add_one, interval_add_int z m]
      ring

/-! ## The encoding -/

variable {n : ℕ}

/-- The real code (eq. (8)): the interval function of the linear form
`∑ᵢ σ(i) · xᵢ`. -/
def realCode (σ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  interval (∑ i, σ i * x i)

theorem realCode_sq (σ x : Fin n → ℝ) : realCode σ x * realCode σ x = 1 :=
  interval_sq _

/-! ## Folding

The paper folds the proof tables using two identities satisfied by every encoding of a
`±1` assignment.  Both are proved here. -/

/-- Folding, coordinate shift.  For a `±1`-assignment, incrementing one coordinate of the
input flips the encoding's sign:

`f(x₁, …, xᵢ + 1, …, xₙ) = −f(x)`.

The identity holds whether `σ(i) = 1` or `σ(i) = −1`. -/
theorem realCode_update_add_one [DecidableEq (Fin n)]
    (σ x : Fin n → ℝ) (i : Fin n) (hσ : σ i = 1 ∨ σ i = -1) :
    realCode σ (Function.update x i (x i + 1)) = - realCode σ x := by
  classical
  unfold realCode
  have hsum : (∑ j, σ j * Function.update x i (x i + 1) j) = (∑ j, σ j * x j) + σ i := by
    rw [Finset.sum_congr rfl (fun j _ => rfl)]
    have hsplit : ∀ j : Fin n,
        σ j * Function.update x i (x i + 1) j =
          σ j * x j + (if j = i then σ i else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; ring
      · simp [ hj]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i (fun _ => σ i)]
    simp
  rw [hsum]
  rcases hσ with h | h
  · rw [h, interval_add_one]
  · rw [h]
    have : (∑ j, σ j * x j) + (-1 : ℝ) = (∑ j, σ j * x j) - 1 := by ring
    rw [this, interval_sub_one]

/-- Folding, oddness.  Away from the (measure-zero) set where the linear form is an integer,
the encoding is odd: `f(−x) = −f(x)`. -/
theorem realCode_neg (σ x : Fin n → ℝ) (hz : ¬ ∃ m : ℤ, (∑ i, σ i * x i) = m) :
    realCode σ (fun i => - x i) = - realCode σ x := by
  unfold realCode
  have hsum : (∑ i, σ i * (- x i)) = - ∑ i, σ i * x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  set z : ℝ := ∑ i, σ i * x i with hzdef
  have hfrac : ¬ ((z : ℝ) = ⌊z⌋) := by
    intro h
    exact hz ⟨⌊z⌋, h⟩
  have hlt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (fun h => hfrac h.symm)
  have hup : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
  have hfloorneg : ⌊-z⌋ = -⌊z⌋ - 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  unfold interval
  rw [hfloorneg]
  by_cases h : Even ⌊z⌋
  · have hne : ¬ Even (-⌊z⌋ - 1) := by
      rw [Int.even_iff] at h ⊢
      omega
    simp [h, hne]
  · have hev : Even (-⌊z⌋ - 1) := by
      rw [Int.even_iff] at h ⊢
      omega
    simp [h, hev]

end

end UniqueGames.KhotMoshkovitz
