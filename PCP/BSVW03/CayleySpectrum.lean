import PCP.BSVW03.CayleyMixing

/-!
# BSVW §2.1 — Lemma 2.1: `ε`-bias *is* the normalized second eigenvalue of `G_S`

This file states and proves Lemma 2.1 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03):

> **Lemma 2.1.** For any `S ⊆ 𝔽^m`, `S` is `ε`-biased iff the normalized second eigenvalue of
> `G_S` is at most `ε`.  (§2.1)

Here `G_S` is the Cayley graph on `𝔽^m` whose edges join pairs of vectors whose difference lies
in `S` (§2.1), and the *normalized second eigenvalue* of a `d`-regular graph is
`|λ₂|/d ∈ [0,1]`, where `λ₂` is the second largest eigenvalue of the adjacency matrix in absolute
value (§2.1).

## What is defined here, and why it is the spectrum

Dividing the adjacency matrix of `G_S` by the degree `d = |S|` gives the *normalized* adjacency
operator, which is the walk operator `cayleyAvgOperator` of `PCP.BSVW03.CayleyMixing`:
`f ↦ (x ↦ 𝔼_{y}[f (x + S y)])`.  All eigenvalues below are therefore already normalized, and
`|λ₂|/d` is literally `‖λ₂‖`.

* `cayleyEigenvalue d ψ = 𝔼_{y}[ψ (S y)]` is the number attached to a frequency `ψ` by
  `cayleyAvgOperator_addChar`: every additive character is an eigenvector of the walk operator
  with this eigenvalue.
* `isCayleyEigenvalue_iff` proves that these numbers are exactly the eigenvalues of the walk
  operator: `μ` is an eigenvalue (there is a nonzero `f : G → ℂ` with `T f = μ • f`) iff
  `μ = cayleyEigenvalue d ψ` for some character `ψ`.  So the definition below is a statement about
  the spectrum of the graph. It is proved from the fact that the characters form a *basis* of
  `G → ℂ` (`AddChar.complexBasis`), via `addCharFourierCoeff_cayleyAvgOperator`, which says the walk
  operator is diagonal in that basis.
* `normalizedSecondEigenvalue d = max_{ψ ≠ 0} ‖cayleyEigenvalue d ψ‖` (a `Finset.sup` over
  `NNReal`, so the trivial group's empty maximum is `0` rather than a junk value).  Deleting the
  frequency `ψ = 0` deletes exactly one copy of the Perron eigenvalue `1` from the eigenvalue
  *multiset* — the eigenvalue `1` may legitimately reappear at some `ψ ≠ 0`, which is precisely
  the disconnected/bipartite case where `|λ₂| = d` — so this is the paper's "second largest
  eigenvalue in absolute value", not "the largest eigenvalue below `1`".

## Why this is the second eigenvalue

Two facts justify calling the above the *second* eigenvalue rather than an arbitrary maximum:

* `cayleyEigenvalue_zero`: the trivial character is an eigenvector with eigenvalue exactly `1`
  (the Perron eigenvalue of a normalized adjacency operator);
* `norm_cayleyEigenvalue_le_one` / `norm_le_one_of_isCayleyEigenvalue`: every eigenvalue has
  modulus at most `1`.

So `1` is the top of the spectrum, it is attained at `ψ = 0`, and
`normalizedSecondEigenvalue` is the largest modulus among the remaining eigenvalues.

## Relationship to `PCP.BSVW03.CayleyMixing`

`PCP.BSVW03.CayleyMixing` proves Lemma 2.2 (the Expander Mixing Lemma) directly from the
`ε`-bias hypothesis by Fourier analysis, without Lemma 2.1, which relates the language of
`ε`-biased sets to the spectral language. The algebraic core of Lemma 2.1
(`cayleyAvgOperator_addChar`) is proved in that module; this file adds the spectral definitions
and the equivalence.

## Main results

* `isCayleyEigenvalue_iff` — the character values are exactly the spectrum of the walk operator.
* `cayleyEigenvalue_zero`, `norm_le_one_of_isCayleyEigenvalue` — the Perron facts.
* `normalizedSecondEigenvalue` — `|λ₂|/d` for `G_S`.
* `finiteFieldSmallBias_iff_normalizedSecondEigenvalue_le` — Lemma 2.1 (§2.1).
-/

namespace PCP.BSVW03
open PCP.BGHSV04
section

open PCP.MRLowDegree
open scoped BigOperators

noncomputable section

/-! ## The character values are the spectrum of the Cayley walk operator -/

section Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {Y : Type*} [Fintype Y]

/-- The eigenvalue of the normalized Cayley walk operator at the frequency `ψ`: the average of
`ψ` along the generating family.

By `cayleyAvgOperator_addChar` this is the eigenvalue of the eigenvector `ψ`, and by
`isCayleyEigenvalue_iff` these numbers exhaust the spectrum. -/
def cayleyEigenvalue (d : Y → G) (ψ : AddChar G ℂ) : ℂ :=
  complexAvg (fun y : Y => ψ (d y))

omit [Fintype G] in
/-- Every additive character is an eigenvector of the Cayley walk operator, with eigenvalue
`cayleyEigenvalue d ψ`.  Operator form of `cayleyAvgOperator_addChar`. -/
theorem cayleyAvgOperator_eq_smul (d : Y → G) (ψ : AddChar G ℂ) :
    cayleyAvgOperator d (⇑ψ) = cayleyEigenvalue d ψ • (⇑ψ : G → ℂ) := by
  funext x
  simpa [cayleyEigenvalue, Pi.smul_apply, smul_eq_mul] using cayleyAvgOperator_addChar d ψ x

omit [Fintype G] [Fintype Y] in
/-- A character is a nonzero function, so it is a legitimate eigenvector. -/
theorem coe_addChar_ne_zero (ψ : AddChar G ℂ) : (⇑ψ : G → ℂ) ≠ 0 := by
  intro h
  have h0 : ψ (0 : G) = (0 : G → ℂ) 0 := congrFun h 0
  rw [AddChar.map_zero_eq_one] at h0
  exact one_ne_zero h0

/-! ### The walk operator is diagonal in the character basis -/

/-- The Fourier coefficients of a character expansion are the expansion's own coefficients:
`AddChar.complexBasis` is a basis, so coefficients are unique. -/
theorem addCharFourierCoeff_characterCoeffExpansion (c : AddChar G ℂ → ℂ) (ψ : AddChar G ℂ) :
    addCharFourierCoeff (characterCoeffExpansion c) ψ = c ψ := by
  have hfun : characterCoeffExpansion c
      = ∑ φ : AddChar G ℂ, c φ • (AddChar.complexBasis G φ) := by
    funext z
    simp [characterCoeffExpansion, AddChar.complexBasis_apply]
  rw [addCharFourierCoeff, hfun]
  exact congrFun (Module.Basis.repr_sum_self (AddChar.complexBasis G) c) ψ

/-- Fourier coefficients are linear in the function (they are basis coordinates). -/
theorem addCharFourierCoeff_smul (c : ℂ) (f : G → ℂ) (ψ : AddChar G ℂ) :
    addCharFourierCoeff (c • f) ψ = c * addCharFourierCoeff f ψ := by
  simp [addCharFourierCoeff, map_smul]

/-- **The Cayley walk operator is diagonal in the character basis**: applying it multiplies the
frequency-`ψ` coefficient by `cayleyEigenvalue d ψ`. -/
theorem cayleyAvgOperator_eq_characterCoeffExpansion (d : Y → G) (f : G → ℂ) :
    cayleyAvgOperator d f
      = characterCoeffExpansion (fun ψ => cayleyEigenvalue d ψ * addCharFourierCoeff f ψ) := by
  funext x
  have h := complexAvg_const_mul_shift_eq_sum f d x 1
  simp only [one_mul] at h
  rw [cayleyAvgOperator, h, characterCoeffExpansion]
  refine Finset.sum_congr rfl fun ψ _hψ => ?_
  rw [cayleyEigenvalue]
  ring

/-- The frequency-`ψ` Fourier coefficient of `T f` is `cayleyEigenvalue d ψ` times that of `f`. -/
theorem addCharFourierCoeff_cayleyAvgOperator (d : Y → G) (f : G → ℂ) (ψ : AddChar G ℂ) :
    addCharFourierCoeff (cayleyAvgOperator d f) ψ
      = cayleyEigenvalue d ψ * addCharFourierCoeff f ψ := by
  rw [cayleyAvgOperator_eq_characterCoeffExpansion d f,
    addCharFourierCoeff_characterCoeffExpansion]

omit [Fintype Y] in
/-- A nonzero function has a nonzero Fourier coefficient (Fourier inversion). -/
theorem exists_addCharFourierCoeff_ne_zero {f : G → ℂ} (hf : f ≠ 0) :
    ∃ ψ : AddChar G ℂ, addCharFourierCoeff f ψ ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  refine hf (funext fun z => ?_)
  have hz := characterCoeffExpansion_addCharFourierCoeff f z
  rw [characterCoeffExpansion] at hz
  simp only [hcon, zero_mul, Finset.sum_const_zero] at hz
  simpa using hz.symm

/-! ### The spectrum -/

omit [Fintype G] in
/-- `μ` is an eigenvalue of the normalized Cayley adjacency (walk) operator of `G_S`. -/
def IsCayleyEigenvalue (d : Y → G) (μ : ℂ) : Prop :=
  ∃ f : G → ℂ, f ≠ 0 ∧ cayleyAvgOperator d f = μ • f

/-- **The spectrum of `G_S` is exactly the set of character averages.**

One direction is `cayleyAvgOperator_addChar`; the other uses that the characters form a basis of
`G → ℂ`, so a nonzero eigenvector has a nonzero Fourier coefficient at some frequency `ψ`, and
comparing coefficients there forces `μ = cayleyEigenvalue d ψ`.

This is what makes `normalizedSecondEigenvalue` below a statement about the graph's actual
spectrum. -/
theorem isCayleyEigenvalue_iff (d : Y → G) (μ : ℂ) :
    IsCayleyEigenvalue d μ ↔ ∃ ψ : AddChar G ℂ, cayleyEigenvalue d ψ = μ := by
  constructor
  · rintro ⟨f, hf, hfe⟩
    obtain ⟨ψ, hψ⟩ := exists_addCharFourierCoeff_ne_zero hf
    refine ⟨ψ, ?_⟩
    have hcoeff : cayleyEigenvalue d ψ * addCharFourierCoeff f ψ
        = μ * addCharFourierCoeff f ψ := by
      rw [← addCharFourierCoeff_cayleyAvgOperator d f ψ, hfe, addCharFourierCoeff_smul]
    exact mul_right_cancel₀ hψ hcoeff
  · rintro ⟨ψ, rfl⟩
    exact ⟨⇑ψ, coe_addChar_ne_zero ψ, cayleyAvgOperator_eq_smul d ψ⟩

end Spectrum

/-! ## The Perron eigenvalue `1`, and the bound `‖λ‖ ≤ 1` -/

section Perron

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Fintype G] in
/-- **The Perron eigenvalue.**  The trivial character is an eigenvector with eigenvalue exactly
`1`: the constant functions are fixed by the walk operator. -/
theorem cayleyEigenvalue_zero (d : Y → G) : cayleyEigenvalue d (0 : AddChar G ℂ) = 1 :=
  complexAvg_addChar_zero_direction (G := G) d

/-- **`1` is the top of the spectrum**: every character average has modulus at most `1`, since
each `‖ψ (d y)‖ = 1`. -/
theorem norm_cayleyEigenvalue_le_one (d : Y → G) (ψ : AddChar G ℂ) :
    ‖cayleyEigenvalue d ψ‖ ≤ 1 := by
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Y)
  have hnum : ‖∑ y : Y, ψ (d y)‖ ≤ (Fintype.card Y : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [AddChar.norm_apply]
  rw [cayleyEigenvalue, complexAvg, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ hnum hcard.le

/-- Restated for the spectrum: every eigenvalue of `G_S` has modulus at most `1`. -/
theorem norm_le_one_of_isCayleyEigenvalue {d : Y → G} {μ : ℂ} (hμ : IsCayleyEigenvalue d μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨ψ, hψ⟩ := (isCayleyEigenvalue_iff d μ).1 hμ
  rw [← hψ]
  exact norm_cayleyEigenvalue_le_one d ψ

/-- `1` is an eigenvalue (attained at the trivial character). -/
theorem isCayleyEigenvalue_one (d : Y → G) : IsCayleyEigenvalue d 1 :=
  (isCayleyEigenvalue_iff d 1).2 ⟨0, cayleyEigenvalue_zero d⟩

end Perron

/-! ## The normalized second eigenvalue `|λ₂|/d` -/

section SecondEigenvalue

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {Y : Type*} [Fintype Y]

open PCP.BGHSV04
open scoped Classical in
/-- **The normalized second eigenvalue of the Cayley graph `G_S`** (§2.1), for the
generating family `d`.

The operator `cayleyAvgOperator` is the adjacency operator *divided by the degree* `|S|`, so its
eigenvalues are already normalized and this is `|λ₂|/d`.  Removing the frequency `0` removes
exactly one copy of the Perron eigenvalue `1` (`cayleyEigenvalue_zero`), which by
`norm_cayleyEigenvalue_le_one` is the largest in modulus; the remaining maximum is the paper's
`|λ₂|`.  Taking the `Finset.sup` in `NNReal` makes the degenerate case of a trivial group (no
nontrivial characters) evaluate to `0` rather than a junk value. -/
def normalizedSecondEigenvalue (d : Y → G) : ℝ :=
  ((Finset.univ.erase (0 : AddChar G ℂ)).sup fun ψ => ‖cayleyEigenvalue d ψ‖₊ : NNReal)

theorem normalizedSecondEigenvalue_nonneg (d : Y → G) :
    0 ≤ normalizedSecondEigenvalue d :=
  NNReal.coe_nonneg _

/-- Each nontrivial frequency is dominated by the second eigenvalue. -/
theorem norm_cayleyEigenvalue_le_normalizedSecondEigenvalue (d : Y → G)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ‖cayleyEigenvalue d ψ‖ ≤ normalizedSecondEigenvalue d := by
  classical
  have hmem : ψ ∈ Finset.univ.erase (0 : AddChar G ℂ) :=
    Finset.mem_erase.2 ⟨hψ, Finset.mem_univ ψ⟩
  have := Finset.le_sup (f := fun φ : AddChar G ℂ => ‖cayleyEigenvalue d φ‖₊) hmem
  exact_mod_cast this

/-- Conversely, a uniform bound on the nontrivial frequencies bounds the second eigenvalue. -/
theorem normalizedSecondEigenvalue_le (d : Y → G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖cayleyEigenvalue d ψ‖ ≤ ε) :
    normalizedSecondEigenvalue d ≤ ε := by
  classical
  lift ε to NNReal using hε with ε' hε'
  rw [normalizedSecondEigenvalue, NNReal.coe_le_coe]
  refine Finset.sup_le fun ψ hψ => ?_
  have hψ0 : ψ ≠ 0 := (Finset.mem_erase.1 hψ).1
  exact_mod_cast h ψ hψ0

/-- For `0 ≤ ε`, `normalizedSecondEigenvalue d ≤ ε` iff every nontrivial frequency `ψ` has
`‖cayleyEigenvalue d ψ‖ ≤ ε`; this is the spectral half of Lemma 2.1. -/
theorem normalizedSecondEigenvalue_le_iff (d : Y → G) {ε : ℝ} (hε : 0 ≤ ε) :
    normalizedSecondEigenvalue d ≤ ε ↔
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖cayleyEigenvalue d ψ‖ ≤ ε := by
  refine ⟨fun h ψ hψ => ?_, normalizedSecondEigenvalue_le d hε⟩
  exact (norm_cayleyEigenvalue_le_normalizedSecondEigenvalue d hψ).trans h

/-- The normalized second eigenvalue lies in `[0, 1]`, as §2.1 asserts. -/
theorem normalizedSecondEigenvalue_le_one [Nonempty Y] (d : Y → G) :
    normalizedSecondEigenvalue d ≤ 1 :=
  normalizedSecondEigenvalue_le d zero_le_one fun ψ _ => norm_cayleyEigenvalue_le_one d ψ

end SecondEigenvalue

/-! ## BSVW Lemma 2.1 -/

section FiniteField

variable {F : Type*} [Field F] [Fintype F]
variable {Y : Type*} [Fintype Y]

/-- A nonzero frequency vector gives a nontrivial character of `𝔽^m`. -/
theorem finiteFieldLinearAddChar_ne_zero {m : ℕ} {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    finiteFieldLinearAddChar (F := F) ξ ≠ 0 := by
  intro h0
  refine hξ (finiteFieldLinearAddChar_injective (F := F) (m := m) ?_)
  rw [h0, finiteFieldLinearAddChar_zero]

/-- Spectral bound implies `ε`-bias: the linear characters `χ_ξ`, `ξ ≠ 0`, are nontrivial. -/
theorem finiteFieldSmallBias_of_normalizedSecondEigenvalue_le {m : ℕ}
    (direction : Y → (Fin m → F)) {lambda : ℝ}
    (h : normalizedSecondEigenvalue direction ≤ lambda) :
    finiteFieldSmallBias direction lambda := fun _ξ hξ =>
  (norm_cayleyEigenvalue_le_normalizedSecondEigenvalue direction
    (finiteFieldLinearAddChar_ne_zero hξ)).trans h

/-- `ε`-bias implies the spectral bound: every character of `𝔽^m` is some `χ_ξ`. -/
theorem normalizedSecondEigenvalue_le_of_finiteFieldSmallBias {m : ℕ}
    (direction : Y → (Fin m → F)) {lambda : ℝ} (hlam : 0 ≤ lambda)
    (hbias : finiteFieldSmallBias direction lambda) :
    normalizedSecondEigenvalue direction ≤ lambda :=
  normalizedSecondEigenvalue_le direction hlam
    (bias_of_finiteFieldSmallBias direction hbias)

/-- **BSVW Lemma 2.1** (§2.1):

> For any `S ⊆ 𝔽^m`, `S` is `ε`-biased iff the normalized second eigenvalue of `G_S` is at
> most `ε`.

`direction : Y → 𝔽^m` is the paper's set `S`, presented as an indexed family (the convention of
`PCP.BSVW03.Basic`), and `lambda` is `ε`; `G_S` is the Cayley graph whose edges are the pairs
`(x, x + S y)`, and `normalizedSecondEigenvalue direction` is its `|λ₂|/d`, the maximum modulus of
an eigenvalue of the normalized adjacency operator other than the Perron eigenvalue `1` at the
trivial frequency (`cayleyEigenvalue_zero`, `norm_cayleyEigenvalue_le_one`).  By
`isCayleyEigenvalue_iff` those moduli are the graph's actual spectrum.

The hypothesis `0 ≤ ε` is needed: for `m = 0` and `ε < 0` the left side holds vacuously while
the right side, `0 ≤ ε`, fails. -/
theorem finiteFieldSmallBias_iff_normalizedSecondEigenvalue_le {m : ℕ}
    (direction : Y → (Fin m → F)) {lambda : ℝ} (hlam : 0 ≤ lambda) :
    finiteFieldSmallBias direction lambda ↔
      normalizedSecondEigenvalue direction ≤ lambda :=
  ⟨normalizedSecondEigenvalue_le_of_finiteFieldSmallBias direction hlam,
    finiteFieldSmallBias_of_normalizedSecondEigenvalue_le direction⟩

end FiniteField

end

end
end PCP.BSVW03
