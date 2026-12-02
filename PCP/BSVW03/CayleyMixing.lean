import PCP.BSVW03.Basic
import PCP.BGHSV04.Claim85.CharacterSurvival
import Probability.Average.Fubini

/-!
# BSVW §2.1 — the Expander Mixing Lemma for the Cayley graph of an `ε`-biased set

This file proves Lemma 2.2 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03),

in exactly the instance §4 of that paper uses: `G_S`, the Cayley graph on `𝔽^m` whose edges
join `x` to `x + y` for `y` ranging over an `ε`-biased sample set `S`.

> **Lemma 2.2 (Expander Mixing Lemma).** (cf., [7]) For `G = (V, E)` a connected `d`-regular
> graph over `n` vertices with normalized second eigenvalue `λ` and any two sets `A, B ⊆ V` of
> densities `a = |A|/|V|`, `b = |B|/|V|`, let `e(A, B)` be the number of ordered pairs `(u, v)`,
> `u ∈ A`, `v ∈ B` such that `(u, v) ∈ E`.  Then `|e(A,B)/(dn) − ab| ≤ λ √(ab)`.
> (§2.1)

For `G = G_S` the quantity `e(A,B)/(dn)` is exactly the probability that a uniformly random
edge `(x, x + S y)` — `x` uniform in `𝔽^m`, `y` uniform in the sample index type — has `x ∈ A`
and `x + S y ∈ B`.  That is the left-hand side of `mixing_of_finiteFieldSmallBias` below.

## Proof method

The library has a spectral expander mixing lemma, `PCP.Dinur.expanderMixing_of_spectralGap`, but it
is stated for a `ConstraintGraph V S` and takes a full eigenbasis hypothesis for that graph's
adjacency matrix. The proof here is Fourier-analytic instead: expand both indicators in the additive
characters of `𝔽^m`, observe that the `ψ = 0` frequency contributes exactly `a · b`, that every
other frequency carries the factor `𝔼_{y}[ψ (S y)]` which `ε`-bias bounds by `λ`, and finish with
Cauchy–Schwarz plus Parseval for indicators (`∑_ψ ‖1̂_A ψ‖² = a`).  This is precisely the form in
which §4 of BSVW uses the lemma.

## On Lemma 2.1

BSVW's Lemma 2.1 (§2.1) states that `S` is `ε`-biased **iff** the normalized second
eigenvalue of the Cayley graph `G_S` is at most `ε`. The `iff` itself, with the normalized second
eigenvalue defined from the spectrum of `G_S`, is
`finiteFieldSmallBias_iff_normalizedSecondEigenvalue_le` in `PCP.BSVW03.CayleySpectrum`.

This file records the algebraic core of Lemma 2.1: `cayleyAvgOperator_addChar` shows that every
additive character `ψ` is an eigenvector of the normalized adjacency operator of `G_S` with
eigenvalue `𝔼_{y}[ψ (S y)]`.  Since the characters form a basis of `𝔽^m → ℂ`
(`AddChar.complexBasis`), those numbers are the whole spectrum, the trivial character giving the
Perron eigenvalue `1`; so "normalized second eigenvalue `≤ ε`" is the `ε`-bias condition.

Lemma 2.2 is proved below directly from the `ε`-bias hypothesis, without using Lemma 2.1.

## Main results

* `complexAvg_pair_conj_mul_shift_eq_sum` — the Fourier expansion of the edge average.
* `cayleyAvgOperator_addChar` — the Cayley spectrum: characters are eigenvectors with eigenvalue
  `𝔼_{y}[ψ (S y)]` (the algebraic core of BSVW Lemma 2.1).
* `mixing_of_bias` — the mixing lemma for an arbitrary finite abelian group and an arbitrary
  family of directions whose nontrivial character averages are bounded by `λ`.
* `mixing_of_finiteFieldSmallBias` — the specialization to `𝔽^m` and
  `PCP.BGHSV04.finiteFieldSmallBias`, i.e. BSVW Lemma 2.2.
-/

namespace PCP.BSVW03
section

open PCP.MRLowDegree
open DHK
open scoped BigOperators ComplexConjugate
open Codes Probability PCP.BGHSV04

noncomputable section

/-! ## Lemmas on the uniform average `complexAvg` -/

section ComplexAvgBasics

/-- Conjugation commutes with the uniform complex average. -/
theorem complexAvg_conj {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) :
    conj (complexAvg f) = complexAvg (fun ω : Ω => conj (f ω)) := by
  unfold complexAvg
  rw [map_div₀, map_sum]
  simp

/-- A uniform complex average over a product is the iterated uniform complex average. -/
theorem complexAvg_prod_eq_avg_avg {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    complexAvg (fun ab : α × β => f ab.1 ab.2) =
      complexAvg (fun a : α => complexAvg (fun b : β => f a b)) := by
  classical
  unfold complexAvg
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.sum_div, div_div, mul_comm ((Fintype.card β : ℂ)) ((Fintype.card α : ℂ))]

end ComplexAvgBasics

/-! ## The Fourier expansion of a Cayley edge average -/

section Expansion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Averaging `conj (f x) · ψ x` recovers the conjugate Fourier coefficient of `f` at `ψ`. -/
theorem complexAvg_conj_mul_addChar (f : G → ℂ) (ψ : AddChar G ℂ) :
    complexAvg (fun x : G => conj (f x) * ψ x) = conj (addCharFourierCoeff f ψ) := by
  rw [addCharFourierCoeff_eq_complexAvg_conj_mul, complexAvg_conj]
  apply congrArg complexAvg
  funext x
  rw [map_mul, Complex.conj_conj]
  ring

variable {Y : Type*} [Fintype Y]

/-- One step of the expansion: expanding `g` in characters turns an average over the direction
family into a sum of character averages along the directions. -/
theorem complexAvg_const_mul_shift_eq_sum (g : G → ℂ) (d : Y → G) (x : G) (c : ℂ) :
    complexAvg (fun y : Y => c * g (x + d y)) =
      ∑ ψ : AddChar G ℂ,
        (c * addCharFourierCoeff g ψ * ψ x) * complexAvg (fun y : Y => ψ (d y)) := by
  classical
  have hpoint : ∀ y : Y,
      c * g (x + d y) =
        ∑ ψ : AddChar G ℂ, (c * addCharFourierCoeff g ψ * ψ x) * ψ (d y) := by
    intro y
    rw [← characterCoeffExpansion_addCharFourierCoeff g (x + d y), characterCoeffExpansion,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _hψ => ?_
    rw [AddChar.map_add_eq_mul]
    ring
  calc
    complexAvg (fun y : Y => c * g (x + d y))
        = complexAvg (fun y : Y =>
            ∑ ψ : AddChar G ℂ, (c * addCharFourierCoeff g ψ * ψ x) * ψ (d y)) :=
          congrArg complexAvg (funext hpoint)
    _ = ∑ ψ : AddChar G ℂ,
          complexAvg (fun y : Y => (c * addCharFourierCoeff g ψ * ψ x) * ψ (d y)) :=
          complexAvg.sum _
    _ = ∑ ψ : AddChar G ℂ,
          (c * addCharFourierCoeff g ψ * ψ x) * complexAvg (fun y : Y => ψ (d y)) := by
          refine Finset.sum_congr rfl fun ψ _hψ => ?_
          exact complexAvg.const_mul _ _

/-- **Fourier expansion of the Cayley edge average.**

Averaging `conj (f x) · g (x + d y)` over a uniform vertex `x` and a uniform direction index `y`
diagonalizes: each frequency `ψ` contributes `conj (f̂ ψ) · ĝ ψ` weighted by the average of `ψ`
along the directions. -/
theorem complexAvg_pair_conj_mul_shift_eq_sum (f g : G → ℂ) (d : Y → G) :
    complexAvg (fun x : G => complexAvg (fun y : Y => conj (f x) * g (x + d y))) =
      ∑ ψ : AddChar G ℂ,
        conj (addCharFourierCoeff f ψ) * addCharFourierCoeff g ψ *
          complexAvg (fun y : Y => ψ (d y)) := by
  classical
  calc
    complexAvg (fun x : G => complexAvg (fun y : Y => conj (f x) * g (x + d y)))
        = complexAvg (fun x : G =>
            ∑ ψ : AddChar G ℂ,
              (conj (f x) * addCharFourierCoeff g ψ * ψ x) *
                complexAvg (fun y : Y => ψ (d y))) := by
          apply congrArg complexAvg
          funext x
          exact complexAvg_const_mul_shift_eq_sum g d x (conj (f x))
    _ = ∑ ψ : AddChar G ℂ,
          complexAvg (fun x : G =>
            (conj (f x) * addCharFourierCoeff g ψ * ψ x) *
              complexAvg (fun y : Y => ψ (d y))) :=
          complexAvg.sum _
    _ = ∑ ψ : AddChar G ℂ,
          conj (addCharFourierCoeff f ψ) * addCharFourierCoeff g ψ *
            complexAvg (fun y : Y => ψ (d y)) := by
          refine Finset.sum_congr rfl fun ψ _hψ => ?_
          have hrw : (fun x : G =>
                (conj (f x) * addCharFourierCoeff g ψ * ψ x) *
                  complexAvg (fun y : Y => ψ (d y))) =
              fun x : G =>
                (addCharFourierCoeff g ψ * complexAvg (fun y : Y => ψ (d y))) *
                  (conj (f x) * ψ x) := by
            funext x; ring
          rw [hrw, complexAvg.const_mul, complexAvg_conj_mul_addChar]
          ring

omit [Fintype G] in
/-- The trivial character averages to `1` along any nonempty family of directions. -/
theorem complexAvg_addChar_zero_direction [Nonempty Y] (d : Y → G) :
    complexAvg (fun y : Y => (0 : AddChar G ℂ) (d y)) = 1 := by
  have hcard : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Y)
  simp [complexAvg, hcard]

/-! ### The Cayley spectrum (the algebraic core of BSVW Lemma 2.1) -/

omit [Fintype G] in
/-- The normalized adjacency (random-walk) operator of the Cayley graph `G_S`: average the
function over the `|S|` neighbours `x + S y` of `x`. -/
def cayleyAvgOperator (d : Y → G) (f : G → ℂ) (x : G) : ℂ :=
  complexAvg (fun y : Y => f (x + d y))

omit [Fintype G] in
/-- **Every additive character is an eigenvector of the Cayley walk operator**, with eigenvalue
the character's average over the generators.

Since the additive characters form a basis of `G → ℂ` (`AddChar.complexBasis`), this determines
the entire spectrum of `G_S`: its normalized eigenvalues are exactly the numbers
`𝔼_{y}[ψ (S y)]`, the trivial character contributing the Perron eigenvalue `1`.  That is the
content of BSVW Lemma 2.1 (§2.1) — "`S` is `ε`-biased iff the normalized second
eigenvalue of `G_S` is at most `ε`" — once "second largest eigenvalue in absolute value" is
defined; that is done in `PCP.BSVW03.CayleySpectrum`. -/
theorem cayleyAvgOperator_addChar (d : Y → G) (ψ : AddChar G ℂ) (x : G) :
    cayleyAvgOperator d (⇑ψ) x = complexAvg (fun y : Y => ψ (d y)) * ψ x := by
  unfold cayleyAvgOperator
  rw [show (fun y : Y => ψ (x + d y)) = fun y : Y => ψ x * ψ (d y) from by
    funext y; rw [AddChar.map_add_eq_mul]]
  rw [complexAvg.const_mul]
  ring

end Expansion

/-! ## Parseval for indicators, and Cauchy–Schwarz over frequencies -/

section Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Parseval for an event indicator.**  The total Fourier energy of `1_A` is its density `a`.

This is the `∑_ξ ‖Â ξ‖² = 𝔼[1_A²] = 𝔼[1_A] = a` step of the mixing proof. -/
theorem sum_norm_sq_fourierCoeff_eventIndicator (A : G → Prop) :
    (∑ ψ : AddChar G ℂ, ‖addCharFourierCoeff (complexEventIndicator A) ψ‖ ^ 2) =
      eventProb A := by
  classical
  have hsq : ∀ ψ : AddChar G ℂ,
      ‖addCharFourierCoeff (complexEventIndicator A) ψ‖ ^ 2 =
        Complex.normSq (addCharFourierCoeff (complexEventIndicator A) ψ) :=
    fun ψ => Complex.sq_norm _
  rw [Finset.sum_congr rfl fun ψ _hψ => hsq ψ,
    sum_normSq_addCharFourierCoeff_eq_ustAvg_normSq]
  have hpoint :
      Probability.avg (fun z : G => Complex.normSq (complexEventIndicator A z)) =
        Probability.avg (fun z : G => Agreement.propIndicator (A z)) := by
    apply Probability.avg_eq_of_const
    intro z
    by_cases hz : A z <;>
      simp [complexEventIndicator, Agreement.propIndicator, hz]
  rw [hpoint]
  rfl

/-- Cauchy–Schwarz for the frequency-indexed families of Fourier moduli. -/
theorem sum_norm_mul_le_sqrt {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (∑ i : ι, ‖u i‖ * ‖v i‖) ≤
      Real.sqrt ((∑ i : ι, ‖u i‖ ^ 2) * ∑ i : ι, ‖v i‖ ^ 2) := by
  classical
  have hcs : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * ∑ i : ι, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hnn : 0 ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by positivity
  exact (Real.le_sqrt hnn (by positivity)).mpr hcs

end Parseval

/-! ## The mixing estimate -/

section Mixing

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- Dropping the trivial frequency from the Fourier expansion of the edge average leaves a
remainder controlled by `λ` times the `ℓ¹` pairing of the Fourier moduli.

This is the `ξ ≠ 0` half of Lemma 2.2: every nontrivial frequency carries the factor
`𝔼_{y}[ψ (d y)]`, which the `ε`-bias hypothesis bounds by `λ`. -/
theorem norm_sub_zero_term_le
    (f g : G → ℂ) (d : Y → G) {lambda : ℝ} (hlam : 0 ≤ lambda)
    (hbias : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖complexAvg (fun y : Y => ψ (d y))‖ ≤ lambda) :
    ‖(∑ ψ : AddChar G ℂ,
          conj (addCharFourierCoeff f ψ) * addCharFourierCoeff g ψ *
            complexAvg (fun y : Y => ψ (d y))) -
        conj (addCharFourierCoeff f 0) * addCharFourierCoeff g 0 * 1‖ ≤
      lambda * ∑ ψ : AddChar G ℂ,
        ‖addCharFourierCoeff f ψ‖ * ‖addCharFourierCoeff g ψ‖ := by
  classical
  set T : AddChar G ℂ → ℂ := fun ψ =>
    conj (addCharFourierCoeff f ψ) * addCharFourierCoeff g ψ *
      complexAvg (fun y : Y => ψ (d y)) with hTdef
  have hT0 : T 0 = conj (addCharFourierCoeff f 0) * addCharFourierCoeff g 0 * 1 := by
    rw [hTdef]
    simp only [complexAvg_addChar_zero_direction (G := G) d]
  rw [← hT0, ← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : AddChar G ℂ))]
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ ψ ∈ (Finset.univ.erase (0 : AddChar G ℂ)),
      ‖T ψ‖ ≤
        (‖addCharFourierCoeff f ψ‖ * ‖addCharFourierCoeff g ψ‖) * lambda := by
    intro ψ hψ
    have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
    rw [hTdef]
    simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hbias ψ hψ0) (by positivity)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun ψ _ _ => by positivity)) hlam

/-- The paper's `e(A,B)/(dn)` for the Cayley graph `G_S`: the probability that a uniformly
random edge `(x, x + d y)` has both endpoints in `A` resp. `B`, transported to `ℂ`. -/
theorem ofReal_avg_pair_propIndicator (A B : G → Prop) (d : Y → G) :
    ((Probability.avg (fun s : G × Y =>
        Agreement.propIndicator (A s.1) *
          Agreement.propIndicator (B (s.1 + d s.2))) : ℝ) : ℂ) =
      complexAvg (fun x : G =>
        complexAvg (fun y : Y =>
          conj (complexEventIndicator A x) * complexEventIndicator B (x + d y))) := by
  have : Nonempty G := ⟨0⟩
  have hfub :
      Probability.avg (fun s : G × Y =>
          Agreement.propIndicator (A s.1) *
            Agreement.propIndicator (B (s.1 + d s.2))) =
        Probability.avg (fun x : G =>
          Probability.avg (fun y : Y =>
            Agreement.propIndicator (A x) * Agreement.propIndicator (B (x + d y)))) :=
    Probability.avg_prod_eq_avg_avg
      (fun (x : G) (y : Y) =>
        Agreement.propIndicator (A x) * Agreement.propIndicator (B (x + d y)))
  rw [hfub, ← complexAvg_ofReal]
  apply congrArg complexAvg
  funext x
  rw [← complexAvg_ofReal]
  apply congrArg complexAvg
  funext y
  rw [complexEventIndicator_eq_ofReal_propIndicator,
    complexEventIndicator_eq_ofReal_propIndicator]
  simp

/-- The trivial frequency contributes exactly the product `a · b` of the two densities. -/
theorem zero_frequency_term_eq (A B : G → Prop) :
    conj (addCharFourierCoeff (complexEventIndicator A) 0) *
        addCharFourierCoeff (complexEventIndicator B) 0 * 1 =
      ((eventProb A * eventProb B : ℝ) : ℂ) := by
  rw [addCharFourierCoeff_zero_eq_complexAvg, addCharFourierCoeff_zero_eq_complexAvg,
    complexAvg_complexEventIndicator_eq_eventProb,
    complexAvg_complexEventIndicator_eq_eventProb]
  simp

/-- The Fourier identity behind Lemma 2.2: the edge average minus `a · b` is the sum of the
nontrivial-frequency contributions. -/
theorem ofReal_avg_sub_mul_eq (A B : G → Prop) (d : Y → G) :
    ((Probability.avg (fun s : G × Y =>
          Agreement.propIndicator (A s.1) *
            Agreement.propIndicator (B (s.1 + d s.2))) -
        eventProb A * eventProb B : ℝ) : ℂ) =
      (∑ ψ : AddChar G ℂ,
          conj (addCharFourierCoeff (complexEventIndicator A) ψ) *
            addCharFourierCoeff (complexEventIndicator B) ψ *
              complexAvg (fun y : Y => ψ (d y))) -
        conj (addCharFourierCoeff (complexEventIndicator A) 0) *
          addCharFourierCoeff (complexEventIndicator B) 0 * 1 := by
  rw [Complex.ofReal_sub, ofReal_avg_pair_propIndicator A B d,
    complexAvg_pair_conj_mul_shift_eq_sum, ← zero_frequency_term_eq A B]

/-- **BSVW Lemma 2.2, the Expander Mixing Lemma** (§2.1), in the Cayley-graph form
the paper uses and proved here by Fourier analysis.

`d : Y → G` is the generating family; an edge of `G_S` is the pair
`(x, x + d y)` for uniform `x : G` and uniform `y : Y`.  The hypothesis `hbias` is exactly
`ε`-bias: every nontrivial character of `G` has average at most `λ` in modulus over the
generators.  The conclusion is `|e(A,B)/(dn) − ab| ≤ λ √(ab)`. -/
theorem mixing_of_bias (A B : G → Prop) (d : Y → G) {lambda : ℝ} (hlam : 0 ≤ lambda)
    (hbias : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖complexAvg (fun y : Y => ψ (d y))‖ ≤ lambda) :
    |Probability.avg (fun s : G × Y =>
          Agreement.propIndicator (A s.1) *
            Agreement.propIndicator (B (s.1 + d s.2))) -
        eventProb A * eventProb B| ≤
      lambda * Real.sqrt (eventProb A * eventProb B) := by
  classical
  have habs :
      |Probability.avg (fun s : G × Y =>
            Agreement.propIndicator (A s.1) *
              Agreement.propIndicator (B (s.1 + d s.2))) -
          eventProb A * eventProb B| =
        ‖(∑ ψ : AddChar G ℂ,
              conj (addCharFourierCoeff (complexEventIndicator A) ψ) *
                addCharFourierCoeff (complexEventIndicator B) ψ *
                  complexAvg (fun y : Y => ψ (d y))) -
            conj (addCharFourierCoeff (complexEventIndicator A) 0) *
              addCharFourierCoeff (complexEventIndicator B) 0 * 1‖ := by
    rw [← ofReal_avg_sub_mul_eq A B d, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  refine (norm_sub_zero_term_le (complexEventIndicator A) (complexEventIndicator B)
    d hlam hbias).trans ?_
  have hcs := sum_norm_mul_le_sqrt
    (fun ψ : AddChar G ℂ => addCharFourierCoeff (complexEventIndicator A) ψ)
    (fun ψ : AddChar G ℂ => addCharFourierCoeff (complexEventIndicator B) ψ)
  rw [sum_norm_sq_fourierCoeff_eventIndicator A,
    sum_norm_sq_fourierCoeff_eventIndicator B] at hcs
  exact mul_le_mul_of_nonneg_left hcs hlam

end Mixing

/-! ## BSVW Lemma 2.2 for an `ε`-biased set in `𝔽^m` -/

section FiniteField

variable {F : Type*} [Field F] [Fintype F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
/-- `ε`-bias in the paper's frequency-vector form implies `ε`-bias for every nontrivial additive
character of `𝔽^m`, since `ξ ↦ χ_ξ` is onto the character group. -/
theorem bias_of_finiteFieldSmallBias {m : ℕ} (direction : Y → (Fin m → F)) {lambda : ℝ}
    (hbias : finiteFieldSmallBias direction lambda)
    (ψ : AddChar (Fin m → F) ℂ) (hψ : ψ ≠ 0) :
    ‖complexAvg (fun y : Y => ψ (direction y))‖ ≤ lambda := by
  have hfreq := finiteFieldLinearAddChar_characterFrequency (F := F) ψ
  have hne := finiteFieldCharacterFrequency_ne_zero (F := F) hψ
  have hb := hbias _ hne
  rwa [hfreq] at hb

/-- **BSVW Lemma 2.2 (Expander Mixing Lemma)** for the Cayley graph `G_S` of an `ε`-biased
family `S = direction` in `𝔽^m` (§2.1).

The left-hand side is the paper's `e(A,B)/(dn)`: the probability that a uniformly random edge
`(x, x + S y)` of `G_S` starts in `A` and ends in `B`.  `eventProb A` and `eventProb B` are the
densities `a` and `b`. -/
theorem mixing_of_finiteFieldSmallBias {m : ℕ}
    (direction : Y → (Fin m → F)) {lambda : ℝ} (hlam : 0 ≤ lambda)
    (hbias : finiteFieldSmallBias direction lambda)
    (A B : (Fin m → F) → Prop) :
    |Probability.avg (fun s : (Fin m → F) × Y =>
          Agreement.propIndicator (A s.1) *
            Agreement.propIndicator (B (s.1 + direction s.2))) -
        eventProb A * eventProb B| ≤
      lambda * Real.sqrt (eventProb A * eventProb B) :=
  mixing_of_bias A B direction hlam (bias_of_finiteFieldSmallBias direction hbias)

end FiniteField

end

end
end PCP.BSVW03
