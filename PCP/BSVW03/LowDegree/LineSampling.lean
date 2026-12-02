import PCP.BSVW03.CayleyMixing
import PCP.BGHSV04.Claim85.Sampling

/-!
# BSVW §4.3 — `λ`-biased lines are good samplers

This file formalizes Lemmas 4.2 and 4.3 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03) §4.3.

> **Lemma 4.2.** Suppose `S ⊆ 𝔽^m` is `λ`-biased. Then, for any `B ⊆ 𝔽^m` of density
> `μ = |B|/|𝔽^m|`, and any two distinct `a, b ∈ 𝔽`,
> `Pr_{x ∈ 𝔽^m, y ∈ S}[(x + a·y ∈ B) ∧ (x + b·y ∈ B)] ≤ μ² + λμ`. (§4.3)

> **Lemma 4.3 (Sampling Lemma).** Suppose `S` is `λ`-biased. Then for any `B` of density `μ`
> and any `ε > 0`,
> `Pr_{x, y}[ | |ℓ_{x,y} ∩ B| / |ℓ_{x,y}| - μ | > ε] ≤ (1/|𝔽| + λ) · μ/ε²`. (§4.3)

## Lemma 4.2

`S` is represented, as elsewhere in this library, by an index type `Y` together with a
`direction : Y → 𝔽^m` (`Y` need not be injective into `𝔽^m`; `finiteFieldSmallBias` only
constrains the *distribution* `direction _*(Unif Y)`, which is all the paper's `y ∈ S` uses).
The proof reduces to the Expander Mixing Lemma rather than repeating the paper's Fourier
computation (which is the same computation, carried out in `PCP.BSVW03.CayleyMixing`):

1. **Rescale the direction family.** `finiteFieldSmallBias_smul` shows that if `direction` is
   `λ`-biased then so is `fun y => c • direction y` for any nonzero scalar `c`. This is the
   algebraic fact that `G_S` and `G_{cS}` are isomorphic Cayley graphs (§4.3):
   rescaling a frequency vector `ξ ↦ c • ξ` is a bijection of nonzero frequencies, so `λ`-bias
   for one direction family transports to the other.
2. **Reindex the pair event.** The substitution `x' = x + a·y` is, for each fixed `y`, a
   bijection of `𝔽^m`; jointly over `(x, y)` it is `pairShiftEquiv`. Under this reindexing the
   event `(x + a·y ∈ B) ∧ (x + b·y ∈ B)` becomes `(x' ∈ B) ∧ (x' + (b - a)·y ∈ B)`, i.e. exactly
   the edge event of the Cayley graph `G_{(b-a)S}` with both endpoint sets equal to `B`.
3. **Apply the Expander Mixing Lemma.** `mixing_of_finiteFieldSmallBias` (Lemma 2.2) with `A = B`
   gives `|Pr[edge] - μ²| ≤ λ √(μ·μ) = λμ`, and dropping the lower side of the resulting two-sided
   bound gives Lemma 4.2's one-sided `≤ μ² + λμ`.

## Lemma 4.3

This is proved in `PCP.BGHSV04` as
`PCP.BGHSV04.finiteFieldLineEventDensity_deviation_le_of_smallBias`, by a different argument
from the paper's: it computes an aggregated line-variance bound
(`PCP.BGHSV04.finiteFieldLineEventDensity_variance_le_of_smallBias`) directly from a Fourier
estimate on how characters survive restriction to random lines, whereas the paper's proof
(§4.3) expands `Var[X] = ∑_a Var[X_a] + ∑_{a≠b} Cov[X_a, X_b]`, bounds the
diagonal terms by `μ` and the off-diagonal covariances by `λμ` using Lemma 4.2, and finishes with
Chebyshev. Both arguments reach the same bound `Var[X] ≤ |𝔽|·μ + |𝔽|²·λ·μ`; only the first is
formalized.

`sampling_lemma` below restates that result in the paper's wording. The two statements differ in
form only:

* The `PCP.BGHSV04` deviation event is `ε ≤ |·|` (probability of deviation *at least* `ε`), while
  the paper's is `|·| > ε` (deviation *strictly greater than* `ε`). The strict event is a subset
  of the `≤`-event (`x > ε → ε ≤ x`), so the bound for the `≤`-event implies the paper's
  (`eventProb_mono`).
* The RHS is `μ · (1/|𝔽| + λ) / ε²` in `PCP.BGHSV04` vs. `(1/|𝔽| + λ) · μ / ε²` in the paper;
  these are equal.

## Main results

* `finiteFieldSmallBias_smul` — rescaling a `λ`-biased direction family by a nonzero scalar
  preserves `λ`-bias.
* `pairShiftEquiv` — the bijection reindexing `x ↦ x + a • y` on the product sample space.
* `finiteFieldSmallBias_pairEventProb_le` — **BSVW Lemma 4.2**.
* `sampling_lemma` — **BSVW Lemma 4.3**, restated from
  `PCP.BGHSV04.finiteFieldLineEventDensity_deviation_le_of_smallBias`.
-/

namespace PCP.BSVW03
section

open PCP.MRLowDegree
open DHK
open scoped BigOperators
open Codes PCP.BGHSV04 Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-! ## Step 1: rescaling a `λ`-biased direction family -/

omit [DecidableEq F] in
/-- Dotting a frequency vector against a scalar multiple of a direction rescales the frequency
instead: `⟨ξ, c • v⟩ = ⟨c • ξ, v⟩`. The algebraic core behind `finiteFieldSmallBias_smul`. -/
theorem finiteFieldLinearAddChar_apply_smul_eq_smul_apply {m : ℕ}
    (c : F) (ξ v : Fin m → F) :
    finiteFieldLinearAddChar (F := F) ξ (c • v) =
      finiteFieldLinearAddChar (F := F) (c • ξ) v := by
  rw [finiteFieldLinearAddChar_smul_apply_dot c ξ v]
  show (AddChar.FiniteField.primitiveChar_to_Complex F)
      (finiteFieldDotAddMonoidHom ξ (c • v)) =
    (AddChar.FiniteField.primitiveChar_to_Complex F)
      (c * finiteFieldDotAddMonoidHom ξ v)
  congr 1
  unfold finiteFieldDotAddMonoidHom
  change (∑ i : Fin m, ξ i * (c • v) i) = c * ∑ i : Fin m, ξ i * v i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _hi => by ring

omit [Nonempty Y] [DecidableEq F] in
/-- **Rescaling preserves `λ`-bias.** If `direction` is `λ`-biased and `c ≠ 0`, then
`fun y => c • direction y` is `λ`-biased too: this is the isomorphism `G_S ≅ G_{cS}` of Cayley
graphs used implicitly in the paper's derivation of Lemma 4.2 from Lemma 2.2
(§4.3). -/
theorem finiteFieldSmallBias_smul {m : ℕ} (direction : Y → (Fin m → F)) {lambda : ℝ}
    (hbias : finiteFieldSmallBias direction lambda) {c : F} (hc : c ≠ 0) :
    finiteFieldSmallBias (fun y : Y => c • direction y) lambda := by
  intro ξ hξ
  have hξ' : c • ξ ≠ 0 := smul_ne_zero hc hξ
  have hpt : (fun y : Y => finiteFieldLinearAddChar (F := F) ξ (c • direction y)) =
      fun y : Y => finiteFieldLinearAddChar (F := F) (c • ξ) (direction y) :=
    funext fun y => finiteFieldLinearAddChar_apply_smul_eq_smul_apply c ξ (direction y)
  rw [hpt]
  exact hbias (c • ξ) hξ'

/-! ## Step 2: reindexing the pair event -/

/-- Jointly reindexing the sample `(x, y)` by `x ↦ x + a • direction y` is a bijection of the
product sample space, since it is a translation in `x` for each fixed `y`. -/
def pairShiftEquiv {m : ℕ} (a : F) (direction : Y → (Fin m → F)) :
    (Fin m → F) × Y ≃ (Fin m → F) × Y where
  toFun s := (s.1 + a • direction s.2, s.2)
  invFun s := (s.1 - a • direction s.2, s.2)
  left_inv s := by simp
  right_inv s := by simp

omit [DecidableEq F] [Nonempty Y] in
/-- Reindexing the two-point pair event by `pairShiftEquiv a direction` turns it into the
edge event of the Cayley graph on the rescaled direction family `(b - a) • direction`. -/
theorem avg_pair_propIndicator_eq_avg_shifted_propIndicator {m : ℕ}
    (direction : Y → (Fin m → F)) (B : (Fin m → F) → Prop) (a b : F) :
    Probability.avg (fun s : (Fin m → F) × Y =>
        Agreement.propIndicator (B (s.1 + a • direction s.2)) *
          Agreement.propIndicator (B (s.1 + b • direction s.2))) =
      Probability.avg (fun s : (Fin m → F) × Y =>
        Agreement.propIndicator (B s.1) *
          Agreement.propIndicator (B (s.1 + (b - a) • direction s.2))) := by
  conv_rhs => rw [← Probability.avg_equiv (pairShiftEquiv a direction)]
  apply Probability.avg_eq_of_const
  intro s
  have hshift : s.1 + a • direction s.2 + (b - a) • direction s.2 = s.1 + b • direction s.2 := by
    rw [add_assoc, ← add_smul]
    ring_nf
  simp only [pairShiftEquiv, Equiv.coe_fn_mk, hshift]

omit [DecidableEq F] [Nonempty Y] in
/-- The two-point pair event's probability is the average of the product of propositional
indicators (`eventProb` unfolded against a conjunction). -/
theorem eventProb_pair_eq_avg_mul_propIndicator {m : ℕ}
    (direction : Y → (Fin m → F)) (B : (Fin m → F) → Prop) (a b : F) :
    eventProb (fun s : (Fin m → F) × Y =>
        B (s.1 + a • direction s.2) ∧ B (s.1 + b • direction s.2)) =
      Probability.avg (fun s : (Fin m → F) × Y =>
        Agreement.propIndicator (B (s.1 + a • direction s.2)) *
          Agreement.propIndicator (B (s.1 + b • direction s.2))) := by
  classical
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro s
  by_cases h1 : B (s.1 + a • direction s.2) <;> by_cases h2 : B (s.1 + b • direction s.2) <;>
    simp [Agreement.propIndicator, h1, h2]

/-! ## Lemma 4.2 -/

omit [DecidableEq F] in
/-- **BSVW Lemma 4.2** (§4.3). For a `λ`-biased direction family `S = direction`
and any `B` of density `μ = eventProb B`, and any two *distinct* scalars `a ≠ b`, the probability
that a uniformly random line point `x + a·y` and `x + b·y` both land in `B` is at most
`μ² + λμ`. -/
theorem finiteFieldSmallBias_pairEventProb_le {m : ℕ}
    (direction : Y → (Fin m → F)) {lambda : ℝ} (hlam : 0 ≤ lambda)
    (hbias : finiteFieldSmallBias direction lambda)
    (B : (Fin m → F) → Prop) {a b : F} (hab : a ≠ b) :
    eventProb (fun s : (Fin m → F) × Y =>
        B (s.1 + a • direction s.2) ∧ B (s.1 + b • direction s.2)) ≤
      eventProb B ^ (2 : ℕ) + lambda * eventProb B := by
  classical
  set μ : ℝ := eventProb (Ω := Fin m → F) B with hμdef
  have hμnn : 0 ≤ μ := eventProb_nonneg B
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hbias' : finiteFieldSmallBias (fun y : Y => (b - a) • direction y) lambda :=
    finiteFieldSmallBias_smul direction hbias hc
  have hmix := mixing_of_finiteFieldSmallBias (fun y : Y => (b - a) • direction y) hlam hbias' B B
  rw [← hμdef, Real.sqrt_mul_self hμnn] at hmix
  calc eventProb (fun s : (Fin m → F) × Y =>
        B (s.1 + a • direction s.2) ∧ B (s.1 + b • direction s.2))
      = Probability.avg (fun s : (Fin m → F) × Y =>
          Agreement.propIndicator (B (s.1 + a • direction s.2)) *
            Agreement.propIndicator (B (s.1 + b • direction s.2))) :=
        eventProb_pair_eq_avg_mul_propIndicator direction B a b
    _ = Probability.avg (fun s : (Fin m → F) × Y =>
          Agreement.propIndicator (B s.1) *
            Agreement.propIndicator (B (s.1 + (b - a) • direction s.2))) :=
        avg_pair_propIndicator_eq_avg_shifted_propIndicator direction B a b
    _ ≤ μ * μ + lambda * μ := by
        have := (abs_le.mp hmix).2
        linarith
    _ = μ ^ (2 : ℕ) + lambda * μ := by ring

/-! ## Lemma 4.3 (the Sampling Lemma) -/

/-- **BSVW Lemma 4.3, the Sampling Lemma** (§4.3), restated in the paper's
wording from `PCP.BGHSV04.finiteFieldLineEventDensity_deviation_le_of_smallBias`. See the module
docstring for how the strict-deviation event and the RHS grouping are reconciled with the
`PCP.BGHSV04` statement. -/
theorem sampling_lemma {m : ℕ}
    (B : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) {lambda : ℝ}
    (hbias : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    {ε : ℝ} (hε_pos : 0 < ε) :
    eventProb (fun sample : Y × (Fin m → F) =>
        ε < |finiteFieldLineEventDensity (F := F) B direction sample - eventProb B|) ≤
      (1 / (Fintype.card F : ℝ) + lambda) * eventProb B / ε ^ (2 : ℕ) := by
  have hmono : eventProb (fun sample : Y × (Fin m → F) =>
      ε < |finiteFieldLineEventDensity (F := F) B direction sample - eventProb B|) ≤
      eventProb (fun sample : Y × (Fin m → F) =>
        ε ≤ |finiteFieldLineEventDensity (F := F) B direction sample - eventProb B|) :=
    eventProb_mono fun sample h => le_of_lt h
  have hbound := finiteFieldLineEventDensity_deviation_le_of_smallBias
    (F := F) B direction lambda hbias hlambda hε_pos
  calc eventProb (fun sample : Y × (Fin m → F) =>
        ε < |finiteFieldLineEventDensity (F := F) B direction sample - eventProb B|)
      ≤ eventProb (fun sample : Y × (Fin m → F) =>
          ε ≤ |finiteFieldLineEventDensity (F := F) B direction sample - eventProb B|) := hmono
    _ ≤ eventProb B * (1 / (Fintype.card F : ℝ) + lambda) / ε ^ (2 : ℕ) := hbound
    _ = (1 / (Fintype.card F : ℝ) + lambda) * eventProb B / ε ^ (2 : ℕ) := by ring

end

end
end PCP.BSVW03
