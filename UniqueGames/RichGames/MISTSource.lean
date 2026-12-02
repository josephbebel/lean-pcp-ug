import UniqueGames.RichGames.Influence
import Invariance.Mossel.LongCode.ProjectionBlock.MIST
import Invariance.Mossel.LongCode.ProjectionBlock.MixtureCorrelation
import Invariance.Mossel.LongCode.RealFourierBasis
import Invariance.Mossel.LongCode.InfluenceTranslation
import Invariance.Mossel.LongCode.BlockOneEnsemble
import Invariance.Mossel.LongCode.ProjectionBlock.ProductLaw
import Invariance.Mossel.LongCode.InfluenceMonotonicity
import Invariance.Mossel.MIST.ZeroCorrelation
import Gaussian.Borell.J.ProductDomination
import Gaussian.Borell.J.Symmetric

/-!
# Theorem 2.6 of TR19-141 from Mossel's Majority is Stablest theorem

This file proves Theorem 2.6 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141),
in the `Z_q` long-code setting (`mist_longCode_stability_core`), by instantiating the Majority is
Stablest (MIST) theorem of Mossel, *Gaussian bounds for noise correlation of functions*
(modules `Invariance.Mossel`). The module `UniqueGames.RichGames.MIST` restates it as
`mist_longCode_stability`.

The correlated space to which Mossel's theorem is applied is the one-coordinate `ρ`-noisy pair
`Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ`: `y` uniform on
`ZMod q` and `x` one `ρ`-noisy copy of `y`, which is exactly the law `⟨f, T_ρ g⟩` averages against
in each coordinate.  Four facts about it are needed.

* **The two marginals.**  `marginalRight_projectionBlockJointMass` and
  `marginalLeft_projectionBlockJointMass` identify them with the uniform laws on `ZMod q` resp. on
  the one-entry block `LongCodePoint q 1`, which carry complete real Fourier ensembles.
  The ensembles are then transported onto the marginals by `castEnsemble` (`mistEX`, `mistEY`).
* **The correlation.**  `maxCorrelation_projectionBlockJointMass_one`: the mixture bound at block
  size `1`, i.e. `√ρ`.  This is why the theorem below assumes `√ρ ≤ ρ'`.
* **The product law.**  `pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one`: the average
  over the `N`-fold tensor power of the pair is the long-code noise inner product `⟨f, T_ρ g⟩`.
* **The influence translation.**  `prefixCoefficientModel_lowDegreeInfluence_of_basis`: for
  any alphabet whose complete ensemble is the long-code real Fourier basis pulled back along a
  letter map, the coefficient-model influence `MultilinearCoefficientModel.lowDegreeInfluence`
  equals `UniqueGames.longCodeLowDegreeInfluence`.  Stated for a general letter map, it applies to
  both marginals: `φ = id` on the right, `φ x = x 0` on the left.

Mossel's tensor powers always have at least one coordinate, so `N = 0` is done separately,
from the Gaussian FKG bound `μν ≤ J_ρ(μ,ν)` (`mul_le_borellJ`).

The import closure of `Invariance.Mossel` includes `Slice.MarkovOp`, whose global
`notation "P" => markovOp` reserves `P` as notation.  The projection game in
`UniqueGames.RichGames.LongCodeReduction` is therefore named `Pg`.
-/

namespace UniqueGames.RichGames
open Gaussian


open scoped BigOperators

noncomputable section

/-! ## The two marginals of the correlated space -/

/-- Extensionality for `FiniteProbabilityMass`: the two side conditions are propositions, so the
weight determines the mass. -/
theorem finiteProbabilityMass_ext {Ω : Type*} [Fintype Ω]
    {μ ν : Probability.FiniteProbabilityMass Ω} (h : ∀ ω, μ.weight ω = ν.weight ω) : μ = ν := by
  cases μ; cases ν; congr 1; funext ω; exact h ω

/-- **The right marginal of Mossel's one-coordinate projection block is the uniform law on
`ZMod q`.**  So the complete `q`-ary real Fourier ensemble
`Invariance.Mossel.longCodeRealCompleteFourierEnsemble` can serve as the `EY` argument of the MIST
theorem. -/
theorem marginalRight_projectionBlockJointMass (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Invariance.Mossel.FiniteProbabilityMass.marginalRight
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)
      = Invariance.Mossel.FiniteProbabilityMass.longCodeValueUniformMass q := by
  refine finiteProbabilityMass_ext (fun y => ?_)
  show (∑ x : LongCodePoint q 1,
      ((1 : ℝ) / (q : ℝ)) * longCodeKernel (q := q) (R := 1) ρ
        (longCodeConstPoint (q := q) (R := 1) y) x)
    = ((Fintype.card (LongCodeValue q) : ℝ))⁻¹
  rw [← Finset.mul_sum, sum_longCodeKernel_eq_one]
  simp [ZMod.card]

/-- The complete `q`-ary real Fourier ensemble
`Invariance.Mossel.longCodeRealCompleteFourierEnsemble q`, as a complete finite orthonormal
ensemble for the right marginal of the one-coordinate projection block: the `EY` argument of
Mossel's MIST theorem, at `ZMod q`. -/
def mistRightEnsemble (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (i : ℕ) :
    Invariance.Mossel.CompleteFiniteOrthonormalEnsemble
        (Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq
          (fun _ : ℕ => Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ) i)
        (Invariance.Mossel.longCodeRealFourierBasisDim q) := by
  have h : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq
      (fun _ : ℕ => Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ) i
      = Invariance.Mossel.FiniteProbabilityMass.longCodeValueUniformMass q :=
    marginalRight_projectionBlockJointMass q hρ
  rw [h]
  exact Invariance.Mossel.longCodeRealCompleteFourierEnsemble q

/-- **The maximal correlation of the one-coordinate `ρ`-noisy pair is at most `√ρ`.**

This is Mossel's mixture bound `√(1 - (1-ρ)^m)` at block size `m = 1`.  The other available bound
for this space (`projectionBlockJointMass_maxCorrelationAtMost`, the Cheeger/atom bound
`1 - α²/2` with `α = (1-ρ)/q²`) is so close to `1` that `q · Γ_{ρ*}(1/q)` does not tend to `0`,
so it would not suffice for `exists_alphabet_gamma_le`. -/
theorem maxCorrelation_projectionBlockJointMass_one (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Invariance.Mossel.FiniteProbabilityMass.maxCorrelationAtMost
      (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ ⟨hρ0, hρ1⟩)
      (Real.sqrt ρ) := by
  have h := Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass_maxCorrelationAtMost_mixture
    (q := q) (m := 1) hρ0 hρ1
  simpa using h

/-! ## Transporting an ensemble along an equality of masses

Mossel's MIST theorem takes complete orthonormal ensembles for the marginals of the correlated
space, while the available ensembles are for the uniform laws those marginals equal.
The mass is an index of the type `CompleteFiniteOrthonormalEnsemble`, so the identification is a
transport; the `basis` field does not mention the mass, so the transport leaves it unchanged
(`castEnsemble_basis`). -/

/-- Transport a complete finite orthonormal ensemble along an equality of the underlying masses. -/
def castEnsemble {Ω : Type*} [Fintype Ω] {mdim : ℕ}
    {Pm Qm : Probability.FiniteProbabilityMass Ω} (h : Pm = Qm)
    (E : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Qm mdim) :
    Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Pm mdim :=
  cast (congrArg (fun R => Invariance.Mossel.CompleteFiniteOrthonormalEnsemble R mdim) h.symm) E

/-- Transport does not move the basis: the `basis` field's type does not mention the mass. -/
@[simp] theorem castEnsemble_basis {Ω : Type*} [Fintype Ω] {mdim : ℕ}
    {Pm Qm : Probability.FiniteProbabilityMass Ω} (h : Pm = Qm)
    (E : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Qm mdim)
    (a : Fin (mdim + 1)) (x : Ω) :
    (castEnsemble h E).ensemble.basis a x = E.ensemble.basis a x := by
  subst h
  rfl

/-! ## Uniform tensor-power weights -/

/-- If a mass is uniform with constant weight `c`, its `n`-fold tensor power has constant weight
`c ^ (n + 1)`. -/
theorem tensorPowerMass_weight_of_const {Ω : Type*} [Fintype Ω]
    (Pm : Probability.FiniteProbabilityMass Ω) (c : ℝ) (hc : ∀ x, Pm.weight x = c) :
    ∀ (n : ℕ) (z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n),
      (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z = c ^ (n + 1)
  | 0, z => by
      show Pm.weight z = c ^ (0 + 1)
      rw [zero_add, pow_one]
      exact hc z
  | n + 1, z => by
      have hrec := tensorPowerMass_weight_of_const Pm c hc n z.2
      show Pm.weight z.1 *
          (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z.2 = c ^ (n + 1 + 1)
      rw [hc, hrec]
      ring

/-- The uniform weight on `[q]^{n+1}`, written through the one-letter alphabet. -/
theorem inv_card_longCodeValue_pow {q : ℕ} [NeZero q] (n : ℕ) :
    ((Fintype.card (UniqueGames.LongCodeValue q) : ℝ)⁻¹) ^ (n + 1)
      = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹ := by
  rw [Invariance.Mossel.FiniteProbabilityMass.card_longCodePoint q n, ← inv_pow]

/-! ## The influence translation, for any ensemble whose basis is the long-code real basis

The module `Invariance.Mossel.LongCode.InfluenceTranslation` proves this for the right marginal,
whose alphabet is `ZMod q`.  The left marginal of `projectionBlockJointMass q 1 ρ` is the
one-entry block `LongCodePoint q 1`, so the same computation is needed there.  It is done once
here, for an arbitrary alphabet `Ω` equipped with

* a letter map `φ : Ω → ZMod q` under which the ensemble basis is the long-code real basis;
* a flattening `e` of the `n`-fold tensor power onto `[q]^{n+1}` induced coordinatewise by `φ`;
* uniformity of the tensor-power mass.

Both marginals satisfy these: on the right with `φ = id`, on the left with `φ x = x 0`. -/

/-- The tensor coefficient of a coefficient model built from a long-code-real basis is the
`Fin`-indexed real tensor Fourier coefficient of the flattened function. -/
theorem coefficientModel_coeff_of_basis
    {Ω : Type*} [Fintype Ω] {Pm : Probability.FiniteProbabilityMass Ω}
    {q n : ℕ} [NeZero q]
    (E : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Pm (Invariance.Mossel.longCodeRealFourierBasisDim q))
    (φ : Ω → UniqueGames.LongCodeValue q)
    (hbasis : ∀ a x, E.ensemble.basis a x = Invariance.Mossel.longCodeRealFourierBasis (q := q) a (φ x))
    (e : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n
          ≃ UniqueGames.LongCodePoint q (n + 1))
    (he : ∀ z j, e z j
        = φ (Invariance.Mossel.FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n z j))
    (hw : ∀ z, (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z
        = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹)
    (h : UniqueGames.LongCodeRealFunc q (n + 1))
    (σ : Invariance.Mossel.MultiIndex (n + 1) (Invariance.Mossel.longCodeRealFourierBasisDim q)) :
    (E.coefficientModel n (fun z => h (e z))).coeff σ
      = Invariance.Mossel.longCodeRealTensorCoeff (q := q) (R := n + 1) h σ := by
  classical
  set c : ℝ := ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹ with hc
  set a₀ := (Invariance.Mossel.FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
      (Fin (Invariance.Mossel.longCodeRealFourierBasisDim q + 1)) n).symm σ with ha₀
  have hbprod : ∀ z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n,
      E.ensemble.tensorBasis n a₀ z
        = ∏ j : Fin (n + 1), Invariance.Mossel.longCodeRealFourierBasis (q := q) (σ j) (e z j) := by
    intro z
    rw [E.ensemble.tensorBasis_eq_prod n a₀ z]
    refine Finset.prod_congr rfl ?_
    intro j _hj
    rw [hbasis, ← he z j, ha₀, Equiv.apply_symm_apply]
  calc (E.coefficientModel n (fun z => h (e z))).coeff σ
      = ∑ z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n,
          (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z *
            (h (e z) * E.ensemble.tensorBasis n a₀ z) := rfl
    _ = ∑ z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n,
          c * (h (e z) *
            ∏ j : Fin (n + 1), Invariance.Mossel.longCodeRealFourierBasis (q := q) (σ j) (e z j)) := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [hw z, hbprod z]
    _ = c * ∑ z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n,
          (h (e z) *
            ∏ j : Fin (n + 1), Invariance.Mossel.longCodeRealFourierBasis (q := q) (σ j) (e z j)) := by
        rw [Finset.mul_sum]
    _ = c * ∑ x : UniqueGames.LongCodePoint q (n + 1),
          (h x * ∏ j : Fin (n + 1), Invariance.Mossel.longCodeRealFourierBasis (q := q) (σ j) (x j)) := by
        refine congrArg (fun t => c * t) ?_
        exact e.sum_comp
          (fun x : UniqueGames.LongCodePoint q (n + 1) =>
            h x * ∏ j : Fin (n + 1), Invariance.Mossel.longCodeRealFourierBasis (q := q) (σ j) (x j))
    _ = Invariance.Mossel.longCodeRealTensorCoeff (q := q) (R := n + 1) h σ := rfl

/-- **The influence translation, general form.**  Under the hypotheses of
`coefficientModel_coeff_of_basis`, the low-degree influence of Mossel's coefficient model equals
the long-code low-degree influence of the flattened function. -/
theorem coefficientModel_lowDegreeInfluence_of_basis
    {Ω : Type*} [Fintype Ω] {Pm : Probability.FiniteProbabilityMass Ω}
    {q n : ℕ} [NeZero q]
    (E : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Pm (Invariance.Mossel.longCodeRealFourierBasisDim q))
    (φ : Ω → UniqueGames.LongCodeValue q)
    (hbasis : ∀ a x, E.ensemble.basis a x = Invariance.Mossel.longCodeRealFourierBasis (q := q) a (φ x))
    (e : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n
          ≃ UniqueGames.LongCodePoint q (n + 1))
    (he : ∀ z j, e z j
        = φ (Invariance.Mossel.FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n z j))
    (hw : ∀ z, (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z
        = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹)
    (d : ℕ) (h : UniqueGames.LongCodeRealFunc q (n + 1)) (i : Fin (n + 1)) :
    (E.coefficientModel n (fun z => h (e z))).lowDegreeInfluence d i
      = UniqueGames.longCodeLowDegreeInfluence (q := q) (R := n + 1) d h i := by
  classical
  rw [← Invariance.Mossel.sum_sq_longCodeRealTensorCoeff_lowDegreeActive_eq_longCodeLowDegreeInfluence
    (q := q) (R := n + 1) d h i, Finset.sum_filter]
  unfold Invariance.Mossel.MultilinearCoefficientModel.lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  have hcoeff :
      (E.coefficientModel n (fun z => h (e z))).coeffSq σ
        = (Invariance.Mossel.longCodeRealTensorCoeff (q := q) (R := n + 1) h σ) ^ (2 : ℕ) := by
    unfold Invariance.Mossel.MultilinearCoefficientModel.coeffSq
    rw [coefficientModel_coeff_of_basis E φ hbasis e he hw h σ]
  have hdeg :
      (E.coefficientModel n (fun z => h (e z))).degree σ
        = (Finset.univ.filter (fun j : Fin (n + 1) => σ j ≠ 0)).card := rfl
  rw [hdeg, hcoeff]

/-- The influence translation for the prefix coefficient model, the form in which Mossel's MIST
theorem states its influence hypotheses. -/
theorem prefixCoefficientModel_lowDegreeInfluence_of_basis
    {Ω : Type*} [Fintype Ω] {Pm : Probability.FiniteProbabilityMass Ω}
    {q n : ℕ} [NeZero q]
    (E : Invariance.Mossel.CompleteFiniteOrthonormalEnsemble Pm (Invariance.Mossel.longCodeRealFourierBasisDim q))
    (φ : Ω → UniqueGames.LongCodeValue q)
    (hbasis : ∀ a x, E.ensemble.basis a x = Invariance.Mossel.longCodeRealFourierBasis (q := q) a (φ x))
    (e : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType Ω n
          ≃ UniqueGames.LongCodePoint q (n + 1))
    (he : ∀ z j, e z j
        = φ (Invariance.Mossel.FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n z j))
    (hw : ∀ z, (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass Pm n).weight z
        = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹)
    (d : ℕ) (h : UniqueGames.LongCodeRealFunc q (n + 1)) (i : Fin (n + 1)) :
    (Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun _ : ℕ => E) n (fun z => h (e z))).lowDegreeInfluence d i
      = UniqueGames.longCodeLowDegreeInfluence (q := q) (R := n + 1) d h i := by
  rw [Invariance.Mossel.prefixCoefficientModel_const_eq_coefficientModel]
  exact coefficientModel_lowDegreeInfluence_of_basis E φ hbasis e he hw d h i

/-! ## The two complete ensembles of the one-coordinate `ρ`-noisy pair -/

/-- **The left marginal of Mossel's one-coordinate projection block is the uniform law on the
one-entry block `LongCodePoint q 1`.** -/
theorem marginalLeft_projectionBlockJointMass (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Invariance.Mossel.FiniteProbabilityMass.marginalLeft
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)
      = Invariance.Mossel.longCodeBlockOneUniformMass q :=
  finiteProbabilityMass_ext fun x =>
    Invariance.Mossel.FiniteProbabilityMass.marginalLeft_projectionBlockJointMass_one_weight q hρ x

/-- **The `EX` argument of Mossel's MIST theorem**: the complete real long-code Fourier ensemble
on the one-entry block, transported onto the left marginal. -/
def mistEX (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Invariance.Mossel.CompleteFiniteOrthonormalEnsemble
      (Invariance.Mossel.FiniteProbabilityMass.marginalLeft
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ))
      (Invariance.Mossel.longCodeRealFourierBasisDim q) :=
  castEnsemble (marginalLeft_projectionBlockJointMass q hρ)
    (Invariance.Mossel.longCodeBlockOneRealCompleteFourierEnsemble q)

/-- **The `EY` argument of Mossel's MIST theorem**: `mistRightEnsemble` transported onto the right
marginal. -/
def mistEY (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Invariance.Mossel.CompleteFiniteOrthonormalEnsemble
      (Invariance.Mossel.FiniteProbabilityMass.marginalRight
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ))
      (Invariance.Mossel.longCodeRealFourierBasisDim q) :=
  castEnsemble (marginalRight_projectionBlockJointMass q hρ)
    (Invariance.Mossel.longCodeRealCompleteFourierEnsemble q)

theorem mistEX_basis (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (a : Fin (Invariance.Mossel.longCodeRealFourierBasisDim q + 1))
    (x : UniqueGames.LongCodePoint q 1) :
    (mistEX q hρ).ensemble.basis a x
      = Invariance.Mossel.longCodeRealFourierBasis (q := q) a (x 0) := by
  rw [mistEX, castEnsemble_basis]
  rfl

theorem mistEY_basis (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (a : Fin (Invariance.Mossel.longCodeRealFourierBasisDim q + 1))
    (y : UniqueGames.LongCodeValue q) :
    (mistEY q hρ).ensemble.basis a y = Invariance.Mossel.longCodeRealFourierBasis (q := q) a y := by
  rw [mistEY, castEnsemble_basis]
  rfl

theorem tensorPowerMass_marginalLeft_weight (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (n : ℕ)
    (z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType
          (UniqueGames.LongCodePoint q 1) n) :
    (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass
        (Invariance.Mossel.FiniteProbabilityMass.marginalLeft
          (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)) n).weight z
      = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹ := by
  have hc : ∀ x,
      (Invariance.Mossel.FiniteProbabilityMass.marginalLeft
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)).weight x
        = ((Fintype.card (UniqueGames.LongCodeValue q) : ℝ))⁻¹ := by
    intro x
    rw [marginalLeft_projectionBlockJointMass q hρ]
    exact Invariance.Mossel.longCodeBlockOneUniformMass_weight q x
  rw [tensorPowerMass_weight_of_const _ _ hc n z, inv_card_longCodeValue_pow]

theorem tensorPowerMass_marginalRight_weight (q : ℕ) [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (n : ℕ)
    (z : Invariance.Mossel.FiniteProbabilityMass.NonemptyTensorPowerType
          (UniqueGames.LongCodeValue q) n) :
    (Invariance.Mossel.FiniteProbabilityMass.tensorPowerMass
        (Invariance.Mossel.FiniteProbabilityMass.marginalRight
          (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)) n).weight z
      = ((Fintype.card (UniqueGames.LongCodePoint q (n + 1)) : ℝ))⁻¹ := by
  have hc : ∀ x,
      (Invariance.Mossel.FiniteProbabilityMass.marginalRight
        (Invariance.Mossel.FiniteProbabilityMass.projectionBlockJointMass q 1 ρ hρ)).weight x
        = ((Fintype.card (UniqueGames.LongCodeValue q) : ℝ))⁻¹ := by
    intro x
    rw [marginalRight_projectionBlockJointMass q hρ]
    exact Invariance.Mossel.FiniteProbabilityMass.longCodeValueUniformMass_weight x
  rw [tensorPowerMass_weight_of_const _ _ hc n z, inv_card_longCodeValue_pow]

/-! ## Marginals of a pair average, and the noise operator's elementary identities -/

theorem pairAvg_one_right {X Y : Type*} [Fintype X] [Fintype Y]
    (Pm : Probability.FiniteProbabilityMass (X × Y)) (F : X → ℝ) :
    Invariance.Mossel.FiniteProbabilityMass.pairAvg Pm F (fun _ => 1)
      = (Invariance.Mossel.FiniteProbabilityMass.marginalLeft Pm).avg F := by
  classical
  show (∑ p : X × Y, Pm.weight p * (F p.1 * 1)) = ∑ x : X, (∑ y : Y, Pm.weight (x, y)) * F x
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem pairAvg_one_left {X Y : Type*} [Fintype X] [Fintype Y]
    (Pm : Probability.FiniteProbabilityMass (X × Y)) (G : Y → ℝ) :
    Invariance.Mossel.FiniteProbabilityMass.pairAvg Pm (fun _ => 1) G
      = (Invariance.Mossel.FiniteProbabilityMass.marginalRight Pm).avg G := by
  classical
  show (∑ p : X × Y, Pm.weight p * (1 * G p.2)) = ∑ y : Y, (∑ x : X, Pm.weight (x, y)) * G y
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem longCodeKernel_symm {q R : ℕ} [NeZero q] (ρ : ℝ)
    (x y : UniqueGames.LongCodePoint q R) :
    UniqueGames.longCodeKernel (q := q) (R := R) ρ x y
      = UniqueGames.longCodeKernel (q := q) (R := R) ρ y x :=
  Finset.prod_congr rfl fun i _ =>
    Invariance.Mossel.FiniteProbabilityMass.longCodeCoordKernel_symm ρ (x i) (y i)

/-- `T_ρ` preserves the uniform average. -/
theorem avg_longCodeNoise {q R : ℕ} [NeZero q] (ρ : ℝ)
    (g : UniqueGames.LongCodeRealFunc q R) :
    Probability.avg (UniqueGames.longCodeNoise (q := q) (R := R) ρ g) = Probability.avg g := by
  classical
  unfold Probability.avg
  refine congrArg (fun t : ℝ => t / (Fintype.card (UniqueGames.LongCodePoint q R) : ℝ)) ?_
  calc (∑ x : UniqueGames.LongCodePoint q R,
          UniqueGames.longCodeNoise (q := q) (R := R) ρ g x)
      = ∑ x : UniqueGames.LongCodePoint q R, ∑ y : UniqueGames.LongCodePoint q R,
          UniqueGames.longCodeKernel (q := q) (R := R) ρ x y * g y := rfl
    _ = ∑ y : UniqueGames.LongCodePoint q R, ∑ x : UniqueGames.LongCodePoint q R,
          UniqueGames.longCodeKernel (q := q) (R := R) ρ x y * g y := Finset.sum_comm
    _ = ∑ y : UniqueGames.LongCodePoint q R, g y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hsym : ∀ x : UniqueGames.LongCodePoint q R,
            UniqueGames.longCodeKernel (q := q) (R := R) ρ x y * g y
              = UniqueGames.longCodeKernel (q := q) (R := R) ρ y x * g y :=
          fun x => by rw [longCodeKernel_symm]
        rw [Finset.sum_congr rfl (fun x _ => hsym x), ← Finset.sum_mul,
          UniqueGames.sum_longCodeKernel_eq_one, one_mul]

/-- `T_ρ 1 = 1`. -/
theorem longCodeNoise_const_one {q R : ℕ} [NeZero q] (ρ : ℝ) :
    UniqueGames.longCodeNoise (q := q) (R := R) ρ (fun _ => 1)
      = fun _ : UniqueGames.LongCodePoint q R => (1 : ℝ) := by
  funext x
  show (∑ y : UniqueGames.LongCodePoint q R,
      UniqueGames.longCodeKernel (q := q) (R := R) ρ x y * 1) = 1
  simpa using UniqueGames.sum_longCodeKernel_eq_one (q := q) (R := R) ρ x

theorem longCodeInner_one_left {q R : ℕ} [NeZero q]
    (u : UniqueGames.LongCodeRealFunc q R) :
    UniqueGames.longCodeInner (q := q) (R := R) (fun _ => 1) u = Probability.avg u :=
  UniqueGames.avg_congr fun x => one_mul (u x)

theorem longCodeInner_one_right {q R : ℕ} [NeZero q]
    (u : UniqueGames.LongCodeRealFunc q R) :
    UniqueGames.longCodeInner (q := q) (R := R) u (fun _ => 1) = Probability.avg u :=
  UniqueGames.avg_congr fun x => mul_one (u x)

/-- The full influence dominates every low-degree influence: every character on `[q]^R` has
degree at most `R`. -/
theorem longCodeLowDegreeInfluence_le_influence {q R : ℕ} [NeZero q] (d : ℕ)
    (h : UniqueGames.LongCodeRealFunc q R) (i : Fin R) :
    UniqueGames.longCodeLowDegreeInfluence (q := q) (R := R) d h i
      ≤ longCodeInfluence (q := q) h i := by
  classical
  unfold longCodeInfluence UniqueGames.longCodeLowDegreeInfluence
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun α _ _ => Complex.normSq_nonneg _)
  intro α hα
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
  exact ⟨hα.1, longCodeDegree_le α⟩

/-- The uniform average of a `[0,1]`-valued function lies in `[0,1]`. -/
theorem avg_mem_Icc_of_mem_Icc {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Probability.avg f ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum0 : (0 : ℝ) ≤ ∑ x : α, f x :=
    Finset.sum_nonneg fun x _ => (hf x).1
  have hsum1 : (∑ x : α, f x) ≤ (Fintype.card α : ℝ) := by
    calc (∑ x : α, f x) ≤ ∑ _x : α, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hf x).2
      _ = (Fintype.card α : ℝ) := by simp
  constructor
  · exact div_nonneg hsum0 hcard.le
  · exact (div_le_one hcard).mpr hsum1

/-! ## Theorem 2.6 of TR19-141 in the `Z_m` long-code setting -/

open Invariance.Mossel Invariance.Mossel.FiniteProbabilityMass Invariance.Mossel.CompleteFiniteOrthonormalEnsemble in
/-- **Theorem 2.6 of TR19-141 (Majority is Stablest), in the `Z_m` long-code setting.**

For every alphabet size `q`, correlation `0 ≤ ρ < 1`, parameter `ρ'` with `√ρ ≤ ρ' < 1`, and
error `ε > 0`, there is an influence threshold `τ > 0` such that any two `[0,1]`-valued
functions on `[q]^N` all of whose influences are at most `τ` satisfy

`⟨f, T_ρ g⟩ ≤ Γ_{ρ'}(E[f], E[g]) + ε`.

Here `√ρ` bounds the maximal correlation of the `q`-ary `ρ`-noise pair.

For `N ≥ 1` this is Mossel's Majority is Stablest theorem
`mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix` at the one-coordinate
projection block `projectionBlockJointMass q 1 ρ`, whose right marginal is uniform on `Z_q` and
whose left coordinate is one `ρ`-noisy copy of it, combined with the product law
(`pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one`), the influence translation
(`prefixCoefficientModel_lowDegreeInfluence_of_basis`, applied to both marginals), and the two
complete ensembles (`mistEX`, `mistEY`). For `N = 0` it is the Gaussian FKG bound
`mul_le_borellJ`.

`√ρ` rather than `ρ` appears because the maximal-correlation bound used for this space is the
mixture bound `√(1-(1-ρ)^m)`, which at block size `1` is `√ρ`; the sharp value `ρ` would need the
exact spectrum of the `q`-ary noise kernel, and `√ρ < 1` is all §5.2 needs. -/
theorem mist_longCode_stability_core (q : ℕ) [NeZero q] {ρ ρ' ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcorr : Real.sqrt ρ ≤ ρ') (hρ'1 : ρ' < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (N : ℕ) (f g : UniqueGames.LongCodeRealFunc q N),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
        (∀ j : Fin N, longCodeInfluence (q := q) f j ≤ τ) →
        (∀ j : Fin N, longCodeInfluence (q := q) g j ≤ τ) →
        UniqueGames.longCodeInner (q := q) f
            (UniqueGames.longCodeNoise (q := q) ρ g)
          ≤ Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg f) (Probability.avg g) + ε := by
  classical
  have hρ01 : (0 : ℝ) ≤ ρ ∧ ρ ≤ 1 := ⟨hρ0, hρ1.le⟩
  have hρ'0 : (0 : ℝ) ≤ ρ' := le_trans (Real.sqrt_nonneg ρ) hcorr
  have hρ'sq : ρ' ^ 2 ≤ 1 := by nlinarith
  obtain ⟨τ, hτ0, _hτhalf, hconc⟩ :=
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ01)
      (fun _ : ℕ => mistEX q hρ01) (fun _ : ℕ => mistEY q hρ01)
      (projectionBlockMistAtomLower_pos hρ1)
      (projectionBlockMistAtomLower_le_half q 1 ρ)
      hρ'0 hρ'1 hε
      (fun _ => projectionBlockJointMass_nonzeroAtomMassAtLeast_mistAtomLower hρ0 hρ1.le)
      (fun _ => maxCorrelationAtMost_mono
        (maxCorrelation_projectionBlockJointMass_one q hρ0 hρ1.le) hcorr)
  refine ⟨τ, hτ0, ?_⟩
  intro N
  cases N with
  | zero =>
      -- There are no coordinates, so `T_ρ` is the identity on constants and the test value is
      -- the product of the two means.  Mossel's tensor powers have at least one coordinate, so
      -- this case is done directly, from the Gaussian FKG bound `μν ≤ J_{ρ'}(μ,ν)`.
      intro f g hf hg _hIf _hIg
      have hcard : Fintype.card (UniqueGames.LongCodePoint q 0) = 1 := by
        simp
      have hcardR : ((Fintype.card (UniqueGames.LongCodePoint q 0) : ℝ)) = 1 := by
        rw [hcard]; norm_num
      have hker : ∀ x y : UniqueGames.LongCodePoint q 0,
          UniqueGames.longCodeKernel (q := q) (R := 0) ρ x y = 1 := by
        intro x y
        simp [UniqueGames.longCodeKernel]
      have h1 : ∀ x : UniqueGames.LongCodePoint q 0,
          UniqueGames.longCodeNoise (q := q) (R := 0) ρ g x
            = ∑ y : UniqueGames.LongCodePoint q 0, g y := by
        intro x
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hker x y, one_mul]
      have hval : UniqueGames.longCodeInner (q := q) (R := 0) f
            (UniqueGames.longCodeNoise (q := q) (R := 0) ρ g)
          = Probability.avg f * Probability.avg g := by
        show (∑ x : UniqueGames.LongCodePoint q 0,
                f x * UniqueGames.longCodeNoise (q := q) (R := 0) ρ g x)
              / (Fintype.card (UniqueGames.LongCodePoint q 0) : ℝ)
            = ((∑ x : UniqueGames.LongCodePoint q 0, f x)
                / (Fintype.card (UniqueGames.LongCodePoint q 0) : ℝ)) *
              ((∑ y : UniqueGames.LongCodePoint q 0, g y)
                / (Fintype.card (UniqueGames.LongCodePoint q 0) : ℝ))
        have h2 : ∀ x : UniqueGames.LongCodePoint q 0,
            f x * UniqueGames.longCodeNoise (q := q) (R := 0) ρ g x
              = f x * ∑ y : UniqueGames.LongCodePoint q 0, g y :=
          fun x => by rw [h1 x]
        rw [hcardR, div_one, div_one, div_one, Finset.sum_congr rfl (fun x _ => h2 x),
          ← Finset.sum_mul]
      have hμ := avg_mem_Icc_of_mem_Icc f hf
      have hν := avg_mem_Icc_of_mem_Icc g hg
      rw [hval]
      rcases eq_or_lt_of_le hρ'0 with h0 | h0
      · rw [← h0, Invariance.Mossel.stabThrMax₂_zero hμ hν]
        linarith
      · have hFKG : Probability.avg f * Probability.avg g ≤ borellJ (Probability.avg f) (Probability.avg g) ρ' :=
          mul_le_borellJ hμ hν ⟨h0, hρ'1⟩
        have hEq : Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg f) (Probability.avg g)
            = borellJ (Probability.avg f) (Probability.avg g) ρ' := rfl
        rw [hEq]
        linarith
  | succ n =>
      intro f g hf hg hIf hIg
      -- the two flattenings
      have hIcc : PairFunctionsMemIccLeftRight
          (X := UniqueGames.LongCodePoint q 1) (Y := UniqueGames.LongCodeValue q) (N := n)
          (fun z => g (blockOneLeftEquiv q n z))
          (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z)) :=
        ⟨fun z => hg _, fun z => hf _⟩
      have hinf : MistPaperLowDegreeInfluence
          (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ01)
          (fun _ : ℕ => mistEX q hρ01) (fun _ : ℕ => mistEY q hρ01)
          n (projectionBlockMistAtomLower q 1 ρ) τ
          (fun z => g (blockOneLeftEquiv q n z))
          (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z)) := by
        intro i
        refine max_le ?_ ?_
        · have hEq := prefixCoefficientModel_lowDegreeInfluence_of_basis (mistEX q hρ01)
            (fun x : UniqueGames.LongCodePoint q 1 => x 0) (mistEX_basis q hρ01)
            (blockOneLeftEquiv q n) (fun _ _ => rfl)
            (tensorPowerMass_marginalLeft_weight q hρ01 n)
            (mistPaperLowDegreeCutoff (projectionBlockMistAtomLower q 1 ρ) τ) g i
          exact le_trans (le_of_eq hEq)
            (le_trans (longCodeLowDegreeInfluence_le_influence _ g i) (hIg i))
        · have hEq := prefixCoefficientModel_lowDegreeInfluence_of_basis (mistEY q hρ01)
            (fun y : UniqueGames.LongCodeValue q => y) (mistEY_basis q hρ01)
            (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n) (fun _ _ => rfl)
            (tensorPowerMass_marginalRight_weight q hρ01 n)
            (mistPaperLowDegreeCutoff (projectionBlockMistAtomLower q 1 ρ) τ) f i
          exact le_trans (le_of_eq hEq)
            (le_trans (longCodeLowDegreeInfluence_le_influence _ f i) (hIf i))
      have key := (hconc n
        (fun z => g (blockOneLeftEquiv q n z))
        (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z))
        hIcc hinf).2
      -- the product law, at the pair and at the two marginals
      have hLHS : pairAvg (mistPaperPairSource
              (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ01) n)
            (fun z => g (blockOneLeftEquiv q n z))
            (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z))
          = UniqueGames.longCodeInner (q := q) (R := n + 1) f
              (UniqueGames.longCodeNoise (q := q) (R := n + 1) ρ g) := by
        have h := pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one q n hρ01
          (fun z => g (blockOneLeftEquiv q n z))
          (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z))
        simp only [Equiv.apply_symm_apply] at h
        exact h
      have hML : (marginalLeft (mistPaperPairSource
              (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ01) n)).avg
            (fun z => g (blockOneLeftEquiv q n z))
          = Probability.avg g := by
        have h := pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one q n hρ01
          (fun z => g (blockOneLeftEquiv q n z)) (fun _ => (1 : ℝ))
        simp only [Equiv.apply_symm_apply] at h
        rw [longCodeInner_one_left, avg_longCodeNoise ρ (fun x => g x)] at h
        rw [← pairAvg_one_right]
        exact h
      have hMR : (marginalRight (mistPaperPairSource
              (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ01) n)).avg
            (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z))
          = Probability.avg f := by
        have h := pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one q n hρ01
          (fun _ => (1 : ℝ))
          (fun z => f (nonemptyTensorPowerFinEquiv (UniqueGames.LongCodeValue q) n z))
        simp only [Equiv.apply_symm_apply] at h
        rw [longCodeNoise_const_one, longCodeInner_one_right] at h
        rw [← pairAvg_one_left]
        exact h
      rw [hLHS, hML, hMR] at key
      have hsymm : Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg g) (Probability.avg f)
          = Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg f) (Probability.avg g) :=
        borellJ_symmetric (Probability.avg g) (Probability.avg f) ρ' hρ'sq
      rw [hsymm] at key
      exact key


end

end UniqueGames.RichGames
