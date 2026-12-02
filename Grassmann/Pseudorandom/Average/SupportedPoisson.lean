import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Fourier.Pullback

/-!
# TR18-006 Lemma 7.2: supported four-copy Poisson summation

`notes/Grassmann.Pseudorandom/20260805f.md` (Q13) supplies the mechanism that the
five earlier audit rounds had confirmed the *shape* of but not the substance
of.  The named frontier this file was originally written against,
`MainTheorem.Eq30.sourceSharedSupportNormalForm_eq_jointDualPrimalNormalForm`,
and its planned companion `termOneTargetCoordinates_parametrize_
supportedDualFiber`, were superseded — Lemma 7.2 was ultimately closed by a
different route (see `COMPLETION.md`).  What survives here is the genuine,
reusable finite-Fourier theorem `supportedFourPullbackPoisson` below, proved
`sorry`-free and consumed directly by `SourceCompositeLinearity.lean` and
`ElevenVariableFold.lean`.

## The identity (★)

Let `U` be the source physical parameter space (`HVertex ι V` below). For
fixed `shared`, four linear maps `Φᵢ : U → Zᵢ` produce the four points
`pt1,…,pt4`; here `Zᵢ = HVertex κᵢ V` and `Φᵢ` is represented, TR18-006
Definition 2.12 style, by its *transpose* `Aᵢ : (κᵢ → F2) →ₗ[F2] (ι → F2)`
acting via `tupleLinearMapAction`. `R : U → E` (similarly `E = HVertex τ V`,
transpose `R : (τ → F2) →ₗ[F2] (ι → F2)`) bundles the eight private/residual
readouts whose vanishing is represented by
`termOnePrivateResidualOrthogonalityProduct`. The three surviving shared
`(W,Y,D)` characters define a character `χ_ρshared` on `U`. For arbitrary
`Gᵢ : Zᵢ → ℝ`, `20260805f.md` states

```text
E_{u∈U}[ χ_ρshared(u) · (Σ_{η∈E*} χ_η(Ru)) · ∏ᵢ Gᵢ(Φᵢ u) ]
  = Σ_{η∈E*} Σ_{ξᵢ∈Zᵢ* : Φ₁*ξ₁ + Φ₂*ξ₂ + Φ₃*ξ₃ + Φ₄*ξ₄ = ρ_shared + R*η} ∏ᵢ Ĝᵢ(ξᵢ)     (★)
```

and its four-line proof: (1) Fourier-expand each `Gᵢ`; (2) pull each
character through `Φᵢ`, replacing `ξᵢ` by `Φᵢ*ξᵢ`; (3) multiply by the shared
and support characters; (4) average over `U`, so orthogonality leaves
precisely the displayed affine dual equation.

The explicit `η`-sum is kept rather than collapsed via surjectivity of `R`
into `|E| · 1_{Ru=0}`: per the audit this "automatically preserves any fiber
multiplicity" and is the safer route in Lean. `E`/the map `R` are completely
arbitrary (no surjectivity, no coordinate-tail assumption on its "kernel"),
matching `AGENTS.md:664-669`'s prohibition on modelling the residual static
fiber as a coordinate tail; the Python validation in `20260805f.md` exercised
exactly this generality (`K = span{110,011} ≤ F₂³`, a non-coordinate kernel).

## Proof architecture in this file

* `sum_indicator_convolution_pair_eq_indicator_pair` is the purely
  combinatorial finite-carrier reindex used to fold two independent
  dual-frequency fiber sums (one per pair of factors) into a single fiber
  sum over the combined frequency. It is the finite algebra underlying
  audit steps (1)-(2) once two pullbacks have already been combined.
* `fourierCoeff_mul_mul_tupleLinearMapAction_eq_sum_quad_if` is audit steps
  (1)-(2) themselves: the Fourier coefficient of a product of four
  tuple-coordinate pullbacks `G₁∘Φ₁ * G₂∘Φ₂ * G₃∘Φ₃ * G₄∘Φ₄` at an arbitrary
  target frequency `S`, expressed as the sum of `∏ Ĝᵢ(ξᵢ)` over the affine
  fiber `Φ₁*ξ₁+Φ₂*ξ₂+Φ₃*ξ₃+Φ₄*ξ₄ = S`. It generalizes the existing
  two-factor `fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if`
  (`FourierPullback.lean`) to four factors by applying it twice and folding
  the two resulting fiber sums with the reindex above.
* `supportedFourPullbackPoisson` is (★) itself: audit steps (3)-(4). Step
  (3) is character multiplicativity (`hCharacter_add`,
  `hCharacter_tupleLinearMapAction`) identifying
  `χ_ρshared(u) · χ_η(Ru) = χ_{ρshared + R*η}(u)`; step (4) is literally the
  definition of `fourierCoeff` (a single average against a character) plus
  `Probability.avg_sum_comm` to move the finite `η`-sum outside the average.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open scoped BigOperators

universe u v

/--
Finite-carrier reindex folding two independent dual-frequency fiber sums into
a single fiber sum over the combined target frequency `S`. This is the
algebraic core of combining two `fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if`-
style fiber sums (one per pair of `supportedFourPullbackPoisson`'s four
factors) after the two-factor same-domain convolution
`fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add` has already
introduced the shared intermediate frequency `S'`.
-/
theorem sum_indicator_convolution_pair_eq_indicator_pair
    {σ τ : Type*} [Fintype σ] [Fintype τ]
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (c1 : σ → ℝ) (c2 : τ → ℝ) (f1 : σ → ι → V) (f2 : τ → ι → V) (S : ι → V) :
    (∑ S' : ι → V,
        (∑ s : σ, c1 s * (if f1 s = S' then 1 else 0)) *
          (∑ t : τ, c2 t * (if f2 t = (fun i => S i + S' i) then 1 else 0))) =
      ∑ s : σ, ∑ t : τ,
        c1 s * c2 t * (if (fun i => f1 s i + f2 t i) = S then 1 else 0) := by
  classical
  calc
    (∑ S' : ι → V,
        (∑ s : σ, c1 s * (if f1 s = S' then 1 else 0)) *
          (∑ t : τ, c2 t * (if f2 t = (fun i => S i + S' i) then 1 else 0)))
        = ∑ S' : ι → V, ∑ s : σ, ∑ t : τ,
            c1 s * c2 t *
              ((if f1 s = S' then 1 else 0) *
                (if f2 t = (fun i => S i + S' i) then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro S' _
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
    _ = ∑ s : σ, ∑ t : τ, ∑ S' : ι → V,
          c1 s * c2 t *
            ((if f1 s = S' then 1 else 0) *
              (if f2 t = (fun i => S i + S' i) then 1 else 0)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_comm]
    _ = ∑ s : σ, ∑ t : τ,
          c1 s * c2 t * (if (fun i => f1 s i + f2 t i) = S then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_eq_single (f1 s)]
          · rw [ite_eq_left rfl]
            have hiff := tuple_add_eq_iff_right_eq_add (f1 s) (f2 t) S
            by_cases hft : f2 t = (fun i => S i + f1 s i)
            · rw [ite_eq_left hft, ite_eq_left (hiff.mpr hft)]
              ring
            · rw [ite_eq_right hft]
              rw [ite_eq_right (fun h => hft (hiff.mp h))]
              ring
          · intro S' _ hS'
            rw [ite_eq_right (Ne.symm hS')]
            ring
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))

/--
Fourier coefficient of a product of four tuple-coordinate pullbacks at an
arbitrary target frequency `S`, generalizing the two-factor
`fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if` (`FourierPullback.lean`).
This is audit steps (1)-(2) of `20260805f.md`'s four-line proof of (★):
Fourier-expand each `Gᵢ`, then pull each resulting character through `Φᵢ`
(represented by `Aᵢ`), replacing the frequency `ξᵢ` by `Φᵢ*ξᵢ =
dualFrequencyAction Aᵢ ξᵢ`.
-/
theorem fourierCoeff_mul_mul_tupleLinearMapAction_eq_sum_quad_if
    {κ1 κ2 κ3 κ4 : Type*} {ι : Type u} {V : Type v}
    [Fintype κ1] [DecidableEq κ1] [Fintype κ2] [DecidableEq κ2]
    [Fintype κ3] [DecidableEq κ3] [Fintype κ4] [DecidableEq κ4]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 : (κ1 → F2) →ₗ[F2] (ι → F2)) (A2 : (κ2 → F2) →ₗ[F2] (ι → F2))
    (A3 : (κ3 → F2) →ₗ[F2] (ι → F2)) (A4 : (κ4 → F2) →ₗ[F2] (ι → F2))
    (G1 : HVertex κ1 V → ℝ) (G2 : HVertex κ2 V → ℝ)
    (G3 : HVertex κ3 V → ℝ) (G4 : HVertex κ4 V → ℝ) (S : ι → V) :
    fourierCoeff B
        (fun x : HVertex ι V =>
          G1 (tupleLinearMapAction A1 x) * G2 (tupleLinearMapAction A2 x) *
            G3 (tupleLinearMapAction A3 x) * G4 (tupleLinearMapAction A4 x)) S =
      ∑ p12 : (κ1 → V) × (κ2 → V), ∑ p34 : (κ3 → V) × (κ4 → V),
        transportedPairCoeff B G1 G2 p12 * transportedPairCoeff B G3 G4 p34 *
          (if (fun i => transportedPairFrequency A1 A2 p12 i +
                transportedPairFrequency A3 A4 p34 i) = S then 1 else 0) := by
  classical
  have hassoc :
      (fun x : HVertex ι V =>
        G1 (tupleLinearMapAction A1 x) * G2 (tupleLinearMapAction A2 x) *
          G3 (tupleLinearMapAction A3 x) * G4 (tupleLinearMapAction A4 x)) =
        (fun x : HVertex ι V =>
          (G1 (tupleLinearMapAction A1 x) * G2 (tupleLinearMapAction A2 x)) *
            (G3 (tupleLinearMapAction A3 x) * G4 (tupleLinearMapAction A4 x))) := by
    funext x
    ring
  rw [hassoc, fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB]
  calc
    (∑ S' : ι → V,
        fourierCoeff B
            (fun x : HVertex ι V =>
              G1 (tupleLinearMapAction A1 x) * G2 (tupleLinearMapAction A2 x)) S' *
          fourierCoeff B
            (fun x : HVertex ι V =>
              G3 (tupleLinearMapAction A3 x) * G4 (tupleLinearMapAction A4 x))
            (fun i => S i + S' i))
        = ∑ S' : ι → V,
            (∑ p12 : (κ1 → V) × (κ2 → V),
                transportedPairCoeff B G1 G2 p12 *
                  (if transportedPairFrequency A1 A2 p12 = S' then 1 else 0)) *
              (∑ p34 : (κ3 → V) × (κ4 → V),
                transportedPairCoeff B G3 G4 p34 *
                  (if transportedPairFrequency A3 A4 p34 = (fun i => S i + S' i)
                    then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro S' _
          rw [fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB A1 A2 G1 G2 S',
            fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB A3 A4 G3 G4
              (fun i => S i + S' i)]
    _ = ∑ p12 : (κ1 → V) × (κ2 → V), ∑ p34 : (κ3 → V) × (κ4 → V),
          transportedPairCoeff B G1 G2 p12 * transportedPairCoeff B G3 G4 p34 *
            (if (fun i => transportedPairFrequency A1 A2 p12 i +
                  transportedPairFrequency A3 A4 p34 i) = S then 1 else 0) := by
          exact sum_indicator_convolution_pair_eq_indicator_pair
            (transportedPairCoeff B G1 G2) (transportedPairCoeff B G3 G4)
            (transportedPairFrequency A1 A2) (transportedPairFrequency A3 A4) S

/--
TR18-006 Lemma 7.2 supported four-copy Poisson summation, `20260805f.md`
identity (★). `U := HVertex ι V` is the source physical parameter space; the
four maps `Φᵢ : U → Zᵢ` (`Zᵢ := HVertex κᵢ V`) are represented by their
transposes `Aᵢ`; `R : U → E` (`E := HVertex τ V`, transpose `R`) is the
support map bundling the private/residual readouts; `ρShared : ι → V` is the
surviving shared `(W,Y,D)` character frequency; `G1,…,G4` are arbitrary.

The explicit `η`-sum over `E*` is retained rather than collapsed via
surjectivity of `R`, per the audit's Lean-safety recommendation.
-/
theorem supportedFourPullbackPoisson
    {κ1 κ2 κ3 κ4 τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ1] [DecidableEq κ1] [Fintype κ2] [DecidableEq κ2]
    [Fintype κ3] [DecidableEq κ3] [Fintype κ4] [DecidableEq κ4]
    [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A1 : (κ1 → F2) →ₗ[F2] (ι → F2)) (A2 : (κ2 → F2) →ₗ[F2] (ι → F2))
    (A3 : (κ3 → F2) →ₗ[F2] (ι → F2)) (A4 : (κ4 → F2) →ₗ[F2] (ι → F2))
    (R : (τ → F2) →ₗ[F2] (ι → F2)) (ρShared : ι → V)
    (G1 : HVertex κ1 V → ℝ) (G2 : HVertex κ2 V → ℝ)
    (G3 : HVertex κ3 V → ℝ) (G4 : HVertex κ4 V → ℝ) :
    Probability.avg (fun u : HVertex ι V =>
        hCharacter B ρShared u *
          (∑ η : τ → V, hCharacter B η (tupleLinearMapAction R u)) *
          (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
            G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u))) =
      ∑ η : τ → V, ∑ p12 : (κ1 → V) × (κ2 → V), ∑ p34 : (κ3 → V) × (κ4 → V),
        transportedPairCoeff B G1 G2 p12 * transportedPairCoeff B G3 G4 p34 *
          (if (fun i => transportedPairFrequency A1 A2 p12 i +
                transportedPairFrequency A3 A4 p34 i) =
              (fun i => ρShared i + dualFrequencyAction R η i) then 1 else 0) := by
  classical
  have hstep3 : ∀ (η : τ → V) (u : HVertex ι V),
      hCharacter B ρShared u * hCharacter B η (tupleLinearMapAction R u) *
          (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
            G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u)) =
        (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
            G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u)) *
          hCharacter B (fun i => ρShared i + dualFrequencyAction R η i) u := by
    intro η u
    rw [hCharacter_add, hCharacter_tupleLinearMapAction]
    ring
  have hpull :
      (fun u : HVertex ι V =>
          hCharacter B ρShared u *
            (∑ η : τ → V, hCharacter B η (tupleLinearMapAction R u)) *
            (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
              G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u))) =
        (fun u : HVertex ι V =>
          ∑ η : τ → V,
            (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
                G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u)) *
              hCharacter B (fun i => ρShared i + dualFrequencyAction R η i) u) := by
    funext u
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro η _
    rw [← hstep3 η u]
  rw [hpull, Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  have hcoeff :
      Probability.avg (fun u : HVertex ι V =>
          (G1 (tupleLinearMapAction A1 u) * G2 (tupleLinearMapAction A2 u) *
              G3 (tupleLinearMapAction A3 u) * G4 (tupleLinearMapAction A4 u)) *
            hCharacter B (fun i => ρShared i + dualFrequencyAction R η i) u) =
        fourierCoeff B
          (fun x : HVertex ι V =>
            G1 (tupleLinearMapAction A1 x) * G2 (tupleLinearMapAction A2 x) *
              G3 (tupleLinearMapAction A3 x) * G4 (tupleLinearMapAction A4 x))
          (fun i => ρShared i + dualFrequencyAction R η i) := rfl
  rw [hcoeff,
    fourierCoeff_mul_mul_tupleLinearMapAction_eq_sum_quad_if B hB A1 A2 A3 A4 G1 G2 G3 G4
      (fun i => ρShared i + dualFrequencyAction R η i)]

end Grassmann.Pseudorandom
