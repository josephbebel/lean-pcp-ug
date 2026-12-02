import Grassmann.Pseudorandom.Eq30.Final.GammaCauchy
import Grassmann.Pseudorandom.Lemma73.M2ResidualMass
import Grassmann.Pseudorandom.Lemma73.HoistedTermTwo
import Grassmann.Pseudorandom.Lemma73.ChartAssembly

/-!
# Lemma 7.3 of TR18-006: the Term₂ bound in equation (30)

This file proves Lemma 7.3 of TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion*) for Term₂ of equation (30), which pairs the factors `λ₄` and `λ₂` of
the matrices `M₄` and `M₂`. The common Fourier frequency `(W,Z,P,Q)` (the equation-(29) frequency
blocks on `Σ₁`, `Σ₃`, `Φ₅`, `Δ₀'`, which form the `p`-block of Lemma 3.20) is kept fixed until the
`M₄` and `M₂` squares have been paired. The `M₂` mass is embedded into the full Fourier space on the
live coordinates (the §7 variables `K₁, …, K₄`) and bounded by Parseval at a fixed static value.

`termTwo` is the mass
`MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F (data.paperRows hnormal)`, formed
after the basis change of Step 3 in §5.5. Its bound keeps the outer static expectation over the
product of the `M₄` and `M₂` masses (the static coordinates are those held fixed while the live
ones are Fourier-expanded). The conditional `M₄` mass can depend on that static value,
so it cannot be replaced by its value at the zero prefix. Lemma A.5 bounds the product by a
uniform bound on the conditional `M₄` mass times the total `M₂` mass. The mass
`fourthSecondBatchMass`, formed before Step 3, is a different object; identifying it with
`termTwo` would require the `M₄` square to be pointwise independent of `GammaBar` (the
coordinates `u_{Γ̄}`), which fails.

## Main results

* `termTwoConditionalFirstFactor_le_final`: Lemma 3.20 for the `M₄` factor, uniformly in the
  outer prefix.
* `termTwo_le_conditionalBound_mul_totalM2Mass`: the Lemma A.5 step of Lemma 7.3.
* `termTwo_le_pairBound`: Lemma 7.3 for Term₂.
-/

noncomputable section

namespace Grassmann.Pseudorandom.FourWiseCorrelation.Equation30


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Term₂ of equation (30), as produced by the final Cauchy–Schwarz step.

This is `MainTheorem.Eq30.finalFourthSecondBatchMass`: the joint basis change of Step 3 is applied
before the `GammaBar` Cauchy–Schwarz, as TR18-006 §5.5 prescribes, so this is exactly the Term₂
that `MainTheorem.Eq30.normalFormCorrelation_abs_le_finalPaperTermsTraded` produces. The mass
`MainTheorem.Eq30.fourthSecondBatchMass` formed before Step 3 is not Term₂; the two are not
related by a pointwise `GammaBar` transport, which fails for the `M₄` square. -/
noncomputable def termTwo
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  MainTheorem.Eq30.finalFourthSecondBatchMass
    data hnormal B F (data.paperRows hnormal)

/-- The fixed-static `M₂` square mass at a common `(W,Z,P,Q)` frequency: with the private-left
roles `(Y,B,T,N)` set to zero, the sum over the remaining `M₂` frequencies of the static average of
the squared `M₂` Fourier coefficient. -/
noncomputable def termTwoD1M2FixedStaticSharedFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a) : ℝ :=
  let zeroLeft :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1 :=
    { Y := 0, B := 0, T := 0, N := 0 }
  ∑ freq :
      Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right,
    ∑ complement :
        HVertex
          (eq29ClearedK2TargetComplement data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1) V,
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          (fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor data F 1 static live)
            (eq29ClearedK2TargetAssemble data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1
              (termTwoK2SourceOfRoles data shared zeroLeft freq)
              complement)) ^ 2)

/-- The `M₂` shared-frequency masses sum to at most the mean square of the zoom-level table
`theorem213ZoomLevelTable F idx`, by Parseval for the `M₂` factor (Lean row index `1`). -/
theorem sum_termTwoD1M2FixedStaticSharedFrequencyMass_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a,
      termTwoD1M2FixedStaticSharedFrequencyMass data B F shared) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
  let Freq :=
    Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right
  let Live := termOneD1LiveIndex data
  let Comp :=
    eq29ClearedK2TargetComplement data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1
  let zeroLeft :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1 :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let weight : (Live → V) → ℝ := fun liveFreq =>
    Probability.avg
      (fun static : HVertex (termOneD1StaticIndex data) V =>
        (fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 1 static live)
          liveFreq) ^ 2)
  let embed : ((Shared × Freq) × (Comp → V)) → (Live → V) :=
    fun pair =>
      eq29ClearedK2TargetAssemble data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1
        (termTwoK2SourceOfRoles data pair.1.1 zeroLeft pair.1.2) pair.2
  have hembed : Function.Injective embed := by
    intro x y hxy
    have hsource :
        termTwoK2SourceOfRoles data x.1.1 zeroLeft x.1.2 =
          termTwoK2SourceOfRoles data y.1.1 zeroLeft y.1.2 := by
      funext k
      have hk := congrFun hxy
        (eq29ClearedK2Target
          (sigma2 := data.HN.carriers.sigma2)
          (sigma4 := data.HN.carriers.sigma4)
          (phi6 := data.HN.carriers.phi6) k)
      simp only [embed, eq29ClearedK2TargetAssemble_apply_target] at hk
      exact hk
    obtain ⟨hshared, hfreq⟩ :=
      termTwoK2SourceOfRoles_injective_shared_freq data x.1.1 y.1.1
        zeroLeft zeroLeft x.1.2 y.1.2 hsource
    apply Prod.ext
    · exact Prod.ext hshared hfreq
    · funext k
      have hk := congrFun hxy k.1
      unfold embed eq29ClearedK2TargetAssemble at hk
      simp [Equiv.sumCompl_symm_apply_of_neg k.2] at hk
      exact hk
  rw [show (∑ shared : Shared,
      termTwoD1M2FixedStaticSharedFrequencyMass data B F shared) =
      ∑ pair : (Shared × Freq) × (Comp → V), weight (embed pair) by
    unfold termTwoD1M2FixedStaticSharedFrequencyMass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]]
  calc
    (∑ pair : (Shared × Freq) × (Comp → V), weight (embed pair)) =
        ∑ liveFreq ∈
            (Finset.univ : Finset ((Shared × Freq) × (Comp → V))).image embed,
          weight liveFreq := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact hembed h
    _ ≤ ∑ liveFreq : Live → V, weight liveFreq := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro liveFreq _ _
        unfold weight
        exact Probability.avg_nonneg fun _ => sq_nonneg _
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
      exact MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq
        data B hB F 1

/-! ## The Term₂ first factor at a fixed outer compression prefix

`termTwoCorrectedFirstFactor` pins the compression prefix to `0` (its `∑ pref`
sits inside the square, so by
`termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff` it is the
Lemma-3.20 restricted mass of the `a = 0` fixed-prefix function).  TR18-006's
Lemma 7.3 keeps the outer expectation outside the M₄/M₂ product and closes with
Lemma A.5, i.e. it needs the same Lemma 3.20 bound at an arbitrary prefix
value `a`.  That is what this section provides: `lemma320PrefixFunction_le_final`
quantifies over `a`, so the whole bound generalizes verbatim. -/

/-- The Term₂ compression prefix length `s` of TR18-006 Lemma 3.20. -/
abbrev termTwoPrefixLength {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : ℕ :=
  idx.1 -
    ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
          data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
          data.HN.carriers.delta1)))

/-- The Term₂ rank layout recast length: prefix `+` blocks `+` tail `= l`. -/
theorem termTwoPrefixRecastLength {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (termTwoPrefixLength data +
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1)))) +
        (l - idx.1) =
      l := by
  have hs := termTwoPrefixRankLayout_data data
  have hidx : idx.1 ≤ l := Nat.lt_succ_iff.mp idx.2
  rw [hs]
  omega

/-- The Term₂ first factor conditioned on a fixed outer compression prefix
`a`.  This is TR18-006 Lemma 7.3's

```text
  E_{r(4)\r(2), u_Γ, p_{Ω₁∪Ω₂}, z_{Ψ₇b}, q_{Δ_{2:m}}}[ ∑_{Y,B,T,N} λ̂₄²(W,Z,P,Q,·) ]
```

at the fixed outer static value `a`: the `t`-block
(`r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ₇b`) is averaged, the `q`-block `(Y,B,T,N)` is
summed, and the `p`-block is pinned to `shared = (W,Z,P,Q)`.  At `a = 0` it is
`termTwoCorrectedFirstFactor`. -/
noncomputable def termTwoConditionalFirstFactor {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termTwoPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    ℝ :=
  lemma320RestrictedFourierMass B
    (lemma320PrefixFunction
      (s := termTwoPrefixLength data)
      (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
        data.HN.carriers.psi7a)
      (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
        data.HN.carriers.delta1)
      (n := l - idx.1)
      (recastTupleFunction (termTwoPrefixRecastLength data) F) a)
    (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P) shared.Q)

/-- The conditional Term₂ first factor is nonnegative. -/
theorem termTwoConditionalFirstFactor_nonneg {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termTwoPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    0 ≤ termTwoConditionalFirstFactor data B F a shared := by
  unfold termTwoConditionalFirstFactor lemma320RestrictedFourierMass
  exact Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/--
TR18-006 Lemma 3.20 for Term₂ at an arbitrary outer prefix.

The uniform-in-`a` counterpart of `termTwo_reprCleared_avgSq_le_final_semidiagonal`
(which is the `a = 0` instance, `termTwoCorrectedFirstFactor`).  The proof is the
same: `lemma320PrefixFunction_le_final` (stated for every prefix `a`)
plus the denominator reconciliation `termTwo_lemma320PrefixDenom_eq`.

This is the `hbase` input required by TR18-006's Lemma 7.3 argument
(Lemma A.5 at a key that retains the outer static), as opposed to the
`a = 0` instance, which would only suffice if the M₄ conditional mass were
independent of the outer static; see the note on `termTwoDisintegrated` below.
-/
theorem termTwoConditionalFirstFactor_le_final {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (hpr : HPseudorandom F idx.1 eps)
    (hidx : idx.1 < l)
    (a : HVertex (Fin (termTwoPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    termTwoConditionalFirstFactor data B F a shared ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l)
        eps := by
  classical
  have hs : termTwoPrefixLength data +
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
            data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
              data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
              data.HN.carriers.delta1))) =
      idx.1 := termTwoPrefixRankLayout_data data
  have hlenF := termTwoPrefixRecastLength data
  have hF' : BasisInvariant (recastTupleFunction hlenF F) :=
    recastTupleFunction_basisInvariant hlenF hBasis
  have h01' : ∀ x, recastTupleFunction hlenF F x = 0 ∨ recastTupleFunction hlenF F x = 1 :=
    fun x => h01 _
  have hpr' :
      HPseudorandom (recastTupleFunction hlenF F)
        (termTwoPrefixLength data +
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1)))) eps :=
    (HPseudorandom.recastTupleFunction hlenF hpr).mono_rank (le_of_eq hs)
  have hrn :
      termTwoPrefixLength data +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1))) <
        (termTwoPrefixLength data +
              ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                    data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                    data.HN.carriers.delta1)))) + (l - idx.1) := by
    rw [hs]; omega
  have hfinal :=
    lemma320PrefixFunction_le_final
      (s := termTwoPrefixLength data)
      (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
        data.HN.carriers.psi7a)
      (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
        data.HN.carriers.delta1)
      (n := l - idx.1)
      hrn B hB (F := recastTupleFunction hlenF F) hF' hpr' h01'
      a
      (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P) shared.Q)
  have hbound_eq :
      lemma320FinalBound
          (termTwoPrefixLength data +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1))))
          (lemma320PrefixDenom (termTwoPrefixLength data)
            (data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
            (data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
              data.HN.carriers.psi7a)
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
              data.HN.carriers.delta1)
            (l - idx.1)) eps =
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l)
          eps := by
    rw [termTwo_lemma320PrefixDenom_eq data.HN.carriers.r24 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
      data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
      data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1
      (termTwoPrefixLength data) (l - idx.1)]
    rw [hs]
    have hll : idx.1 + (l - idx.1) = l := by omega
    rw [hll]
  rw [hbound_eq] at hfinal
  exact hfinal

/-- The sum `∑_shared M₄(0, shared) · E_outer[M₂(outer, shared)]`, which pins the `M₄` factor at
the zero outer prefix. It is not equal to `termTwo` in general (see the section below) and is not
used in the bound on `termTwo`. -/
noncomputable def termTwoDisintegrated
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a,
    termTwoCorrectedFirstFactor data B F shared *
      termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared

/-! ## `termTwo` is not `termTwoDisintegrated`

The equality `termTwo = termTwoDisintegrated` is false in general.

* `termTwo = MainTheorem.Eq30.finalFourthSecondBatchMass` is

  ```text
    E_{outer : FinalStaticOuter} [ ∑_{paper} M₄(outer, paper) · M₂(outer, paper) ]
  ```

  with the static average outside the product and both factors depending on `outer`; this is
  TR18-006's displayed equation (30).
* `termTwoDisintegrated = ∑_shared termTwoCorrectedFirstFactor shared *
  termTwoD1M2PaperFixedStaticSharedFrequencyMass shared`. Here `termTwoCorrectedFirstFactor` has
  its `∑ pref` inside the square, so by
  `termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff` it is the conditional
  `M₄` mass at the single prefix value `a = 0`, while
  `termTwoD1M2PaperFixedStaticSharedFrequencyMass` averages the `M₂` conditional mass over the
  whole static carrier `termOneD1StaticIndex data`. So the right-hand side is
  `∑_shared M₄(0, shared) · E_outer[M₂(outer, shared)]`.

The identity would need the `M₄` conditional mass to be independent of the outer static. It is
not: `M₄(a, shared)` is the Fourier mass of the zoom-level table restricted to the affine slice
`{prefix = a}`, and the outer block contains the ambient directions `g, v, w`, which are not live
directions of the `M₄` row. A change of `a` is therefore not a translation of the live variables,
and the translation invariance of footnote 4 does not apply.

TR18-006 Lemma 7.3 keeps the outer expectation outside:

```text
  Term₂ = E_{g, v, r(2), w, q_{Ω₁∪Ω₂}} ∑_{W,Z,P,Q}
            [ ( E_{r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂}, z_{Ψ₇b}, q_{Δ_{2:m}}}[ ∑_{Y,B,T,N} λ̂₄² ] )
              ( E_{z_{Ψ₇b}, q_{Δ_{2:m}}}[ ∑_{S,D,X} λ̂₂² ] ) ]
```

and then applies Lemma A.5 to bound Term₂ by
`(max_{g,v,r(4)∩r(2),w,q_Ω,W,Z,P,Q} E[∑_{Y,B,T,N} λ̂₄²]) (E[∑ λ̂₂²])`. The first factor is a maximum
over the outer static, not an average, and the second is the total `M₂` mass. The same argument
bounds Term₁ (`MainTheorem.Eq30.paperNativeTermOneHoisted` and
`avg_sum_mul_le_const_mul_avg_sum`, in `Grassmann.Pseudorandom.Lemma72.Hoisted.PairBound`).

Accordingly `termTwo_le_pairBound` uses the Lemma A.5 step
`termTwo_le_conditionalBound_mul_totalM2Mass`, whose Lemma 3.20 input is the arbitrary-prefix
bound `termTwoConditionalFirstFactor_le_final`. The chart theorems below and
`Grassmann.Pseudorandom.Lemma73.HoistedTermTwo` supply the hoisted decomposition it needs.
-/

/-! ## The Term₂ hoisted outer chart

The Term₂ analogue of the Term₁ chart in `Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor`,
in the same three pieces:

1. Fiber form of the right-hand side (`termTwoConditionalTailFiberMass`,
   `termTwoConditionalFirstFactor_eq_avg_tailFiberMass`).  The Lemma-3.20
   restricted mass at prefix `a` is the average over the `t`-block carrier
   `(r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ₇b)` of the `q`-block sum of squared prefix
   coefficients.  Row-1 model:
   `termOneHoistedPrefixFirstFactor_eq_avg_prefixTailFiberMass`.
2. The private batch carrier (`TermTwoFourthHoistedPrivateBatch`): the
   coordinates the Lemma 7.3 first factor averages, namely the M₄-private outer
   block `(r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂})` together with the `Δ_{2:m}` and `Ψ₇b`
   batches.  Its rank is exactly the `t` block of `termTwoPrefixRankLayout_data`.
   Row-1 model: `MainTheorem.Eq30.FinalM1HoistedPrivateBatch`.
3. The coordinate dictionary itself (`termTwoHoistedChartFiber`; see its
   docstring below).  Row-1 model: `MainTheorem.Eq30.m1HoistedChartFiber`.

Given (1)-(3) the outer chart `termTwoFourthHoisted_exists_prefix` is the same
four-step average fold as
`MainTheorem.Eq30.firstHoistedConditionalSquareMass_eq_somePrefixFirstFactor`:
commute `∑ left` past the two batch averages, collapse the iterated averages to
one average over the product batch, reindex by the bijection `E`, and absorb the
translate by `avg_tuple_add_left`. -/

/-- The Term₂ `M₄` mass at a fixed compression prefix `a`, a fixed value `Qt`
of the `t`-block carrier `(r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ₇b)` and a fixed shared
frequency `(W,Z,P,Q)`, with the `q`-block roles `(Y,B,T,N)` summed.

Term₂ sibling of `termOneHoistedPrefixTailFiberMass`. -/
noncomputable def termTwoConditionalTailFiberMass {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termTwoPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.gamma + data.HN.carriers.psi7b) → V) : ℝ :=
  ∑ left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
    (prefixFourierCoefficientFunction B
      (lemma320PrefixFunction
        (s := termTwoPrefixLength data)
        (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
          data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
        (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
          data.HN.carriers.psi7a)
        (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
          data.HN.carriers.delta1)
        (n := l - idx.1)
        (recastTupleFunction (termTwoPrefixRecastLength data) F) a)
      (Fin.append (termTwoSharedTail shared) (termTwoLeftTail left)) Qt) ^ 2

/-- Averaging the fixed-`Qt` Term₂ fiber over the `t`-block carrier is the
conditional first factor.  The proof is that of
`termOneHoistedPrefixFirstFactor_eq_avg_prefixTailFiberMass`, with
`sum_termTwoLeft_append_eq_sum` in place of `sum_termOneLeft_append_eq_sum`. -/
theorem termTwoConditionalFirstFactor_eq_avg_tailFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termTwoPrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    termTwoConditionalFirstFactor data B F a shared =
      Probability.avg (termTwoConditionalTailFiberMass data B F a shared) := by
  classical
  unfold termTwoConditionalFirstFactor lemma320RestrictedFourierMass
  unfold termTwoConditionalTailFiberMass
  apply Probability.avg_eq_of_const
  intro Qt
  exact (sum_termTwoLeft_append_eq_sum data.HN.carriers.sigma2
    data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1
    (fun leftTail =>
      (prefixFourierCoefficientFunction B
        (lemma320PrefixFunction
          (recastTupleFunction (termTwoPrefixRecastLength data) F) a)
        (Fin.append (termTwoSharedTail shared) leftTail) Qt) ^ 2)).symm

/-- The M₄-private Lemma 7.3 batch.  TR18-006's
`(r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂})` together with the two batches `Δ_{2:m}` and
`Ψ₇b` that the first factor also averages.  Term₂ counterpart of
`MainTheorem.Eq30.FinalM1HoistedPrivateBatch`. -/
abbrev TermTwoFourthHoistedPrivateBatch
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  ((MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V) ×
    MainTheorem.Eq30.FinalStaticPsi data V

/-! ### The composite carrier bijection

The `t`-block carrier of the Term₂ Lemma-3.20 cut, in the paper's block order
`r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ₇b`, is in bijection with
`TermTwoFourthHoistedPrivateBatch`.  This is the count half of
`termTwoHoistedChartFiber`; it is the Term₂ analogue of the Term₁ carrier
layer `HoistedQtIndex`/`hoistedQtOffset`/`hoistedQtEquiv`
(`Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor`).

It is not by itself the chart's `E`: the chart needs the *readout* bijection,
i.e. the specific map sending a private batch value to the `t`-window of its
static shift.  This section supplies the target carrier and the proof that the
ranks match, so that the readout can be shown bijective by a cardinality
argument, as `hoistedQtReadout_bijective` does for row 1. -/

/-- The index of the Term₂ `t` block, as a sum of the private batch pieces. -/
abbrev TermTwoQtIndex {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  ((MainTheorem.Eq30.TermTwoFourthPrivateIndex data ⊕
      Fin data.HN.carriers.deltaTail) ⊕ Fin data.HN.carriers.psi7b)

/-- The position of each private batch piece inside the `t` block, in the
paper's block order `r24, Δ_{2:m}, Ω₁, Ω₂, Γ, Ψ₇b`. -/
def termTwoQtOffset {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : TermTwoQtIndex data → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => i.1
  | Sum.inl (Sum.inr i) => data.HN.carriers.r24 + i.1
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) =>
      data.HN.carriers.r24 + data.HN.carriers.deltaTail + i.1
  | Sum.inl (Sum.inl (Sum.inr (Sum.inr i))) =>
      data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + i.1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 + i.1
  | Sum.inr i =>
      data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + i.1

/-- Every private batch piece lands inside the `t` block. -/
theorem termTwoQtOffset_lt {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (k : TermTwoQtIndex data) :
    termTwoQtOffset data k <
      data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b := by
  rcases k with ((((i | i) | (i | i)) | i)) | i <;>
    · simp only [termTwoQtOffset]
      omega

/-- The block order places the private batch pieces at distinct positions. -/
theorem termTwoQtOffset_injective {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (termTwoQtOffset data) := by
  intro k k' h
  rcases k with ((((i | i) | (i | i)) | i)) | i <;>
    rcases k' with ((((j | j) | (j | j)) | j)) | j <;>
      simp only [termTwoQtOffset] at h <;>
        first
          | (exfalso; omega)
          | (have : i = j := Fin.ext (by omega)
             subst this
             rfl)

/-- The Term₂ `t`-block carrier bijection.  Term₂ analogue of
`hoistedQtEquiv`. -/
noncomputable def termTwoQtEquiv {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    TermTwoQtIndex data ≃
      Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) :=
  Equiv.ofBijective
    (fun k => ⟨termTwoQtOffset data k, termTwoQtOffset_lt data k⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun k k' h => termTwoQtOffset_injective data (by
        simpa using congrArg Fin.val h), ?_⟩
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)

/-- The composite carrier bijection.  The M₄-private Lemma 7.3
batch is in bijection with the `t`-block carrier of the Term₂ Lemma-3.20 cut.
This is the *count* half of `termTwoHoistedChartFiber`. -/
noncomputable def termTwoQtBatchEquiv {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    TermTwoFourthHoistedPrivateBatch data V ≃
      (Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) → V) :=
  ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.arrowCongr (finCongr data.countsMatch.deltaTail_eq).symm
          (Equiv.refl V)))
      (Equiv.arrowCongr (finCongr data.countsMatch.psi7b_eq).symm
        (Equiv.refl V))).trans
    ((Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ V).symm
        (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ V).symm)).trans
    (Equiv.arrowCongr (termTwoQtEquiv data) (Equiv.refl V))

/-- The squared `M₄` batch coefficient at one Lemma 7.3 key `common`, one value
of the private batch, and one role pair `(shared, left)`.  This is the
integrand of `MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass`, with
the two batch averages stripped off. -/
noncomputable def termTwoFourthBatchCoeffSquare {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (values : TermTwoFourthHoistedPrivateBatch data V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1) : ℝ :=
  MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
      ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
        (common, values.1.1))
      0 values.2 0 values.1.2
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left 0)).2.2.2 ^ 2

/-- The Lemma 7.3 `M₄` role mass at the reconstructed static outer assignment is
the batch average of `termTwoFourthBatchCoeffSquare`.  Definitional. -/
theorem termTwoFourthRoleSquareMass_eq_avg_batchCoeffSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (private4 : MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6
        data.HN.carriers.delta1) :
    MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
        ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
          (common, private4)) shared left 0 =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          termTwoFourthBatchCoeffSquare data hnormal B F common
            ((private4, deltaQ), psiValues) shared left)) :=
  rfl

/-- The Term₂ coordinate dictionary.

At a fixed Lemma-7.3 key `common` and shared frequency `(W,Z,P,Q)`, the squared M₄ batch
coefficient at a private-left role is the squared Lemma-3.20 prefix coefficient in the physical
chart.  The chart supplies a physical prefix, a `Qt` translate, and a bijection from the private
batch to the `Qt` carrier; these witnesses may depend on `common`, which the prefix-uniform
bound `termTwoConditionalFirstFactor_le_final` permits.

The proof identifies the row-4 source readout in the basis after Step 3, then uses the
private-support and static-shift lemmas for the key to build the chart and its count transport.
The key is not identified with an adapted prefix, and the vanishing of the `r24` block used here
is a property of the `Basis26.NormalForm` construction, not of an arbitrary normal form. The
fourth-row coefficient is defined through `restrictedPaperRowFactor`; the row-1 rewrite for an
injective source does not apply to row 4, whose `σ` part still reads static coordinates. -/
theorem termTwoHoistedChartFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a) :
    ∃ (pref : HVertex (Fin (termTwoPrefixLength data)) V)
      (transl : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)
      (E : TermTwoFourthHoistedPrivateBatch data V ≃
        (Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)),
      ∀ (values : TermTwoFourthHoistedPrivateBatch data V)
        (left :
          Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6
            data.HN.carriers.delta1),
        termTwoFourthBatchCoeffSquare data hnormal B F common values shared
            left =
          (prefixFourierCoefficientFunction B
            (lemma320PrefixFunction
              (s := termTwoPrefixLength data)
              (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b)
              (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a)
              (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)
              (n := l - idx.1)
              (recastTupleFunction (termTwoPrefixRecastLength data) F) pref)
            (Fin.append (termTwoSharedTail shared) (termTwoLeftTail left))
            (fun i => transl i + E values i)) ^ 2 := by
  classical
  obtain ⟨E, hE⟩ :=
    MainTheorem.Eq30.m4HoistedPrivateShift_exists_append data hnormal (V := V)
  refine ⟨MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common,
    MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common, E, ?_⟩
  intro values left
  set priv : HVertex (data.source.simultaneousStaticIndex A) V :=
    MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V values with hprivDef
  set roleValues :
      Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
          data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
          data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V :=
    Fin.append (termTwoSharedTail shared) (termTwoLeftTail left)
    with hroleValuesDef
  unfold termTwoFourthBatchCoeffSquare
    MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff
  -- Step 3: split the static assignment at the opaque key
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_common_add_m4Private
    data V common values.1.1 values.1.2 values.2]
  rw [show MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
          0 0 0 0 +
        MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V
          ((values.1.1, values.1.2), values.2) =
      MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv from rfl]
  -- Steps 4 and 4a: the paper K4 role source is the Term₂ role tail
  have hfreq :
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
          (MainTheorem.Eq30.termTwoPaperOfRoles data V shared left 0)).2.2.2 =
        fun k => roleValues
          (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k) := by
    rw [MainTheorem.Eq30.termTwoPaperOfRoles_eq_sourcePaper,
      MainTheorem.Eq30.termTwoSourcePaper_k4_eq]
    funext k
    have hoff := termTwoFourthRowK4TailOffset_lt_total k
    rw [MainTheorem.Eq30.paperTermTwoK4SourceOfRoles_eq_roleTail _ _ _ k
      (⟨termTwoFourthRowK4TailOffset k, by omega⟩ :
        Fin ((data.source.sharedA2.n1 + data.source.sharedA2.n3 +
            data.source.sharedA2.n5 + data.source.a7Rank) +
          (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
            data.source.sharedA2.n6 + data.source.delta1Count))) rfl]
    exact MainTheorem.Eq30.termTwoRoleTail_countEquiv_symm data shared left _ _
      (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv_val data k).symm
  rw [hfreq]
  -- Steps 1 and 5: the whole zoom argument is a three-block append
  have hchart : ∀ w :
      Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
          data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
          data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V,
      MainTheorem.Eq30.restrictedPaperRowFactor data F
          (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal)
          (MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv)
          (fun k => w (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k)) =
        lemma320PrefixFunction
          (recastTupleFunction (termTwoPrefixRecastLength data) F)
          (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
          (Fin.append
            (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
              E values)
            (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common + w)) := by
    intro w
    have hpriv := hE values
    have hsrc :=
      MainTheorem.Eq30.tupleLinearMapAction_fourthK4SourceMap_hoisted
        data hnormal w
    have htotal :
        MainTheorem.Eq30.m4HoistedLayoutShift data hnormal
              (MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv) +
            (fun j => tupleLinearMapAction (data.fourthK4SourceMap hnormal)
              (fun k => w (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k))
              (Fin.cast (termTwoPrefixRankLayout_data data) j)) =
          Fin.append
            (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
            (Fin.append
              (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
                E values)
              (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common +
                w)) := by
      rw [MainTheorem.Eq30.m4HoistedLayoutShift_add, hpriv, hsrc]
      rw [show MainTheorem.Eq30.m4HoistedLayoutShift data hnormal
            (MainTheorem.Eq30.m4HoistedKeyStatic data V common) =
          MainTheorem.Eq30.m4HoistedKeyShift data hnormal common from rfl]
      rw [MainTheorem.Eq30.m4HoistedKeyShift_eq_append data hnormal common]
      rw [finAppend_pi_add, finAppend_pi_add, finAppend_pi_add,
        finAppend_pi_add]
      simp only [add_zero]
    have harg :
        (fun k : Fin idx.1 =>
            tupleLinearMapAction
                (data.paperStaticMap (data.paperRows hnormal 3))
                (MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv) k +
              tupleLinearMapAction (data.fourthK4SourceMap hnormal)
                (fun k' =>
                  w (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k'))
                k) =
          finTupleCast (termTwoPrefixRankLayout_data data)
            (Fin.append
              (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
              (Fin.append
                (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
                  E values)
                (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common +
                  w))) := by
      funext k
      exact congrFun htotal
        (Fin.cast (termTwoPrefixRankLayout_data data).symm k)
    unfold MainTheorem.Eq30.restrictedPaperRowFactor
    rw [harg]
    exact theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction
      F (termTwoPrefixRankLayout_data data)
      (termTwoPrefixRecastLength data) _ _
  rw [← fourierCoeff_comp_indexEquiv B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal)
      (MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv))
    (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data) roleValues]
  rw [show (fun w :
        Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
            data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
          (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
            data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V =>
        MainTheorem.Eq30.restrictedPaperRowFactor data F
          (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal)
          (MainTheorem.Eq30.m4HoistedKeyStatic data V common + priv)
          (fun k => w (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k))) =
      fun w => lemma320PrefixFunction
        (recastTupleFunction (termTwoPrefixRecastLength data) F)
        (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
        (Fin.append
          (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
            E values)
          (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common + w))
      from funext hchart]
  rw [show (fun w :
        Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
            data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
          (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
            data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V =>
        lemma320PrefixFunction
          (recastTupleFunction (termTwoPrefixRecastLength data) F)
          (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
          (Fin.append
            (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
              E values)
            (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common +
              w))) =
      fun w =>
        (fun y => lemma320PrefixFunction
          (recastTupleFunction (termTwoPrefixRecastLength data) F)
          (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
          (Fin.append
            (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
              E values) y))
          (fun i =>
            MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common i + w i)
      from rfl]
  rw [fourierCoeff_tuple_add_left B
    (fun y => lemma320PrefixFunction
      (recastTupleFunction (termTwoPrefixRecastLength data) F)
      (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
      (Fin.append
        (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common +
          E values) y))
    roleValues
    (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common)]
  rw [mul_pow, hCharacter_sq, one_mul]
  rfl

/-- The Term₂ outer chart.

The `M₄` conditional square mass at the Lemma 7.3 key `common` is the Lemma-3.20 restricted mass
of the fixed-prefix function at *some* compression prefix `a`.

This is the Term₂ counterpart of `MainTheorem.Eq30.m1HoistedPrivateChartPresentation`. The
prefix is only asserted to exist; it is not shared pointwise between the `M₄` and `M₂` factors.
This suffices because `termTwoConditionalFirstFactor_le_final` bounds *every* prefix by the same
constant, which is the hypothesis of `MainTheorem.Eq30.avg_sum_mul_le_const_mul_avg_sum_of_exists`.

Both sides are the same average: the `Ψ₇b` and `Δ_{2:m}` batches and the M₄-private block
`(r(4)∖r(2), u_Γ, p_Ω)` are averaged, the private-left roles `(Y,B,T,N)` are summed, and
`(W,Z,P,Q)` is pinned. On the right this is the `t`-block average and `q`-block sum of
`lemma320PrefixFunction` at prefix length `termTwoPrefixLength data`, whose `t` block is
`(r24, Δ_tail, Ω₁, Ω₂, Γ, Ψ₇b)`. The coordinate dictionary relating them is
`termTwoHoistedChartFiber`. -/
theorem termTwoFourthHoisted_exists_prefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5
        data.HN.carriers.psi7a) :
    ∃ a : HVertex (Fin (termTwoPrefixLength data)) V,
      MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
          B F common shared =
        termTwoConditionalFirstFactor data B F a shared := by
  classical
  obtain ⟨pref, transl, E, hE⟩ :=
    termTwoHoistedChartFiber data B F hnormal common shared
  refine ⟨pref, ?_⟩
  rw [termTwoConditionalFirstFactor_eq_avg_tailFiberMass]
  -- Step 1: replace each `M₄` batch square by its chart image, then commute the
  -- `∑ left` past the two batch averages.
  have hA : MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data
        hnormal B F common shared =
      Probability.avg (fun private4 :
          MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
            termTwoConditionalTailFiberMass data B F pref shared
              (fun i => transl i + E ((private4, deltaQ), psiValues) i)))) := by
    unfold MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass
      termTwoConditionalTailFiberMass
    refine Probability.avg_eq_of_const fun private4 => ?_
    have hleft :
        ∀ left :
            Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6
              data.HN.carriers.delta1,
          MainTheorem.Eq30.termTwoFourthRoleSquareMass data hnormal B F
              ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm
                (common, private4)) shared left 0 =
            Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun psiValues :
                  MainTheorem.Eq30.FinalStaticPsi data V =>
                (prefixFourierCoefficientFunction B
                  (lemma320PrefixFunction
                    (recastTupleFunction (termTwoPrefixRecastLength data) F)
                    pref)
                  (Fin.append (termTwoSharedTail shared)
                    (termTwoLeftTail left))
                  (fun i =>
                    transl i + E ((private4, deltaQ), psiValues) i)) ^ 2)) := by
      intro left
      rw [termTwoFourthRoleSquareMass_eq_avg_batchCoeffSquare]
      refine Probability.avg_eq_of_const fun deltaQ => ?_
      refine Probability.avg_eq_of_const fun psiValues => ?_
      exact hE ((private4, deltaQ), psiValues) left
    rw [Finset.sum_congr rfl fun left _ => hleft left]
    rw [← Probability.avg_sum_comm]
    refine Probability.avg_eq_of_const fun deltaQ => ?_
    rw [← Probability.avg_sum_comm]
  rw [hA]
  -- Step 2: collapse the three iterated averages into one average over the
  -- private batch carrier.
  have hB2 :
      Probability.avg (fun private4 :
          MainTheorem.Eq30.TermTwoFourthPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
            termTwoConditionalTailFiberMass data B F pref shared
              (fun i => transl i + E ((private4, deltaQ), psiValues) i)))) =
        Probability.avg (fun values : TermTwoFourthHoistedPrivateBatch data V =>
          termTwoConditionalTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) := by
    rw [← Probability.avg_prod_eq_avg_avg, ← Probability.avg_prod_eq_avg_avg]
  rw [hB2]
  -- Step 3: reindex the private batch by the chart bijection `E`.
  have hC :
      Probability.avg (fun values : TermTwoFourthHoistedPrivateBatch data V =>
          termTwoConditionalTailFiberMass data B F pref shared
            (fun i => transl i + E values i)) =
        Probability.avg (fun Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V =>
          termTwoConditionalTailFiberMass data B F pref shared
            (fun i => transl i + Qt i)) :=
    avg_comp_equiv E
      (fun Qt => termTwoConditionalTailFiberMass data B F pref shared
        (fun i => transl i + Qt i))
  rw [hC]
  -- Step 4: absorb the `t`-block translate.
  exact avg_tuple_add_left transl
    (termTwoConditionalTailFiberMass data B F pref shared)

/--
TR18-006 Lemma 7.3: the frequency disintegration followed by Lemma A.5.

This is the paper's step:

```text
  Term₂ = E_{g,v,r(2),w,q_Ω} ∑_{W,Z,P,Q}
            [ ( E_{r(4)∖r(2),u_Γ,p_Ω,z_{Ψ₇b},q_{Δ}}[ ∑_{Y,B,T,N} λ̂₄² ] )
              ( E_{z_{Ψ₇b},q_{Δ}}[ ∑_{S,D,X} λ̂₂² ] ) ]
        ≤ ( max_{outer, (W,Z,P,Q)} E[ ∑_{Y,B,T,N} λ̂₄² ] ) · ( E[ ∑ λ̂₂² ] ).
```

The uniform bound on the first factor is the hypothesis `hC`, supplied at the
call site by `termTwoConditionalFirstFactor_le_final`; the second factor is the
total M₂ mass `∑ shared, termTwoD1M2PaperFixedStaticSharedFrequencyMass`, which
`sum_termTwoD1M2PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq` identifies
with `‖f₌ᵢ‖₂²`.

The outer static average is not distributed over the M₄/M₂ product (see the
section on `termTwoDisintegrated` above); it is kept inside the `max` on the
first factor, as in the paper.

Proof outline.  The proof uses the hoisted form of Lemma 7.3 from
`Grassmann.Pseudorandom.Lemma73.HoistedTermTwo`:

```text
termTwo = finalFourthSecondBatchMass                       (definitional)
  = E_common ∑_{W,Z,P,Q} M₄(common,·) · M₂(common,·)        (hoisted formation)
  ≤ C · E_common ∑_{W,Z,P,Q} M₂(common,·)                   (Lemma A.5)
  ≤ C · ∑_{W,Z,P,Q} (total M₂ mass)                         (M₂ fold)
```

with the `M₄` uniform bound supplied by `hC` through the existential outer
chart `termTwoFourthHoisted_exists_prefix`.  The M₄ factor's independence of
`S,D,X` is `paperRoleTranslatedSource_fourth_termTwoRoles_indep`.

The M₂ estimate uses the two independence lemmas
(`sum_termTwoSecondRoleSquareMass_left_indep`,
`termTwoSecondRoleSquareMass_fourthPrivate_indep`) and the `M₂` fold
(`avg_sum_termTwoSecondHoisted_le_totalM2Mass`, a Bessel bound over an
injective family of live frequencies, not an exact Parseval identity). -/
theorem termTwo_le_conditionalBound_mul_totalM2Mass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : ℝ)
    (hC : ∀ (a : HVertex (Fin (termTwoPrefixLength data)) V)
        (shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a),
      termTwoConditionalFirstFactor data B F a shared ≤ C) :
    termTwo data hnormal B F ≤
      C *
        ∑ shared :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5
              data.HN.carriers.psi7a,
          termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared := by
  classical
  have hC' :
      ∀ (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V)
        (shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5
            data.HN.carriers.psi7a),
        MainTheorem.Eq30.termTwoFourthHoistedConditionalSquareMass data hnormal
          B F common shared ≤ C := by
    intro common shared
    obtain ⟨a, ha⟩ :=
      termTwoFourthHoisted_exists_prefix data B F hnormal common shared
    rw [ha]
    exact hC a shared
  exact
    MainTheorem.Eq30.finalFourthSecondBatchMass_le_const_mul_totalM2Mass data
      hnormal B hB F C hC'

/--
TR18-006 Lemma 7.3 for Term₂ of equation (30): if `F` is a basis-invariant `{0,1}`-valued
function that is `(idx, eps)`-pseudorandom (`HPseudorandom`), and `idx < l`, then `termTwo` is
at most `MainTheorem.Boundary.pairTermBound` evaluated at the Term₂ dimension and the
level-`idx` Fourier mass of `F`.

The common `(W,Z,P,Q)` frequency maximizes the M₄ first factor.  Lemma 3.20
bounds that fiber uniformly in the outer static
(`termTwoConditionalFirstFactor_le_final`), while Parseval at a fixed static value bounds
the total M₂ mass.
-/
theorem termTwo_le_pairBound
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hidxlt : idx.1 < l) :
    termTwo data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim data.HN.carriers.r24
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6
          data.HN.carriers.delta1)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  have hCbound :
      ∀ (a : HVertex (Fin (termTwoPrefixLength data)) V)
        (shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a),
        termTwoConditionalFirstFactor data B F a shared ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termTwoDim data.HN.carriers.r24
              data.HN.carriers.deltaTail data.HN.carriers.omega1
              data.HN.carriers.omega2 data.HN.carriers.gamma
              data.HN.carriers.psi7b data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5
              data.HN.carriers.psi7a data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6
              data.HN.carriers.delta1 * l)
            eps := fun a shared =>
      termTwoConditionalFirstFactor_le_final data B hB F hBasis h01 hpr hidxlt a shared
  -- Lemma A.5 at the outer key, with the Lemma 3.20 input `hCbound`.
  have hA5 :=
    termTwo_le_conditionalBound_mul_totalM2Mass data B hB F hnormal _ hCbound
  -- The scalar bound, through `termTwoBound_of_sharedProductReduction_theorem213`
  -- at the trivial key `Unit`.
  apply Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213
    (Left := Unit) (Shared := Unit) (Right := Unit)
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := fun _ _ =>
      lemma320FinalBound idx.1
        (FourWiseGeneral.termTwoDim data.HN.carriers.r24
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5
          data.HN.carriers.psi7a data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6
          data.HN.carriers.delta1 * l)
        eps)
    (psi := fun _ _ =>
      ∑ shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5
            data.HN.carriers.psi7a,
        termTwoD1M2PaperFixedStaticSharedFrequencyMass data B F shared)
    (term2 := termTwo data hnormal B F)
    (eta := MainTheorem.Boundary.fourierLevelSqMass B F idx) (eps := eps)
    (r24 := data.HN.carriers.r24)
    (deltaTail := data.HN.carriers.deltaTail)
    (omega1 := data.HN.carriers.omega1)
    (omega2 := data.HN.carriers.omega2)
    (gamma := data.HN.carriers.gamma)
    (psi7b := data.HN.carriers.psi7b)
    (sigma1 := data.HN.carriers.sigma1)
    (sigma3 := data.HN.carriers.sigma3)
    (phi5 := data.HN.carriers.phi5)
    (psi7a := data.HN.carriers.psi7a)
    (sigma2 := data.HN.carriers.sigma2)
    (sigma4 := data.HN.carriers.sigma4)
    (phi6 := data.HN.carriers.phi6)
    (delta1 := data.HN.carriers.delta1)
    heps le_rfl
  · intro _ _
    exact lemma320FinalBound_nonneg _ _ heps
  · intro _ _
    unfold termTwoD1M2PaperFixedStaticSharedFrequencyMass
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Probability.avg_nonneg fun _ => sq_nonneg _
  · refine hA5.trans (le_of_eq ?_)
    rw [Probability.avg_const]
  · exact max'_univ_image_le_of_forall_le _ _ _
      (fun _ => by rw [Probability.avg_const])
  · rw [Probability.avg_const]
    exact
      (sum_termTwoD1M2PaperFixedStaticSharedFrequencyMass_eq_zoomAvgSq
        data B hB F).le

end Grassmann.Pseudorandom.FourWiseCorrelation.Equation30
