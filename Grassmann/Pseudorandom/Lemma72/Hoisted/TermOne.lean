import Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne
import Grassmann.Pseudorandom.Eq30.Third.VFinalBatches

/-!
# Lemma 7.2: the first term with the `r13` block in the key

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. `MainTheorem.Eq30.paperNativeTermOne` writes the first term of
equation (30) as a conditional product over a common key, with the `Fin r13` block among the
private first-row (`M1`) variables. The paper's first term conditions on the block common to
the first-row and third-row factors; the `rRows` block is `finrank ((Q₀ ⊓ Q₁) ⊓ Q₂)`, the
paper's `r₁₂₃`, which lies inside `r(1) ∩ r(3)`. For a `Basis26.NormalForm` the count `r13` is
`0` (`Basis26.NormalForm.r13_eq_zero`). The paper's `r(1)\r(3) = r₁₂₄` is not a separate block
of the normal form: its directions lie in the `v` block (`RS₁ ⊓ RS₂`), where
`Basis26.isThirdRowVariable` is false, and for the first term the paper treats `v` and
`r(1)\r(3)` identically.

This file defines the *hoisted* form `paperNativeTermOneHoisted`, in which the `Fin r13`
assignment `ρ` is a second key argument next to `common`. The index types `TermOne*Index` are
unchanged, so results stated over `FinalM1PrivateBatch` still apply; the private first-row
variables are split as

```text
TermOneFirstPrivateIndex data  ≃  Fin r13 ⊕ TermOneFirstPrivateRestIndex data
```

(`termOneFirstPrivateRecombineEquiv`). Both factors read `ρ` only through
`termOneStaticOuterEquiv.symm`, as a block of the static assignment.

The file also relates the hoisted masses to those of `paperNativeTermOne`
(`avg_firstHoistedConditionalSquareMass_eq_firstConditional`: the first-row mass there is the
`ρ`-average of the hoisted one; `thirdHoistedConditionalSquareMass_zero`: the third-row mass
there is the hoisted one at `ρ = 0`), proves that the complete third-row average does not depend
on the private first-row variables other than `ρ`
(`avg_thirdSquareFinal_recombine_eq_thirdHoisted`), and bounds the third-row marginal by the
zoom-level square mass (`avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The private first-row outer coordinates other than the `Fin r13` block: the `v` block (which
contains the paper's `r(1)\r(3)`) and the `P` copies of `Ω₁`, `Ω₂`. -/
abbrev MainTheorem.Eq30.TermOneFirstPrivateRestIndex
    (data : Basis26.NormalForm A) :=
  Fin data.HN.carriers.v ⊕
    (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2)

/-- The private first-row assignment with `Fin r13` block `ρ` and remaining coordinates
`rest`. -/
def MainTheorem.Eq30.termOneFirstPrivateRecombine
    (data : Basis26.NormalForm A) (V : Type v)
    (rho : Fin data.HN.carriers.r13 → V)
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) :
    MainTheorem.Eq30.TermOneFirstPrivateIndex data → V
  | Sum.inl (Sum.inl i) => rho i
  | Sum.inl (Sum.inr i) => rest (Sum.inl i)
  | Sum.inr i => rest (Sum.inr i)

/-- The `Fin r13` block of `termOneFirstPrivateRecombine ρ rest` is `ρ`. -/
theorem MainTheorem.Eq30.termOneFirstPrivateRecombine_rho
    (data : Basis26.NormalForm A) (V : Type v)
    (rho : Fin data.HN.carriers.r13 → V)
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V)
    (i : Fin data.HN.carriers.r13) :
    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest
        (Sum.inl (Sum.inl i)) = rho i := rfl

/-- The `Ω` half of the recombined M1-private assignment is the `Ω` half of
`rest`. -/
theorem MainTheorem.Eq30.termOneFirstPrivateRecombine_omega
    (data : Basis26.NormalForm A) (V : Type v)
    (rho : Fin data.HN.carriers.r13 → V)
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V)
    (o : Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2) :
    MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest
        (Sum.inr o) = rest (Sum.inr o) := rfl

/-- `termOneFirstPrivateRecombine 0 0 = 0`. -/
theorem MainTheorem.Eq30.termOneFirstPrivateRecombine_zero_zero
    (data : Basis26.NormalForm A) (V : Type v) [Zero V] :
    MainTheorem.Eq30.termOneFirstPrivateRecombine data V 0 0 =
      (0 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) := by
  funext i
  rcases i with (i | i) | i <;> rfl

/-- `termOneFirstPrivateRecombine` as a bijection between pairs `(ρ, rest)` and private
first-row assignments. -/
def MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv
    (data : Basis26.NormalForm A) (V : Type v) :
    ((Fin data.HN.carriers.r13 → V) ×
        (MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V)) ≃
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) where
  toFun p := MainTheorem.Eq30.termOneFirstPrivateRecombine data V p.1 p.2
  invFun f :=
    (fun i => f (Sum.inl (Sum.inl i)),
      fun j =>
        match j with
        | Sum.inl i => f (Sum.inl (Sum.inr i))
        | Sum.inr o => f (Sum.inr o))
  left_inv := by
    rintro ⟨rho, rest⟩
    refine Prod.ext rfl ?_
    funext j
    rcases j with j | j <;> rfl
  right_inv := by
    intro f
    funext i
    rcases i with (i | i) | i <;> rfl

/-! ## The hoisted conditional masses -/

/-- **The first-row conditional square mass at the key `(common, ρ)`.** The average over the
remaining private first-row variables, `Δ_P` and the final `Γ̄` of the sum over left roles of the
first-row coefficient square.

The integrand is that of `MainTheorem.Eq30.firstConditionalSquareMass`; only the `Fin r13`
block is moved out of the average into the key. In the paper (Lemma 7.2) the first factor
averages over `v, r(1)\r(3), p_{Ω₁∪Ω₂}, p_{Δ_{2:m}}, u_Γ̄`; here the `v` block already contains
the paper's `r(1)\r(3)`. -/
noncomputable def MainTheorem.Eq30.firstHoistedConditionalSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun rest :
      MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
    Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
          MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
            data hnormal B F shared left
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho
                    rest), 0))
            gammaBar deltaP)))

/-- **The third-row conditional square mass at the key `(common, ρ)`.** The average over the
third-row private block, `Δ_Q` and the final `Γ̄` of the sum over residual roles of the third-row
coefficient square, with the remaining private first-row variables set to zero.

This matches the paper's second factor: `λ₃` does not depend on `v` or on `r(1)\r(3)`, and reads
the two `Ω` copies only through their sum. Unlike `thirdConditionalSquareMass`, the `Fin r13`
block is not set to zero but given by `ρ`. -/
noncomputable def MainTheorem.Eq30.thirdHoistedConditionalSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun thirdPrivate :
      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F shared residual
            ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              ((common,
                  MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho 0),
                thirdPrivate))
            gammaBar deltaQ)))

/-- **The first term of equation (30) at the hoisted key.** The average over the key
`(common, ρ)` of the sum over shared frequencies of the product of the first-row and third-row
conditional masses. -/
noncomputable def MainTheorem.Eq30.paperNativeTermOneHoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
    Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        MainTheorem.Eq30.firstHoistedConditionalSquareMass
            data hnormal B F common rho shared *
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared))

/-! ## Relations to the unhoisted objects -/

/-- The first-row conditional mass `firstConditionalSquareMass` is the `ρ`-average of the
hoisted one (finite Fubini and `termOneFirstPrivateRecombineEquiv`). -/
theorem MainTheorem.Eq30.avg_firstHoistedConditionalSquareMass_eq_firstConditional
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F common rho shared) =
      MainTheorem.Eq30.firstConditionalSquareMass
        data hnormal B F common shared := by
  classical
  set G : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) → ℝ :=
    fun firstPrivate =>
      Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ left : Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6,
            MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
              data hnormal B F shared left
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, firstPrivate), 0))
              gammaBar deltaP)) with hG
  have hstep :
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.firstHoistedConditionalSquareMass
            data hnormal B F common rho shared) =
        Probability.avg (fun p : (Fin data.HN.carriers.r13 → V) ×
            (MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) =>
          G (MainTheorem.Eq30.termOneFirstPrivateRecombine data V p.1 p.2)) := by
    rw [Probability.avg_prod_eq_avg_avg
      (fun rho : Fin data.HN.carriers.r13 → V =>
        fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          G (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest))]
    rfl
  rw [hstep]
  have hre :
      Probability.avg (fun p : (Fin data.HN.carriers.r13 → V) ×
          (MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) =>
        G (MainTheorem.Eq30.termOneFirstPrivateRecombine data V p.1 p.2)) =
      Probability.avg G :=
    avg_comp_equiv
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V) G
  rw [hre, hG]
  rfl

/-- The third-row conditional mass `thirdConditionalSquareMass` is the hoisted one at
`ρ = 0`. -/
theorem MainTheorem.Eq30.thirdHoistedConditionalSquareMass_zero
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.thirdHoistedConditionalSquareMass
        data hnormal B F common 0 shared =
      MainTheorem.Eq30.thirdConditionalSquareMass
        data hnormal B F common shared := by
  unfold MainTheorem.Eq30.thirdHoistedConditionalSquareMass
    MainTheorem.Eq30.thirdConditionalSquareMass
  rw [MainTheorem.Eq30.termOneFirstPrivateRecombine_zero_zero data V]

/-! ## Independence of the third-row factor from the private first-row variables -/

/-- **The third-row square does not depend on `v`.** In final coordinates the third-row
coefficient square does not depend on the `v` part of the private first-row block.

This is the paper's remark that "λ₃ does not depend on `v, r(1)\r(3)`", where the paper's
`r(1)\r(3) = r₁₂₄` lies inside the `v` block. The statement is pointwise. Its geometric content
is `Basis26.Source.basis26ThirdRowV_eq_zero`, transported to the third-row amplitude and its
fibers by `MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_v` and, in the batch
coordinates before step 3, by `MainTheorem.Eq30.thirdRowFiber_v_invariant`. The passage from
those coordinates to the final ones uses `semanticOuterGammaBarEquivFinal_symm_core_base` and its
siblings (the `v` block lies in the `Base` factor of `cleanKStaticOuterGammaBarSeparateEquiv`,
which the change of the `Gamma`/`GammaBar` pair does not affect) and
`termOneStaticOuterEquiv_symm_core_nonV`. -/
theorem MainTheorem.Eq30.thirdSquareFinal_v_invariant
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first first' : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (hfirst : ∀ x, (∀ i : Fin data.HN.carriers.v,
        x ≠ Sum.inl (Sum.inr i)) → first x = first' x)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (delta : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)) gammaBar delta =
      MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first'), third)) gammaBar delta := by
  unfold MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact congrArg (fun x : ℝ => x ^ 2)
    (MainTheorem.Eq30.thirdSplitRowFourierCoeff_termOneOuter_v_invariant
      data hnormal B hB F common first first' hfirst third gammaBar 0 0 delta _)

/-- **The third-row average ignores the remaining private first-row variables.** At a fixed key
`(common, ρ)`, the complete third-row average (over the third-row private block, `Δ_Q` and the
final `Γ̄`) at the private first-row assignment `termOneFirstPrivateRecombine ρ rest` does not
depend on `rest`. The `Ω` part of `rest` drops out because it is a translation of the averaged
`Q` copy (`avg_thirdPrivate_thirdSquareFinal_clear_firstOmega`), and the `v` part because the
third-row square does not depend on it (`thirdSquareFinal_v_invariant`). -/
theorem MainTheorem.Eq30.avg_thirdSquareFinal_recombine_eq_thirdHoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V) :
    Probability.avg (fun thirdPrivate :
        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun gammaBar :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
              data hnormal B F shared residual
              ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common,
                    MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                      rho rest), thirdPrivate))
              gammaBar deltaQ))) =
      MainTheorem.Eq30.thirdHoistedConditionalSquareMass
        data hnormal B F common rho shared := by
  classical
  rw [MainTheorem.Eq30.avg_thirdPrivate_thirdSquareFinal_clear_firstOmega
    data hnormal B hB F shared common
    (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)]
  unfold MainTheorem.Eq30.thirdHoistedConditionalSquareMass
  refine congrArg Probability.avg (funext fun thirdPrivate => ?_)
  refine congrArg Probability.avg (funext fun deltaQ => ?_)
  refine congrArg Probability.avg (funext fun gammaBar => ?_)
  refine Finset.sum_congr rfl (fun residual _ => ?_)
  refine MainTheorem.Eq30.thirdSquareFinal_v_invariant
    data hnormal B hB F shared residual common _ _ ?_ thirdPrivate
    gammaBar deltaQ
  rintro (x | x) hx
  · rcases x with x | x
    · rfl
    · exact absurd rfl (hx x)
  · rfl

/-- **The hoisted third-row mass as an average over the remaining private variables.** The
hoisted third-row conditional mass equals the same average with `rest` averaged instead of set to
zero. It follows from `avg_thirdPrivate_thirdSquareFinal_clear_firstOmega` and
`thirdSquareFinal_v_invariant`. -/
theorem MainTheorem.Eq30.thirdHoistedConditionalSquareMass_eq_avg_rest
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.thirdHoistedConditionalSquareMass
        data hnormal B F common rho shared =
      Probability.avg (fun rest :
          MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
        Probability.avg (fun thirdPrivate :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual
                  ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                    ((common,
                        MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                          rho rest), thirdPrivate))
                  gammaBar deltaQ)))) := by
  classical
  have hpoint : ∀ rest :
      MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V,
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                        rho rest), thirdPrivate))
                gammaBar deltaQ))) =
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared :=
    fun rest =>
      MainTheorem.Eq30.avg_thirdSquareFinal_recombine_eq_thirdHoisted
        data hnormal B hB F common rho shared rest
  rw [show (fun rest :
        MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
      Probability.avg (fun thirdPrivate :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual
                ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                  ((common,
                      MainTheorem.Eq30.termOneFirstPrivateRecombine data V
                        rho rest), thirdPrivate))
                gammaBar deltaQ))) ) = _ from funext hpoint,
    Probability.avg_const]

/-! ## The third-row marginal over the hoisted key -/

/-- The third-row marginal over the key `(common, ρ)` is a single average over the final
static outer assignments.

The proof follows `avg_thirdConditionalSquareMass_eq_avg_outer`, with the additional
reindexing `(ρ, rest) ≃ first` by `termOneFirstPrivateRecombineEquiv`: the outer assignments
`common × ρ × rest × third` form the same product as `common × first × third`. -/
theorem MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_avg_outer
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared)) =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar deltaQ))) := by
  classical
  let G : MainTheorem.Eq30.FinalStaticOuter data V → ℝ := fun outer =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
            data hnormal B F shared residual outer gammaBar deltaQ))
  let H : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) →
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) → ℝ :=
    fun common first =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, first), third)))
  have hmass : ∀ (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
      (rho : Fin data.HN.carriers.r13 → V),
      MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared =
        Probability.avg (fun rest :
            MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          H common
            (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)) :=
    fun common rho =>
      MainTheorem.Eq30.thirdHoistedConditionalSquareMass_eq_avg_rest
        data hnormal B hB F common rho shared
  have hrho : ∀ common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V,
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared) =
        Probability.avg (H common) := by
    intro common
    rw [show (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared) =
        (fun rho : Fin data.HN.carriers.r13 → V =>
          Probability.avg (fun rest :
              MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
            H common
              (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest)))
        from funext fun rho => hmass common rho]
    rw [← Probability.avg_prod_eq_avg_avg
      (fun rho : Fin data.HN.carriers.r13 → V =>
        fun rest : MainTheorem.Eq30.TermOneFirstPrivateRestIndex data → V =>
          H common
            (MainTheorem.Eq30.termOneFirstPrivateRecombine data V rho rest))]
    exact avg_comp_equiv
      (MainTheorem.Eq30.termOneFirstPrivateRecombineEquiv data V) (H common)
  calc
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared)) =
        Probability.avg (fun common :
            MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          Probability.avg (fun first :
              MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, first), third))))) :=
      congrArg Probability.avg (funext hrho)
    _ = Probability.avg (fun pair :
            ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
              (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
            (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) =>
          G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm pair)) := by
      rw [Probability.avg_prod_eq_avg_avg
        (fun p : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
            (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) =>
          fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
            G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
              (p, third)))]
      rw [Probability.avg_prod_eq_avg_avg
        (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
            Probability.avg (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              G ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
                ((common, first), third))))]
    _ = Probability.avg G :=
      avg_comp_equiv (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm G

/-- The third-row marginal over the hoisted key, written as a sum over residual roles of
complete static averages (Parseval). -/
theorem MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_sum_residual
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F common rho shared)) =
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                residual) ^ 2) := by
  classical
  rw [MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_avg_outer
    data hnormal B hB F shared]
  have h1 :
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun gammaBar :
              MainTheorem.Eq30.FinalStaticGammaBar data V =>
            ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
              MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                data hnormal B F shared residual outer gammaBar deltaQ))) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar
                  deltaQ))) := by
    rw [show (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            Probability.avg (fun gammaBar :
                MainTheorem.Eq30.FinalStaticGammaBar data V =>
              ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar deltaQ))) =
        (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun deltaQ :
                MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun gammaBar :
                  MainTheorem.Eq30.FinalStaticGammaBar data V =>
                MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
                  data hnormal B F shared residual outer gammaBar deltaQ)))
        from ?_]
    · exact Probability.avg_sum_comm _
    · funext outer
      rw [← Probability.avg_sum_comm]
      exact congrArg Probability.avg (funext fun deltaQ => Probability.avg_sum_comm _)
  rw [h1]
  exact Finset.sum_congr rfl fun residual _ =>
    MainTheorem.Eq30.avg_thirdSquareFinal_batches_eq_avg_static
      data hnormal B hB F shared residual

/-- **The third-row marginal bound at the hoisted key.** The average over the key `(common, ρ)`
of the sum over shared frequencies of the third-row conditional mass is at most the average of
the squared zoom-level table `theorem213ZoomLevelTable F idx`.

`avg_sum_thirdConditionalSquareMass_le_zoomAvgSq` averages the mass with `ρ = 0` over a proper
subset of the static assignments, so it does not give this statement; the proof is the same. -/
theorem MainTheorem.Eq30.avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun common :
        MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  rw [show (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          ∑ shared : Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right,
            MainTheorem.Eq30.thirdHoistedConditionalSquareMass
              data hnormal B F common rho shared)) =
      (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
            MainTheorem.Eq30.thirdHoistedConditionalSquareMass
              data hnormal B F common rho shared))
      from funext fun common => Probability.avg_sum_comm _]
  rw [Probability.avg_sum_comm]
  have hrow : ∀ shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right,
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared)) =
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          Probability.avg (fun static :
              HVertex (data.source.simultaneousStaticIndex A) V =>
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                (data.paperRows hnormal) 2 static
                (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                  residual) ^ 2) := fun shared =>
    MainTheorem.Eq30.avg_avg_thirdHoistedConditionalSquareMass_eq_sum_residual
      data hnormal B hB F shared
  rw [show (fun shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right =>
      Probability.avg (fun common :
          MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
        Probability.avg (fun rho : Fin data.HN.carriers.r13 → V =>
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared))) = _ from funext hrow]
  rw [← MainTheorem.Eq30.sum_avg_paperSplitRowFourierCoeff_sq_eq_zoomAvgSq
    data (data.paperRows hnormal) B hB F 2]
  have hprod :
      ∑ p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
              (data.paperRows hnormal) 2 static
              (MainTheorem.Eq30.m3RoleLiveFrequency data p.1 p.2) ^
            2) =
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
            Probability.avg (fun static :
                HVertex (data.source.simultaneousStaticIndex A) V =>
              MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                  (data.paperRows hnormal) 2 static
                  (MainTheorem.Eq30.m3RoleLiveFrequency data shared
                    residual) ^
                2) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  exact sum_comp_injective_le_sum_univ
    (fun p : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right ×
        Eq29.PaperFrequency.TermOneResidual V
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.psi7a data.HN.carriers.delta1 =>
      MainTheorem.Eq30.m3RoleLiveFrequency data p.1 p.2)
    (MainTheorem.Eq30.m3RoleLiveFrequency_injective data hnormal)
    (fun liveFrequency =>
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 2 static liveFrequency ^ 2))
    (fun _ => Probability.avg_nonneg fun _ => sq_nonneg _)

/-! ## Nonnegativity -/

/-- The hoisted first-row conditional mass is nonnegative (an average of sums of squares). -/
theorem MainTheorem.Eq30.firstHoistedConditionalSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    0 ≤ MainTheorem.Eq30.firstHoistedConditionalSquareMass
      data hnormal B F common rho shared := by
  unfold MainTheorem.Eq30.firstHoistedConditionalSquareMass
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ =>
    Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The hoisted third-row conditional mass is nonnegative (an average of sums of squares). -/
theorem MainTheorem.Eq30.thirdHoistedConditionalSquareMass_nonneg
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (rho : Fin data.HN.carriers.r13 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    0 ≤ MainTheorem.Eq30.thirdHoistedConditionalSquareMass
      data hnormal B F common rho shared := by
  unfold MainTheorem.Eq30.thirdHoistedConditionalSquareMass
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ =>
    Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Grassmann.Pseudorandom
