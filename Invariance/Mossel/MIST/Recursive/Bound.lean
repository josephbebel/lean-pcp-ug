import Invariance.Mossel.GaussianThreshold.Lipschitz

/-!
# Mossel's recursive MIST bounds

This file proves the recursive upper and lower bounds of Proposition 6.4 of Mossel, *Gaussian
bounds for noise correlation of functions* (the `k`-function form of Majority is Stablest,
MIST), in the deterministic form used by the paper: a two-function bound is applied only at the
correlations appearing in the recursive threshold list, and the one-sided Lipschitz property of
`StabThrmax` and `StabThrmin` comes from the Gaussian threshold calculus.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass
open Gaussian

variable {Ω : Type*} [Fintype Ω]

/--
The one-sided Lipschitz property of the two-function lower Gaussian threshold: for means in
`[0,1]`, if `b ≤ a + δ` with `δ ≥ 0` then `stabThrMin₂ ρ μ b ≤ stabThrMin₂ ρ μ a + δ`.
This is the lower-bound analogue of `StabThrMax₂UpperLipschitz`; it holds for `0 < ρ < 1` by
`stabThrMin₂LowerLipschitz_of_mem_Icc`.
-/
def StabThrMin₂LowerLipschitz (ρ : ℝ) : Prop :=
  ∀ {μ a b δ : ℝ},
    0 ≤ δ →
    0 ≤ μ ∧ μ ≤ 1 →
    0 ≤ a ∧ a ≤ 1 →
    0 ≤ b ∧ b ≤ 1 →
    b ≤ a + δ →
    stabThrMin₂ ρ μ b ≤ stabThrMin₂ ρ μ a + δ

/-- The two-function lower threshold value lies in `[0,1]`. -/
theorem stabThrMin₂_mem_Icc
    {ρ μ ν : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hν : 0 ≤ ν ∧ ν ≤ 1) :
    0 ≤ stabThrMin₂ ρ μ ν ∧ stabThrMin₂ ρ μ ν ≤ 1 := by
  have hcomp : 0 ≤ 1 - ν ∧ 1 - ν ≤ 1 := by
    constructor <;> linarith
  have hJ := borellJ_range μ (1 - ν) ρ hμ hcomp hρ
  constructor
  · simp only [stabThrMin₂]
    exact sub_nonneg.mpr (le_trans hJ.2 (min_le_left μ (1 - ν)))
  · simp only [stabThrMin₂]
    linarith [hJ.1, hμ.2]

/-- `StabThrmin₂` is monotone in its second mean coordinate. -/
theorem stabThrMin₂_monotone_second
    {ρ a b μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hab : a ≤ b) :
    stabThrMin₂ ρ μ a ≤ stabThrMin₂ ρ μ b := by
  have hcomp : 1 - b ≤ 1 - a := by
    linarith
  have hmono :
      stabThrMax₂ ρ μ (1 - b) ≤ stabThrMax₂ ρ μ (1 - a) :=
    stabThrMax₂_monotone_second (ρ := ρ) (μ := μ) hρ hcomp
  simp only [stabThrMin₂, stabThrMax₂] at *
  linarith

/-- `StabThrmin₂` is `1`-Lipschitz in its second mean coordinate on `[0,1]`. -/
theorem stabThrMin₂_lipschitz_second
    {ρ μ a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) :
    |stabThrMin₂ ρ μ a - stabThrMin₂ ρ μ b| ≤ |a - b| := by
  have hcompa : 0 ≤ 1 - a ∧ 1 - a ≤ 1 := by
    constructor <;> linarith
  have hcompb : 0 ≤ 1 - b ∧ 1 - b ≤ 1 := by
    constructor <;> linarith
  have hlip :=
    stabThrMax₂_lipschitz_second
      (ρ := ρ) (μ := μ) (a := 1 - a) (b := 1 - b)
      hρ hμ hcompa hcompb
  have hleft :
      |stabThrMin₂ ρ μ a - stabThrMin₂ ρ μ b|
        =
      |stabThrMax₂ ρ μ (1 - a) - stabThrMax₂ ρ μ (1 - b)| := by
    simp only [stabThrMin₂, stabThrMax₂]
    have h :
        μ - borellJ μ (1 - a) ρ - (μ - borellJ μ (1 - b) ρ)
          =
        -(borellJ μ (1 - a) ρ - borellJ μ (1 - b) ρ) := by
      ring
    rw [h, abs_neg]
  have hright : |(1 - a) - (1 - b)| = |a - b| := by
    have h : (1 - a) - (1 - b) = -(a - b) := by
      ring
    rw [h, abs_neg]
  rw [hleft]
  rw [hright] at hlip
  exact hlip

theorem stabThrMin₂LowerLipschitz_of_mem_Icc
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    StabThrMin₂LowerLipschitz ρ := by
  intro μ a b δ hδ hμ ha hb hb_le
  by_cases hab : a ≤ b
  · have habs : |b - a| ≤ δ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
      linarith
    have hlip :=
      stabThrMin₂_lipschitz_second
        (ρ := ρ) (μ := μ) (a := b) (b := a) hρ hμ hb ha
    have hdiff :
        stabThrMin₂ ρ μ b - stabThrMin₂ ρ μ a ≤ δ := by
      have hle_abs :
          stabThrMin₂ ρ μ b - stabThrMin₂ ρ μ a
            ≤ |stabThrMin₂ ρ μ b - stabThrMin₂ ρ μ a| :=
        le_abs_self _
      linarith
    linarith
  · have hba : b ≤ a := le_of_not_ge hab
    have hmono := stabThrMin₂_monotone_second (ρ := ρ) (μ := μ) hρ hba
    linarith

/--
Range bound for the recursive lower threshold list.  The shape condition is
the paper's `k - 1` correlations for `k` means.
-/
theorem stabThrMinList_mem_Icc :
    ∀ (ρs μs : List ℝ),
      ρs.length + 1 = μs.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      (∀ μ ∈ μs, 0 ≤ μ ∧ μ ≤ 1) →
      0 ≤ stabThrMinList ρs μs ∧ stabThrMinList ρs μs ≤ 1
  | [], μs, hlen, _hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          cases μs with
          | nil =>
              simpa using hμ μ (by simp)
          | cons ν μs =>
              simp at hlen
  | ρ :: ρs, μs, hlen, hρ, hμ => by
      cases μs with
      | nil =>
          simp at hlen
      | cons μ μs =>
          have htail_len : ρs.length + 1 = μs.length := by
            simp at hlen
            exact hlen
          have htail :
              0 ≤ stabThrMinList ρs μs ∧ stabThrMinList ρs μs ≤ 1 :=
            stabThrMinList_mem_Icc ρs μs htail_len
              (fun ρ' hρ' => hρ ρ' (by simp [hρ']))
              (fun μ' hμ' => hμ μ' (by simp [hμ']))
          exact stabThrMin₂_mem_Icc
            (hρ ρ (by simp))
            (hμ μ (by simp))
            htail

/--
Recursive upper bound of Proposition 6.4 of Mossel's paper.

For each split in the recursion, assume the corresponding two-function upper
Gaussian bound with additive error `ε`.  Then the product of all factors is
bounded by the recursive `StabThrmax` value plus one copy of `ε` per
correlation.
-/
theorem mistUpperBound_of_listTwoFunctionBound (p : FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (ρs : List ℝ) (F : List (Ω → ℝ)),
      ρs.length + 1 = F.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      listFunctionsMemIcc F →
      (∀ {ρ : ℝ}, ρ ∈ ρs →
        ∀ (f g : Ω → ℝ),
          (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
          (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
          p.avg (fun ω : Ω => f ω * g ω)
            ≤ stabThrMax₂ ρ (p.avg f) (p.avg g) + ε) →
      p.avg (listPointwiseProduct F)
        ≤ stabThrMaxList ρs (listMeans p F) + (ρs.length : ℝ) * ε
  | [], F, hlen, _hρ, hF, _hTwo => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          cases Fs with
          | nil =>
              have hprod : listPointwiseProduct [f] = f := by
                funext ω
                simp [listPointwiseProduct]
              simp [hprod, listMeans]
          | cons g Fs =>
              simp at hlen
  | ρ :: ρs, F, hlen, hρList, hF, hTwo => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          rcases hF with ⟨hf, hFs⟩
          have htail_len : ρs.length + 1 = Fs.length := by
            simp at hlen
            exact hlen
          have hρtail : ∀ ρ' ∈ ρs, 0 < ρ' ∧ ρ' < 1 := by
            intro ρ' hρ'
            exact hρList ρ' (by simp [hρ'])
          have hTwoTail :
              ∀ {ρ' : ℝ}, ρ' ∈ ρs →
                ∀ (f g : Ω → ℝ),
                  (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
                  (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
                  p.avg (fun ω : Ω => f ω * g ω)
                    ≤ stabThrMax₂ ρ' (p.avg f) (p.avg g) + ε := by
            intro ρ' hρ' f g hf hg
            exact hTwo (ρ := ρ') (by simp [hρ']) f g hf hg
          have htail :=
            mistUpperBound_of_listTwoFunctionBound
              p hε ρs Fs htail_len hρtail hFs hTwoTail
          have htail_range :
              0 ≤ stabThrMaxList ρs (listMeans p Fs) ∧
                stabThrMaxList ρs (listMeans p Fs) ≤ 1 := by
            refine stabThrMaxList_mem_Icc ρs (listMeans p Fs) ?_
              hρtail ?_
            · simp [listMeans, htail_len]
            · intro μ hμ
              rw [listMeans, List.mem_map] at hμ
              rcases hμ with ⟨g, hg_mem, rfl⟩
              exact avg_mem_Icc p g
                (listFunctionsMemIcc_of_mem hFs hg_mem)
          have htail_product_range :
              0 ≤ p.avg (listPointwiseProduct Fs) ∧
                p.avg (listPointwiseProduct Fs) ≤ 1 :=
            avg_mem_Icc p (listPointwiseProduct Fs)
              (listPointwiseProduct_mem_Icc hFs)
          have hf_mean_range :
              0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
            avg_mem_Icc p f hf
          let δ : ℝ := (ρs.length : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_le_delta :
              p.avg (listPointwiseProduct Fs)
                ≤ stabThrMaxList ρs (listMeans p Fs) + δ := by
            simpa [δ] using htail
          have htwo :
              p.avg (listPointwiseProduct (f :: Fs))
                ≤
              stabThrMax₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs)) + ε := by
            have hbase :=
              hTwo (ρ := ρ) (by simp) f (listPointwiseProduct Fs) hf
                (listPointwiseProduct_mem_Icc hFs)
            simpa [listPointwiseProduct] using hbase
          have hlip :
              stabThrMax₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs))
                ≤
              stabThrMax₂ ρ (p.avg f) (stabThrMaxList ρs (listMeans p Fs)) +
                δ :=
            stabThrMax₂UpperLipschitz_of_mem_Icc (hρList ρ (by simp))
              hδ_nonneg hf_mean_range htail_product_range htail_range
              htail_le_delta
          calc
            p.avg (listPointwiseProduct (f :: Fs))
                ≤
              stabThrMax₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs)) + ε :=
                htwo
            _ ≤
              (stabThrMax₂ ρ (p.avg f) (stabThrMaxList ρs (listMeans p Fs)) +
                δ) + ε := by
                linarith
            _ =
              stabThrMaxList (ρ :: ρs) (listMeans p (f :: Fs)) +
                ((ρ :: ρs).length : ℝ) * ε := by
                simp [listMeans, δ]
                ring

/--
Recursive lower bound of Proposition 6.4 of Mossel's paper.

For each split in the recursion, assume the corresponding two-function lower
Gaussian bound with additive error `ε`.  The recursive lower `StabThrmin`
profile then bounds the product expectation from below, with one copy of `ε`
paid per correlation.
-/
theorem mistLowerBound_of_listTwoFunctionBound (p : FiniteProbabilityMass Ω)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (ρs : List ℝ) (F : List (Ω → ℝ)),
      ρs.length + 1 = F.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      listFunctionsMemIcc F →
      (∀ {ρ : ℝ}, ρ ∈ ρs →
        ∀ (f g : Ω → ℝ),
          (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
          (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
          stabThrMin₂ ρ (p.avg f) (p.avg g) - ε
            ≤ p.avg (fun ω : Ω => f ω * g ω)) →
      stabThrMinList ρs (listMeans p F) - (ρs.length : ℝ) * ε
        ≤ p.avg (listPointwiseProduct F)
  | [], F, hlen, _hρ, hF, _hTwo => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          cases Fs with
          | nil =>
              have hprod : listPointwiseProduct [f] = f := by
                funext ω
                simp [listPointwiseProduct]
              simp [hprod, listMeans]
          | cons g Fs =>
              simp at hlen
  | ρ :: ρs, F, hlen, hρList, hF, hTwo => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          rcases hF with ⟨hf, hFs⟩
          have htail_len : ρs.length + 1 = Fs.length := by
            simp at hlen
            exact hlen
          have hρtail : ∀ ρ' ∈ ρs, 0 < ρ' ∧ ρ' < 1 := by
            intro ρ' hρ'
            exact hρList ρ' (by simp [hρ'])
          have hTwoTail :
              ∀ {ρ' : ℝ}, ρ' ∈ ρs →
                ∀ (f g : Ω → ℝ),
                  (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
                  (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
                  stabThrMin₂ ρ' (p.avg f) (p.avg g) - ε
                    ≤ p.avg (fun ω : Ω => f ω * g ω) := by
            intro ρ' hρ' f g hf hg
            exact hTwo (ρ := ρ') (by simp [hρ']) f g hf hg
          have htail :=
            mistLowerBound_of_listTwoFunctionBound
              p hε ρs Fs htail_len hρtail hFs hTwoTail
          have htail_product_range :
              0 ≤ p.avg (listPointwiseProduct Fs) ∧
                p.avg (listPointwiseProduct Fs) ≤ 1 :=
            avg_mem_Icc p (listPointwiseProduct Fs)
              (listPointwiseProduct_mem_Icc hFs)
          have htail_min_range :
              0 ≤ stabThrMinList ρs (listMeans p Fs) ∧
                stabThrMinList ρs (listMeans p Fs) ≤ 1 := by
            refine stabThrMinList_mem_Icc ρs (listMeans p Fs) ?_
              hρtail ?_
            · simp [listMeans, htail_len]
            · intro μ hμ
              rw [listMeans, List.mem_map] at hμ
              rcases hμ with ⟨g, hg_mem, rfl⟩
              exact avg_mem_Icc p g
                (listFunctionsMemIcc_of_mem hFs hg_mem)
          have hf_mean_range :
              0 ≤ p.avg f ∧ p.avg f ≤ 1 :=
            avg_mem_Icc p f hf
          let δ : ℝ := (ρs.length : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_to_lip :
              stabThrMinList ρs (listMeans p Fs)
                ≤ p.avg (listPointwiseProduct Fs) + δ := by
            linarith
          have hlip :
              stabThrMin₂ ρ (p.avg f)
                  (stabThrMinList ρs (listMeans p Fs))
                ≤
              stabThrMin₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs)) +
                δ :=
            stabThrMin₂LowerLipschitz_of_mem_Icc (hρList ρ (by simp))
              hδ_nonneg hf_mean_range htail_product_range htail_min_range
              htail_to_lip
          have htwo :
              stabThrMin₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs)) - ε
                ≤ p.avg (listPointwiseProduct (f :: Fs)) := by
            have hbase :=
              hTwo (ρ := ρ) (by simp) f (listPointwiseProduct Fs) hf
                (listPointwiseProduct_mem_Icc hFs)
            simpa [listPointwiseProduct] using hbase
          calc
            stabThrMinList (ρ :: ρs) (listMeans p (f :: Fs)) -
                ((ρ :: ρs).length : ℝ) * ε
                =
              stabThrMin₂ ρ (p.avg f) (stabThrMinList ρs (listMeans p Fs)) -
                (δ + ε) := by
                simp [listMeans, δ]
                ring
            _ ≤
              stabThrMin₂ ρ (p.avg f) (p.avg (listPointwiseProduct Fs)) -
                ε := by
                linarith
            _ ≤ p.avg (listPointwiseProduct (f :: Fs)) := htwo

end FiniteProbabilityMass

end

end Invariance.Mossel
