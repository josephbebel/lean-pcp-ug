import Invariance.Mossel.GaussianThreshold.Bounds
import Invariance.Mossel.ARIT.ProductIndependence

/-!
# Recursive product bound from the two-function MIST bound

The proof of Proposition 6.4 of Mossel, *Gaussian bounds for noise correlation of functions*,
applies the two-function Majority is Stablest (MIST) theorem iteratively to `f₁` and `f₂⋯f_k`,
then to the tail, and uses the product-influence lemma (Lemma 6.5) to justify the hypotheses.
This file formalizes the deterministic recursive expectation/threshold part of that argument.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- Means of a list of observables under a finite probability mass. -/
def listMeans (P : FiniteProbabilityMass Ω) (F : List (Ω → ℝ)) : List ℝ :=
  F.map P.avg

/--
The one-sided Lipschitz property of the two-function upper Gaussian threshold: for means in
`[0,1]`, if `a ≤ b + δ` with `δ ≥ 0` then `stabThrMax₂ ρ μ a ≤ stabThrMax₂ ρ μ b + δ`.
This is the property used when the recursive tail product expectation is known only up to an
additive error.
-/
def StabThrMax₂UpperLipschitz (ρ : ℝ) : Prop :=
  ∀ {μ a b δ : ℝ},
    0 ≤ δ →
    0 ≤ μ ∧ μ ≤ 1 →
    0 ≤ a ∧ a ≤ 1 →
    0 ≤ b ∧ b ≤ 1 →
    a ≤ b + δ →
    stabThrMax₂ ρ μ a ≤ stabThrMax₂ ρ μ b + δ

omit [Fintype Ω] in
/-- Membership form of `listFunctionsMemIcc`. -/
theorem listFunctionsMemIcc_of_mem :
    ∀ {F : List (Ω → ℝ)}, listFunctionsMemIcc F →
      ∀ {f : Ω → ℝ}, f ∈ F → ∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1
  | [], _hF, f, hf, _ω => by
      simp at hf
  | g :: Fs, hF, f, hf, ω => by
      rcases hF with ⟨hg, hFs⟩
      simp at hf
      rcases hf with rfl | hf
      · exact hg ω
      · exact listFunctionsMemIcc_of_mem hFs hf ω

/--
The deterministic recursive upper bound of Proposition 6.4 of Mossel's paper.

Assume a two-function upper bound with error `ε` for every split used in the
recursion, and assume the Gaussian threshold is one-sided Lipschitz in the
second mean.  Then the product of a list of `k` bounded factors is bounded by
the recursive `StabThrmax` value plus `(k-1)ε`.
-/
theorem avg_listPointwiseProduct_le_stabThrMaxList_add
    (P : FiniteProbabilityMass Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hTwo :
      ∀ {ρ : ℝ} (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        P.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ ρ (P.avg f) (P.avg g) + ε) :
    ∀ (ρs : List ℝ) (F : List (Ω → ℝ)),
      ρs.length + 1 = F.length →
      (∀ ρ ∈ ρs, StabThrMax₂UpperLipschitz ρ) →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      listFunctionsMemIcc F →
      P.avg (listPointwiseProduct F)
        ≤ stabThrMaxList ρs (listMeans P F) + (ρs.length : ℝ) * ε
  | [], F, hlen, _hLip, _hρ, hF => by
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
  | ρ :: ρs, F, hlen, hLipList, hρList, hF => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          rcases hF with ⟨hf, hFs⟩
          have htail_len : ρs.length + 1 = Fs.length := by
            simp at hlen
            exact hlen
          have htail :=
            avg_listPointwiseProduct_le_stabThrMaxList_add
              P hε hTwo ρs Fs htail_len
              (fun ρ' hρ' => hLipList ρ' (by simp [hρ']))
              (fun ρ' hρ' => hρList ρ' (by simp [hρ']))
              hFs
          have htail_range :
              0 ≤ stabThrMaxList ρs (listMeans P Fs) ∧
                stabThrMaxList ρs (listMeans P Fs) ≤ 1 := by
            refine stabThrMaxList_mem_Icc ρs (listMeans P Fs) ?_
              (fun ρ' hρ' => hρList ρ' (by simp [hρ']))
              ?_
            · simp [listMeans, htail_len]
            · intro μ hμ
              rw [listMeans, List.mem_map] at hμ
              rcases hμ with ⟨g, hg_mem, rfl⟩
              exact avg_mem_Icc P g
                (by
                  exact listFunctionsMemIcc_of_mem hFs hg_mem)
          have htail_product_range :
              0 ≤ P.avg (listPointwiseProduct Fs) ∧
                P.avg (listPointwiseProduct Fs) ≤ 1 :=
            avg_mem_Icc P (listPointwiseProduct Fs)
              (listPointwiseProduct_mem_Icc hFs)
          have hf_mean_range : 0 ≤ P.avg f ∧ P.avg f ≤ 1 :=
            avg_mem_Icc P f hf
          let δ : ℝ := (ρs.length : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ := by
            exact mul_nonneg (Nat.cast_nonneg _) hε
          have htail_le_delta :
              P.avg (listPointwiseProduct Fs)
                ≤ stabThrMaxList ρs (listMeans P Fs) + δ := by
            simpa [δ] using htail
          have htwo :
              P.avg (listPointwiseProduct (f :: Fs))
                ≤
              stabThrMax₂ ρ (P.avg f) (P.avg (listPointwiseProduct Fs)) + ε := by
            have hbase :=
              hTwo (ρ := ρ) f (listPointwiseProduct Fs) hf
                (listPointwiseProduct_mem_Icc hFs)
            change P.avg (fun ω : Ω => f ω * (List.map (fun f => f ω) Fs).prod)
              ≤ stabThrMax₂ ρ (P.avg f) (P.avg (listPointwiseProduct Fs)) + ε
            exact hbase
          have hlip :
              stabThrMax₂ ρ (P.avg f) (P.avg (listPointwiseProduct Fs))
                ≤
              stabThrMax₂ ρ (P.avg f) (stabThrMaxList ρs (listMeans P Fs)) +
                δ :=
            hLipList ρ (by simp) hδ_nonneg hf_mean_range htail_product_range
              htail_range htail_le_delta
          calc
            P.avg (listPointwiseProduct (f :: Fs))
                ≤ stabThrMax₂ ρ (P.avg f) (P.avg (listPointwiseProduct Fs)) + ε :=
                  htwo
            _ ≤
              (stabThrMax₂ ρ (P.avg f) (stabThrMaxList ρs (listMeans P Fs)) +
                δ) + ε := by
                linarith
            _ =
              stabThrMaxList (ρ :: ρs) (listMeans P (f :: Fs)) +
                ((ρ :: ρs).length : ℝ) * ε := by
                simp [listMeans, δ]
                ring

end FiniteProbabilityMass

end

end Invariance.Mossel
