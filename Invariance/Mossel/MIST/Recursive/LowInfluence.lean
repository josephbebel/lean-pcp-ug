import Invariance.Mossel.MIST.Recursive.Bound
import Invariance.Mossel.MIST.Recursive.ProductInfluenceList

/-!
# Low-influence recursive MIST bound

This file connects the product-influence lemma (Lemma 6.5) to the recursive proof of
Proposition 6.4 of Mossel, *Gaussian bounds for noise correlation of functions* (the `k`-function
form of Majority is Stablest, MIST): a two-function theorem that only applies to low-influence
pairs can still be iterated, because products of bounded low-influence factors remain
low-influence with a `k^2` loss.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/--
Two-function MIST bounds for the low-influence iteration in the proof of Proposition 6.4: for
every correlation `ρ ∈ ρs` and all `[0,1]`-valued `f`, `g` on `Base × Fiber` whose coordinate
influence is at most `κ`, the product average `E[f g]` under the product mass lies between
`stabThrMin₂ ρ` of the means minus `ε` and `stabThrMax₂ ρ` of the means plus `ε`.

This is the two-function theorem, taken as a hypothesis by the theorems below. It is a strong
universal claim: `f` and `g` are evaluated at the same point, so taking `f = g` the indicator of
a base event of probability `1/2` (fiber influence `0`) gives `E[f g] = 1/2`, which exceeds
`stabThrMax₂ ρ (1/2) (1/2) + ε` for `ρ < 1` and small `ε`.
-/
structure LowInfluenceTwoFunctionMISTBounds
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (ρs : List ℝ) (ε κ : ℝ) : Prop where
  upper :
    ∀ {ρ : ℝ}, ρ ∈ ρs →
      ∀ (f g : Base × Fiber → ℝ),
        (∀ z : Base × Fiber, 0 ≤ f z ∧ f z ≤ 1) →
        (∀ z : Base × Fiber, 0 ≤ g z ∧ g z ≤ 1) →
        coordinateInfluence Pbase Pfiber f ≤ κ →
        coordinateInfluence Pbase Pfiber g ≤ κ →
        (productMass Pbase Pfiber).avg (fun z => f z * g z)
          ≤
        stabThrMax₂ ρ
            ((productMass Pbase Pfiber).avg f)
            ((productMass Pbase Pfiber).avg g) + ε
  lower :
    ∀ {ρ : ℝ}, ρ ∈ ρs →
      ∀ (f g : Base × Fiber → ℝ),
        (∀ z : Base × Fiber, 0 ≤ f z ∧ f z ≤ 1) →
        (∀ z : Base × Fiber, 0 ≤ g z ∧ g z ≤ 1) →
        coordinateInfluence Pbase Pfiber f ≤ κ →
        coordinateInfluence Pbase Pfiber g ≤ κ →
        stabThrMin₂ ρ
            ((productMass Pbase Pfiber).avg f)
            ((productMass Pbase Pfiber).avg g) - ε
          ≤
        (productMass Pbase Pfiber).avg (fun z => f z * g z)

/--
Upper recursive MIST bound from a low-influence two-function theorem.  The
budget hypothesis says that every tail product created by the recursion has
coordinate influence at most `κ`.
-/
theorem mistUpperBound_of_lowInfluenceTwoFunctionBound
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) :
    ∀ (ρs : List ℝ) (F : List (Base × Fiber → ℝ)),
      ρs.length + 1 = F.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      listFunctionsMemIcc F →
      (∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ) →
      (∀ m : ℕ, m ≤ F.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ) →
      LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ →
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) +
        (ρs.length : ℝ) * ε
  | [], F, hlen, _hρ, _hF, _hτ, _hκ, _H => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          cases Fs with
          | nil =>
              have hprod : listPointwiseProduct [f] = f := by
                funext z
                simp [listPointwiseProduct]
              simp [hprod, listMeans]
          | cons g Fs =>
              simp at hlen
  | ρ :: ρs, F, hlen, hρList, hF, hτ, hκ, H => by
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
          have hτtail :
              ∀ g ∈ Fs, coordinateInfluence Pbase Pfiber g ≤ τ := by
            intro g hg
            exact hτ g (by simp [hg])
          have hκtail :
              ∀ m : ℕ, m ≤ Fs.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ := by
            intro m hm
            exact hκ m (hm.trans (Nat.le_succ Fs.length))
          have Htail :
              LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ := by
            refine ⟨?_, ?_⟩
            ·
              intro ρ' hρ' u v hu hv huκ hvκ
              exact H.upper (ρ := ρ') (by simp [hρ']) u v hu hv huκ hvκ
            ·
              intro ρ' hρ' u v hu hv huκ hvκ
              exact H.lower (ρ := ρ') (by simp [hρ']) u v hu hv huκ hvκ
          have htail :=
            mistUpperBound_of_lowInfluenceTwoFunctionBound
              Pbase Pfiber hε ρs Fs htail_len hρtail hFs
              hτtail hκtail Htail
          have htail_range :
              0 ≤ stabThrMaxList ρs
                    (listMeans (productMass Pbase Pfiber) Fs) ∧
                stabThrMaxList ρs
                    (listMeans (productMass Pbase Pfiber) Fs) ≤ 1 := by
            refine stabThrMaxList_mem_Icc ρs
              (listMeans (productMass Pbase Pfiber) Fs) ?_
              hρtail ?_
            · simp [listMeans, htail_len]
            · intro μ hμ
              rw [listMeans, List.mem_map] at hμ
              rcases hμ with ⟨g, hg_mem, rfl⟩
              exact avg_mem_Icc (productMass Pbase Pfiber) g
                (listFunctionsMemIcc_of_mem hFs hg_mem)
          have htail_product_range :
              0 ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct Fs) ∧
                (productMass Pbase Pfiber).avg (listPointwiseProduct Fs) ≤ 1 :=
            avg_mem_Icc (productMass Pbase Pfiber) (listPointwiseProduct Fs)
              (listPointwiseProduct_mem_Icc hFs)
          have hf_mean_range :
              0 ≤ (productMass Pbase Pfiber).avg f ∧
                (productMass Pbase Pfiber).avg f ≤ 1 :=
            avg_mem_Icc (productMass Pbase Pfiber) f hf
          have hτ_leκ : τ ≤ κ := by
            have h := hκ 1 (by simp)
            simpa using h
          have hf_infl :
              coordinateInfluence Pbase Pfiber f ≤ κ :=
            (hτ f (by simp)).trans hτ_leκ
          have htail_infl :
              coordinateInfluence Pbase Pfiber (listPointwiseProduct Fs) ≤ κ := by
            have hprod :=
              coordinateInfluence_listPointwiseProduct_le_length_sq_mul_of_uniform_coordinateInfluence
                Pbase Pfiber Fs hFs hτtail
            exact hprod.trans (hκ Fs.length (by simp))
          let δ : ℝ := (ρs.length : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_le_delta :
              (productMass Pbase Pfiber).avg (listPointwiseProduct Fs)
                ≤
              stabThrMaxList ρs
                  (listMeans (productMass Pbase Pfiber) Fs) + δ := by
            simpa [δ] using htail
          have htwo :
              (productMass Pbase Pfiber).avg (listPointwiseProduct (f :: Fs))
                ≤
              stabThrMax₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs)) +
                ε := by
            have hbase :=
              H.upper (ρ := ρ) (by simp) f (listPointwiseProduct Fs)
                hf (listPointwiseProduct_mem_Icc hFs) hf_infl htail_infl
            simpa [listPointwiseProduct] using hbase
          have hlip :
              stabThrMax₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs))
                ≤
              stabThrMax₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  (stabThrMaxList ρs
                    (listMeans (productMass Pbase Pfiber) Fs)) +
                δ :=
            stabThrMax₂UpperLipschitz_of_mem_Icc (hρList ρ (by simp))
              hδ_nonneg hf_mean_range htail_product_range htail_range
              htail_le_delta
          calc
            (productMass Pbase Pfiber).avg (listPointwiseProduct (f :: Fs))
                ≤
              stabThrMax₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs)) +
                ε := htwo
            _ ≤
              (stabThrMax₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  (stabThrMaxList ρs
                    (listMeans (productMass Pbase Pfiber) Fs)) +
                δ) + ε := by
                linarith
            _ =
              stabThrMaxList (ρ :: ρs)
                  (listMeans (productMass Pbase Pfiber) (f :: Fs)) +
                ((ρ :: ρs).length : ℝ) * ε := by
                simp [listMeans, δ]
                ring

/--
Lower recursive MIST bound from a low-influence two-function theorem.
-/
theorem mistLowerBound_of_lowInfluenceTwoFunctionBound
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) :
    ∀ (ρs : List ℝ) (F : List (Base × Fiber → ℝ)),
      ρs.length + 1 = F.length →
      (∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1) →
      listFunctionsMemIcc F →
      (∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ) →
      (∀ m : ℕ, m ≤ F.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ) →
      LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ →
      stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) -
          (ρs.length : ℝ) * ε
        ≤
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
  | [], F, hlen, _hρ, _hF, _hτ, _hκ, _H => by
      cases F with
      | nil =>
          simp at hlen
      | cons f Fs =>
          cases Fs with
          | nil =>
              have hprod : listPointwiseProduct [f] = f := by
                funext z
                simp [listPointwiseProduct]
              simp [hprod, listMeans]
          | cons g Fs =>
              simp at hlen
  | ρ :: ρs, F, hlen, hρList, hF, hτ, hκ, H => by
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
          have hτtail :
              ∀ g ∈ Fs, coordinateInfluence Pbase Pfiber g ≤ τ := by
            intro g hg
            exact hτ g (by simp [hg])
          have hκtail :
              ∀ m : ℕ, m ≤ Fs.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ := by
            intro m hm
            exact hκ m (hm.trans (Nat.le_succ Fs.length))
          have Htail :
              LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ := by
            refine ⟨?_, ?_⟩
            ·
              intro ρ' hρ' u v hu hv huκ hvκ
              exact H.upper (ρ := ρ') (by simp [hρ']) u v hu hv huκ hvκ
            ·
              intro ρ' hρ' u v hu hv huκ hvκ
              exact H.lower (ρ := ρ') (by simp [hρ']) u v hu hv huκ hvκ
          have htail :=
            mistLowerBound_of_lowInfluenceTwoFunctionBound
              Pbase Pfiber hε ρs Fs htail_len hρtail hFs
              hτtail hκtail Htail
          have htail_product_range :
              0 ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct Fs) ∧
                (productMass Pbase Pfiber).avg (listPointwiseProduct Fs) ≤ 1 :=
            avg_mem_Icc (productMass Pbase Pfiber) (listPointwiseProduct Fs)
              (listPointwiseProduct_mem_Icc hFs)
          have htail_min_range :
              0 ≤ stabThrMinList ρs
                    (listMeans (productMass Pbase Pfiber) Fs) ∧
                stabThrMinList ρs
                    (listMeans (productMass Pbase Pfiber) Fs) ≤ 1 := by
            refine stabThrMinList_mem_Icc ρs
              (listMeans (productMass Pbase Pfiber) Fs) ?_
              hρtail ?_
            · simp [listMeans, htail_len]
            · intro μ hμ
              rw [listMeans, List.mem_map] at hμ
              rcases hμ with ⟨g, hg_mem, rfl⟩
              exact avg_mem_Icc (productMass Pbase Pfiber) g
                (listFunctionsMemIcc_of_mem hFs hg_mem)
          have hf_mean_range :
              0 ≤ (productMass Pbase Pfiber).avg f ∧
                (productMass Pbase Pfiber).avg f ≤ 1 :=
            avg_mem_Icc (productMass Pbase Pfiber) f hf
          have hτ_leκ : τ ≤ κ := by
            have h := hκ 1 (by simp)
            simpa using h
          have hf_infl :
              coordinateInfluence Pbase Pfiber f ≤ κ :=
            (hτ f (by simp)).trans hτ_leκ
          have htail_infl :
              coordinateInfluence Pbase Pfiber (listPointwiseProduct Fs) ≤ κ := by
            have hprod :=
              coordinateInfluence_listPointwiseProduct_le_length_sq_mul_of_uniform_coordinateInfluence
                Pbase Pfiber Fs hFs hτtail
            exact hprod.trans (hκ Fs.length (by simp))
          let δ : ℝ := (ρs.length : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_to_lip :
              stabThrMinList ρs
                  (listMeans (productMass Pbase Pfiber) Fs)
                ≤
              (productMass Pbase Pfiber).avg (listPointwiseProduct Fs) + δ := by
            linarith
          have hlip :
              stabThrMin₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  (stabThrMinList ρs
                    (listMeans (productMass Pbase Pfiber) Fs))
                ≤
              stabThrMin₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs)) +
                δ :=
            stabThrMin₂LowerLipschitz_of_mem_Icc (hρList ρ (by simp))
              hδ_nonneg hf_mean_range htail_product_range htail_min_range
              htail_to_lip
          have htwo :
              stabThrMin₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs)) -
                ε
                ≤
              (productMass Pbase Pfiber).avg (listPointwiseProduct (f :: Fs)) := by
            have hbase :=
              H.lower (ρ := ρ) (by simp) f (listPointwiseProduct Fs)
                hf (listPointwiseProduct_mem_Icc hFs) hf_infl htail_infl
            simpa [listPointwiseProduct] using hbase
          calc
            stabThrMinList (ρ :: ρs)
                (listMeans (productMass Pbase Pfiber) (f :: Fs)) -
                ((ρ :: ρs).length : ℝ) * ε
                =
              stabThrMin₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  (stabThrMinList ρs
                    (listMeans (productMass Pbase Pfiber) Fs)) -
                (δ + ε) := by
                simp [listMeans, δ]
                ring
            _ ≤
              stabThrMin₂ ρ
                  ((productMass Pbase Pfiber).avg f)
                  ((productMass Pbase Pfiber).avg (listPointwiseProduct Fs)) -
                ε := by
                linarith
            _ ≤
              (productMass Pbase Pfiber).avg
                (listPointwiseProduct (f :: Fs)) := htwo

/--
Two-sided low-influence recursive MIST bound: if every factor has coordinate influence at most
`τ` and `m^2 τ ≤ κ` for all `m ≤ k`, then the product average lies within `(k-1) ε` of the
recursive `StabThrmin`/`StabThrmax` values of the means.
-/
theorem mistTwoSided_of_lowInfluenceTwoFunctionBounds
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε)
    (ρs : List ℝ) (F : List (Base × Fiber → ℝ))
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hκ : ∀ m : ℕ, m ≤ F.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H : LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ) :
    stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) -
        (ρs.length : ℝ) * ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) +
        (ρs.length : ℝ) * ε := by
  constructor
  · exact mistLowerBound_of_lowInfluenceTwoFunctionBound
      Pbase Pfiber hε ρs F hlen hρ hF hτ hκ H
  · exact mistUpperBound_of_lowInfluenceTwoFunctionBound
      Pbase Pfiber hε ρs F hlen hρ hF hτ hκ H

/--
Budget form of the low-influence recursive MIST bound of Proposition 6.4. It is
enough to choose the original influence threshold so that
`F.length^2 * τ ≤ κ`; every recursive tail is then covered automatically.
-/
theorem mistTwoSided_of_lowInfluenceTwoFunctionBounds_lengthSqBudget
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (ρs : List ℝ) (F : List (Base × Fiber → ℝ))
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hκ : (F.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H : LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs ε κ) :
    stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) -
        (ρs.length : ℝ) * ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) +
        (ρs.length : ℝ) * ε := by
  refine mistTwoSided_of_lowInfluenceTwoFunctionBounds
    Pbase Pfiber hε ρs F hlen hρ hF hτ ?_ H
  intro m hm
  have hm_cast : (m : ℝ) ≤ (F.length : ℝ) := by
    exact_mod_cast hm
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlen_nonneg : 0 ≤ (F.length : ℝ) := Nat.cast_nonneg F.length
  have hm_sq :
      (m : ℝ) ^ (2 : ℕ) ≤ (F.length : ℝ) ^ (2 : ℕ) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hm_sq hτ_nonneg).trans hκ

/--
Error-budget form of the low-influence recursive MIST bound.  If the
two-function low-influence theorem is available with error `ε / (k - 1)` at
each split, then the whole product has recursive-threshold error at most `ε`.
-/
theorem mistTwoSided_of_lowInfluenceTwoFunctionBounds_budget
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (ρs : List ℝ) (F : List (Base × Fiber → ℝ))
    (hρs_pos : 0 < ρs.length)
    (hlen : ρs.length + 1 = F.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hκ : (F.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H :
      LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs
        (ε / (ρs.length : ℝ)) κ) :
    stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) - ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) + ε := by
  have hρs_pos_real : 0 < (ρs.length : ℝ) := by
    exact_mod_cast hρs_pos
  have hsplit_nonneg : 0 ≤ ε / (ρs.length : ℝ) :=
    div_nonneg hε (le_of_lt hρs_pos_real)
  have htwo :=
    mistTwoSided_of_lowInfluenceTwoFunctionBounds_lengthSqBudget
      Pbase Pfiber hsplit_nonneg hτ_nonneg ρs F hlen hρ hF hτ hκ H
  have hbudget :
      (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) = ε := by
    field_simp [ne_of_gt hρs_pos_real]
  constructor
  · calc
      stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) - ε
          =
        stabThrMinList ρs (listMeans (productMass Pbase Pfiber) F) -
          (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) := by
          rw [hbudget]
      _ ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) := htwo.1
  · calc
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
          ≤
        stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) +
          (ρs.length : ℝ) * (ε / (ρs.length : ℝ)) := htwo.2
      _ =
        stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) F) + ε := by
          rw [hbudget]

end FiniteProbabilityMass

end

end Invariance.Mossel
