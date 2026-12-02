import Invariance.Mossel.GaussianThreshold.Independent
import Invariance.Mossel.MIST.Recursive.ProductInfluenceList

/-!
# Products of low-influence functions under an independent law

This file formalizes the case of independent factors in the proof of Theorem 6.6 of Mossel,
"Gaussian bounds for noise correlation of functions", by the same finite recursion as
`Invariance.Mossel.MIST.Recursive.LowInfluence`. If the two-function product-of-means bound holds
for pairs of `[0,1]`-valued functions with influence below a threshold `κ`, then the mean of the
product of a list of `[0,1]`-valued low-influence functions is close to the product of their means.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/--
The two-function approximate independence bound below an influence threshold: for all
`[0,1]`-valued `f, g` on `Base × Fiber` whose `coordinateInfluence` (expected fiber variance) is
at most `κ`, `|E[f g] - E[f] E[g]| ≤ ε` under the product law.

This is a strong hypothesis. Taking `f = g` a function of the base coordinate alone (fiber
influence `0`) shows that it forces `ε ≥ Var f`; for small `ε` it can hold only when `Pbase` is
close to a point mass.
-/
structure LowInfluenceTwoFunctionIndependentProductBounds
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (ε κ : ℝ) : Prop where
  upper :
    ∀ (f g : Base × Fiber → ℝ),
      (∀ z : Base × Fiber, 0 ≤ f z ∧ f z ≤ 1) →
      (∀ z : Base × Fiber, 0 ≤ g z ∧ g z ≤ 1) →
      coordinateInfluence Pbase Pfiber f ≤ κ →
      coordinateInfluence Pbase Pfiber g ≤ κ →
      (productMass Pbase Pfiber).avg (fun z => f z * g z)
        ≤
      (productMass Pbase Pfiber).avg f *
        (productMass Pbase Pfiber).avg g + ε
  lower :
    ∀ (f g : Base × Fiber → ℝ),
      (∀ z : Base × Fiber, 0 ≤ f z ∧ f z ≤ 1) →
      (∀ z : Base × Fiber, 0 ≤ g z ∧ g z ≤ 1) →
      coordinateInfluence Pbase Pfiber f ≤ κ →
      coordinateInfluence Pbase Pfiber g ≤ κ →
      (productMass Pbase Pfiber).avg f *
          (productMass Pbase Pfiber).avg g - ε
        ≤
      (productMass Pbase Pfiber).avg (fun z => f z * g z)

/--
Recursive product bound: if every function of a `[0,1]`-valued list `F` has `coordinateInfluence`
at most `τ`, `m^2 τ ≤ κ` for every `m ≤ F.length`, and the two-function bound holds with error
`ε` below `κ`, then the mean of the pointwise product of `F` is within `(F.length - 1) ε` of the
product of the means. Each recursive split costs one copy of `ε`.
-/
theorem listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) :
    ∀ (F : List (Base × Fiber → ℝ)),
      listFunctionsMemIcc F →
      (∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ) →
      (∀ m : ℕ, m ≤ F.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ) →
      LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber ε κ →
      (listMeans (productMass Pbase Pfiber) F).prod -
          ((F.length - 1 : ℕ) : ℝ) * ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      (listMeans (productMass Pbase Pfiber) F).prod +
        ((F.length - 1 : ℕ) : ℝ) * ε
  | [], _hF, _hτ, _hκ, _H => by
      have hprod :
          listPointwiseProduct ([] : List (Base × Fiber → ℝ)) =
            fun _ : Base × Fiber => 1 := by
        funext z
        simp [listPointwiseProduct]
      rw [hprod, Probability.FiniteProbabilityMass.avg_const]
      simp [listMeans]
  | f :: Fs, hF, hτ, hκ, H => by
      rcases hF with ⟨hf, hFs⟩
      cases Fs with
      | nil =>
          have hprod : listPointwiseProduct [f] = f := by
            funext z
            simp [listPointwiseProduct]
          rw [hprod]
          simp [listMeans]
      | cons g Gs =>
          let Fs' : List (Base × Fiber → ℝ) := g :: Gs
          have hFs' : listFunctionsMemIcc Fs' := hFs
          have hτtail :
              ∀ u ∈ Fs', coordinateInfluence Pbase Pfiber u ≤ τ := by
            intro u hu
            exact hτ u (by simp [Fs', hu])
          have hκtail :
              ∀ m : ℕ, m ≤ Fs'.length → (m : ℝ) ^ (2 : ℕ) * τ ≤ κ := by
            intro m hm
            exact hκ m (hm.trans (Nat.le_succ Fs'.length))
          have htail :=
            listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds
              Pbase Pfiber hε Fs' hFs' hτtail hκtail H
          have hf_mean : 0 ≤ (productMass Pbase Pfiber).avg f ∧
              (productMass Pbase Pfiber).avg f ≤ 1 :=
            avg_mem_Icc (productMass Pbase Pfiber) f hf
          have htail_fun : ∀ z : Base × Fiber,
              0 ≤ listPointwiseProduct Fs' z ∧
                listPointwiseProduct Fs' z ≤ 1 :=
            listPointwiseProduct_mem_Icc hFs'
          have hτ_leκ : τ ≤ κ := by
            have h := hκ 1 (by simp)
            simpa using h
          have hf_infl :
              coordinateInfluence Pbase Pfiber f ≤ κ :=
            (hτ f (by simp)).trans hτ_leκ
          have htail_infl :
              coordinateInfluence Pbase Pfiber (listPointwiseProduct Fs') ≤ κ := by
            have hprod :=
              coordinateInfluence_listPointwiseProduct_le_length_sq_mul_of_uniform_coordinateInfluence
                Pbase Pfiber Fs' hFs' hτtail
            exact hprod.trans (hκ Fs'.length (by simp [Fs']))
          let δ : ℝ := ((Fs'.length - 1 : ℕ) : ℝ) * ε
          have hδ_nonneg : 0 ≤ δ :=
            mul_nonneg (Nat.cast_nonneg _) hε
          have htail_lower :
              (listMeans (productMass Pbase Pfiber) Fs').prod - δ
                ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') := by
            simpa [δ, Fs'] using htail.1
          have htail_upper :
              (productMass Pbase Pfiber).avg (listPointwiseProduct Fs')
                ≤ (listMeans (productMass Pbase Pfiber) Fs').prod + δ := by
            simpa [δ, Fs'] using htail.2
          have htwo_lower :
              (productMass Pbase Pfiber).avg f *
                  (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') - ε
                ≤
              (productMass Pbase Pfiber).avg
                (listPointwiseProduct (f :: Fs')) := by
            have hbase :=
              H.lower f (listPointwiseProduct Fs')
                hf htail_fun hf_infl htail_infl
            have hprod :
                listPointwiseProduct (f :: Fs') =
                  fun z : Base × Fiber => f z * listPointwiseProduct Fs' z :=
              listPointwiseProduct_cons f Fs'
            rw [hprod]
            change
              (productMass Pbase Pfiber).avg f *
                    (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') -
                  ε
                ≤
              (productMass Pbase Pfiber).avg
                (fun z : Base × Fiber => f z * (List.map (fun f => f z) Fs').prod)
            exact hbase
          have htwo_upper :
              (productMass Pbase Pfiber).avg
                  (listPointwiseProduct (f :: Fs'))
                ≤
              (productMass Pbase Pfiber).avg f *
                  (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') +
                ε := by
            have hbase :=
              H.upper f (listPointwiseProduct Fs')
                hf htail_fun hf_infl htail_infl
            have hprod :
                listPointwiseProduct (f :: Fs') =
                  fun z : Base × Fiber => f z * listPointwiseProduct Fs' z :=
              listPointwiseProduct_cons f Fs'
            rw [hprod]
            change
              (productMass Pbase Pfiber).avg
                  (fun z : Base × Fiber => f z * (List.map (fun f => f z) Fs').prod)
                ≤
              (productMass Pbase Pfiber).avg f *
                  (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') +
                ε
            exact hbase
          have hupper_mul :
              (productMass Pbase Pfiber).avg f *
                  (productMass Pbase Pfiber).avg (listPointwiseProduct Fs')
                ≤
              (productMass Pbase Pfiber).avg f *
                  (listMeans (productMass Pbase Pfiber) Fs').prod + δ := by
            calc
              (productMass Pbase Pfiber).avg f *
                  (productMass Pbase Pfiber).avg (listPointwiseProduct Fs')
                  ≤
                (productMass Pbase Pfiber).avg f *
                    ((listMeans (productMass Pbase Pfiber) Fs').prod + δ) :=
                  mul_le_mul_of_nonneg_left htail_upper hf_mean.1
              _ =
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod +
                  (productMass Pbase Pfiber).avg f * δ := by
                  ring
              _ ≤
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod + δ := by
                  nlinarith [hf_mean.1, hf_mean.2, hδ_nonneg]
          have hlower_mul :
              (productMass Pbase Pfiber).avg f *
                  (listMeans (productMass Pbase Pfiber) Fs').prod - δ
                ≤
              (productMass Pbase Pfiber).avg f *
                (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') := by
            have hprod_le :
                (listMeans (productMass Pbase Pfiber) Fs').prod
                  ≤
                (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') + δ := by
              linarith
            have hprod_mul_le :
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod
                  ≤
                (productMass Pbase Pfiber).avg f *
                    (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') + δ := by
              calc
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod
                    ≤
                  (productMass Pbase Pfiber).avg f *
                      ((productMass Pbase Pfiber).avg
                        (listPointwiseProduct Fs') + δ) :=
                    mul_le_mul_of_nonneg_left hprod_le hf_mean.1
                _ =
                  (productMass Pbase Pfiber).avg f *
                      (productMass Pbase Pfiber).avg
                        (listPointwiseProduct Fs') +
                    (productMass Pbase Pfiber).avg f * δ := by
                    ring
                _ ≤
                  (productMass Pbase Pfiber).avg f *
                      (productMass Pbase Pfiber).avg
                        (listPointwiseProduct Fs') + δ := by
                    nlinarith [hf_mean.1, hf_mean.2, hδ_nonneg]
            linarith
          have hbudget :
              (((f :: Fs').length - 1 : ℕ) : ℝ) * ε = δ + ε := by
            simp [Fs', δ]
            ring
          constructor
          · calc
              (listMeans (productMass Pbase Pfiber) (f :: Fs')).prod -
                    (((f :: Fs').length - 1 : ℕ) : ℝ) * ε
                  =
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod -
                  (δ + ε) := by
                  rw [hbudget]
                  simp [listMeans, Fs']
              _ ≤
                (productMass Pbase Pfiber).avg f *
                    (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') -
                  ε := by
                  linarith
              _ ≤
                (productMass Pbase Pfiber).avg
                  (listPointwiseProduct (f :: Fs')) := htwo_lower
          · calc
              (productMass Pbase Pfiber).avg
                  (listPointwiseProduct (f :: Fs'))
                  ≤
                (productMass Pbase Pfiber).avg f *
                    (productMass Pbase Pfiber).avg (listPointwiseProduct Fs') +
                  ε := htwo_upper
              _ ≤
                (productMass Pbase Pfiber).avg f *
                    (listMeans (productMass Pbase Pfiber) Fs').prod + δ + ε := by
                  linarith
              _ =
                (listMeans (productMass Pbase Pfiber) (f :: Fs')).prod +
                  (((f :: Fs').length - 1 : ℕ) : ℝ) * ε := by
                  rw [hbudget]
                  simp [listMeans, Fs']
                  ring_nf

/--
The same bound under the single condition `F.length^2 * τ ≤ κ`, which covers every recursive tail
product.
-/
theorem listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds_lengthSqBudget
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (F : List (Base × Fiber → ℝ))
    (hF : listFunctionsMemIcc F)
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hκ : (F.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H : LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber ε κ) :
    (listMeans (productMass Pbase Pfiber) F).prod -
        ((F.length - 1 : ℕ) : ℝ) * ε
      ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
    (productMass Pbase Pfiber).avg (listPointwiseProduct F)
      ≤
    (listMeans (productMass Pbase Pfiber) F).prod +
      ((F.length - 1 : ℕ) : ℝ) * ε := by
  refine listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds
    Pbase Pfiber hε F hF hτ ?_ H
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
Final error-budget form: if `F` has at least two functions and the two-function bound holds with
error `ε / (F.length - 1)`, then the mean of the product is within `ε` of the product of the
means.
-/
theorem listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds_budget
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (F : List (Base × Fiber → ℝ))
    (hsplits_pos : 0 < F.length - 1)
    (hF : listFunctionsMemIcc F)
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hκ : (F.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H :
      LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber
        (ε / (((F.length - 1 : ℕ) : ℝ))) κ) :
    (listMeans (productMass Pbase Pfiber) F).prod - ε
      ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
    (productMass Pbase Pfiber).avg (listPointwiseProduct F)
      ≤ (listMeans (productMass Pbase Pfiber) F).prod + ε := by
  have hsplits_pos_real : 0 < (((F.length - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hsplits_pos
  have hsplit_nonneg : 0 ≤ ε / (((F.length - 1 : ℕ) : ℝ)) :=
    div_nonneg hε (le_of_lt hsplits_pos_real)
  have htwo :=
    listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds_lengthSqBudget
      Pbase Pfiber hsplit_nonneg hτ_nonneg F hF hτ hκ H
  have hbudget :
      (((F.length - 1 : ℕ) : ℝ)) *
          (ε / (((F.length - 1 : ℕ) : ℝ))) = ε := by
    field_simp [ne_of_gt hsplits_pos_real]
  constructor
  · calc
      (listMeans (productMass Pbase Pfiber) F).prod - ε
          =
        (listMeans (productMass Pbase Pfiber) F).prod -
          (((F.length - 1 : ℕ) : ℝ)) *
            (ε / (((F.length - 1 : ℕ) : ℝ))) := by
          rw [hbudget]
      _ ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) := htwo.1
  · calc
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
          ≤
        (listMeans (productMass Pbase Pfiber) F).prod +
          (((F.length - 1 : ℕ) : ℝ)) *
            (ε / (((F.length - 1 : ℕ) : ℝ))) := htwo.2
      _ = (listMeans (productMass Pbase Pfiber) F).prod + ε := by
          rw [hbudget]

end FiniteProbabilityMass

end

end Invariance.Mossel
