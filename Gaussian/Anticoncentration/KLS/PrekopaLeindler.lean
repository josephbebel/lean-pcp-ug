import Mathlib
import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.PrekopaLeindler1D

/-!
# Prékopa–Leindler and log-concave densities

The Prékopa–Leindler inequality on `ℝⁿ` (`prekopa_leindler`): if `f x ^ s * g y ^ t ≤
h (s • x + t • y)` for all `x, y`, then `(∫ f)^s (∫ g)^t ≤ ∫ h`. It is proved by induction on `n`
via Fubini from the one-dimensional case (`Gaussian.Anticoncentration.KLS.PrekopaLeindler1D`). As a
corollary, a log-concave density defines a log-concave measure (`isLogConcaveMeasure_withDensity`).
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Pointwise

noncomputable section

namespace PL

theorem symm_piFinSuccAbove_eq_cons {n : ℕ} (a : ℝ) (b : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (a, b) =
      (Fin.cons a b : Fin (n + 1) → ℝ) := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem lintegral_fin_succ {n : ℕ} (F : (Fin (n + 1) → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ a : ℝ, ∫⁻ b : Fin n → ℝ, F (Fin.cons a b) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h1 : ∫⁻ x, F x = ∫⁻ p : ℝ × (Fin n → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) :=
    (hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      ).symm.measurableEmbedding F).symm
  have hm : Measurable fun p : ℝ × (Fin n → ℝ) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) :=
    hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  simp only [symm_piFinSuccAbove_eq_cons]

theorem cons_combo {n : ℕ} (s t a a' : ℝ) (b b' : Fin n → ℝ) :
    s • (Fin.cons a b : Fin (n + 1) → ℝ) + t • (Fin.cons a' b' : Fin (n + 1) → ℝ) =
      Fin.cons (s * a + t * a') (s • b + t • b') := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem measurable_cons_fiber {n : ℕ} {f : (Fin (n + 1) → ℝ) → ENNReal} (hf : Measurable f)
    (a : ℝ) : Measurable fun b : Fin n → ℝ => f (Fin.cons a b) := by
  have : Measurable fun b : Fin n → ℝ => (Fin.cons a b : Fin (n + 1) → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using measurable_pi_apply j
  exact hf.comp this

theorem measurable_marginal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ENNReal} (hf : Measurable f) :
    Measurable fun a : ℝ => ∫⁻ b : Fin n → ℝ, f (Fin.cons a b) := by
  have : Measurable fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2) := by
    have e : (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) =
        fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) := by
      ext p; rw [← symm_piFinSuccAbove_eq_cons p.1 p.2]
    rw [e]
    exact hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
  exact this.lintegral_prod_right'

/-- Prékopa–Leindler for `ℝ≥0∞`-valued functions on `ℝⁿ`: for `s, t > 0` with `s + t = 1` and
measurable `f, g, h` with `f x ^ s * g y ^ t ≤ h (s • x + t • y)`,
`(∫⁻ f)^s (∫⁻ g)^t ≤ ∫⁻ h`. -/
theorem pl_ennreal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    ∀ (n : ℕ) {f g h : (Fin n → ℝ) → ENNReal}, Measurable f → Measurable g → Measurable h →
      (∀ x y, f x ^ s * g y ^ t ≤ h (s • x + t • y)) →
      (∫⁻ x, f x) ^ s * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h hf hg hh hineq
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
      rw [volume_pi]
      exact Measure.pi_of_empty _ _
    rw [hvol, lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    have := hineq (fun i => i.elim0) (fun i => i.elim0)
    have hz : s • (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ) + t • (fun i : Fin 0 => i.elim0) =
        (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    rwa [hz] at this
  | succ n ih =>
    intro f g h hf hg hh hineq
    rw [lintegral_fin_succ f hf, lintegral_fin_succ g hg, lintegral_fin_succ h hh]
    refine pl1_ennreal hs ht hst (measurable_marginal hf) (measurable_marginal hg)
      (measurable_marginal hh) fun a a' => ?_
    refine ih (measurable_cons_fiber hf a) (measurable_cons_fiber hg a')
      (measurable_cons_fiber hh _) fun b b' => ?_
    have := hineq (Fin.cons a b) (Fin.cons a' b')
    rwa [cons_combo] at this

end PL

/-- Prékopa–Leindler on `ℝⁿ` for nonnegative measurable real functions: if
`f x ^ s * g y ^ t ≤ h (s • x + t • y)` for all `x, y`, with `s, t > 0` and `s + t = 1`, then
`(∫ f)^s (∫ g)^t ≤ ∫ h` (as lower Lebesgue integrals). -/
theorem prekopa_leindler {n : ℕ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (f g h : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x)
    (hineq : ∀ x y, f x ^ s * g y ^ t ≤ h (s • x + t • y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ s * (∫⁻ x, ENNReal.ofReal (g x)) ^ t ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  refine PL.pl_ennreal hs ht hst n (f := fun x => ENNReal.ofReal (f x))
    (g := fun x => ENNReal.ofReal (g x)) (h := fun x => ENNReal.ofReal (h x))
    hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal fun x y => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (f0 x) hs.le, ENNReal.ofReal_rpow_of_nonneg (g0 y) ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (f0 x) _)]
  exact ENNReal.ofReal_le_ofReal (hineq x y)

/-- A log-concave density defines a log-concave measure. -/
theorem isLogConcaveMeasure_withDensity {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F)
    (hFm : Measurable F) :
    IsLogConcaveMeasure ((volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (F x))) := by
  intro A B hA hB s t hs ht hst
  set S : Set (Fin n → ℝ) := s • A + t • B with hS
  have hSc : IsCompact S := (hA.smul s).add (hB.smul t)
  set φ : (Fin n → ℝ) → ENNReal := fun x => ENNReal.ofReal (F x) with hφ
  have hφm : Measurable φ := hFm.ennreal_ofReal
  have hν : ∀ C : Set (Fin n → ℝ), MeasurableSet C →
      ((volume : Measure (Fin n → ℝ)).withDensity φ) C = ∫⁻ x, C.indicator φ x := by
    intro C hC
    rw [withDensity_apply _ hC, lintegral_indicator hC]
  rw [hν A hA.measurableSet, hν B hB.measurableSet, hν S hSc.measurableSet]
  refine PL.pl_ennreal hs ht hst n (f := A.indicator φ) (g := B.indicator φ) (h := S.indicator φ)
    (hφm.indicator hA.measurableSet) (hφm.indicator hB.measurableSet)
    (hφm.indicator hSc.measurableSet) fun x y => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hmem : s • x + t • y ∈ S := Set.add_mem_add (Set.smul_mem_smul_set hx)
        (Set.smul_mem_smul_set hy)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
      simp only [hφ]
      rw [ENNReal.ofReal_rpow_of_nonneg (hF.1 x) hs.le, ENNReal.ofReal_rpow_of_nonneg (hF.1 y) ht.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF.1 x) _)]
      exact ENNReal.ofReal_le_ofReal (hF.2 x y s t hs ht hst)
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht]; simp
  · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hs]; simp

/-- One-dimensional version for `IsLogConcaveFunR`. -/
theorem isLogConcaveMeasure_withDensity_real (f : ℝ → ℝ) (hf : IsLogConcaveFunR f)
    (hfm : Measurable f) :
    IsLogConcaveMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))) := by
  intro A B hA hB s t hs ht hst
  set S : Set ℝ := s • A + t • B with hS
  have hSc : IsCompact S := (hA.smul s).add (hB.smul t)
  set φ : ℝ → ENNReal := fun x => ENNReal.ofReal (f x) with hφ
  have hφm : Measurable φ := hfm.ennreal_ofReal
  have hν : ∀ C : Set ℝ, MeasurableSet C →
      ((volume : Measure ℝ).withDensity φ) C = ∫⁻ x, C.indicator φ x := by
    intro C hC
    rw [withDensity_apply _ hC, lintegral_indicator hC]
  rw [hν A hA.measurableSet, hν B hB.measurableSet, hν S hSc.measurableSet]
  refine PL.pl1_ennreal hs ht hst (f := A.indicator φ) (g := B.indicator φ) (h := S.indicator φ)
    (hφm.indicator hA.measurableSet) (hφm.indicator hB.measurableSet)
    (hφm.indicator hSc.measurableSet) fun x y => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hmem : s * x + t * y ∈ S := Set.add_mem_add (Set.smul_mem_smul_set hx)
        (Set.smul_mem_smul_set hy)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
      simp only [hφ]
      rw [ENNReal.ofReal_rpow_of_nonneg (hf.1 x) hs.le, ENNReal.ofReal_rpow_of_nonneg (hf.1 y) ht.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.1 x) _)]
      exact ENNReal.ofReal_le_ofReal (hf.2 x y s t hs ht hst)
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht]; simp
  · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hs]; simp

end

end CarberyWright
end
end Gaussian
