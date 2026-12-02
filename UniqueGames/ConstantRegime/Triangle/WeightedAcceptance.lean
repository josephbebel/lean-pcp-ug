import UniqueGames.ConstantRegime.Triangle.LazySpectrum
import Mathlib.Data.Finset.Card

/-!
# UniqueGames.ConstantRegime.Triangle.WeightedAcceptance

Weighted lazy-acceptance bounds for the concrete triangle codebook.

This formalizes the immediate mass-on-code-lines corollary from the concrete spectral
classification: if a weighted mixture of selected codewords has large lazy eigenvalue on average,
then a positive amount of its mass must lie on singleton supports.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section TriangleLazyMass

variable {n2 n3 n4 : ℕ}

/-- Total weight on singleton supports. -/
def triangleSingletonMass (w : Finset (Fin 3) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S

/-- Total weight on nonempty non-singleton supports. -/
def triangleOtherMass (w : Finset (Fin 3) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)), w S

/-- Weighted lazy acceptance for the triangle selected-codeword family. -/
def triangleLazyWeightedAcceptance
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (γ : ℝ)
    (w : Finset (Fin 3) → ℝ) : ℝ :=
  ∑ S : Finset (Fin 3),
    w S *
      lazyRawPureEigenvalue
        (n2 := n2) (n3 := n3) (n4 := n4)
        γ
        (selectedCodeword (triangleHead a b) u v S)

theorem lazyRawPureEigenvalue_zero_eq_one
    (γ : ℝ) :
    lazyRawPureEigenvalue (n2 := n2) (n3 := n3) (n4 := n4)
      γ (0 : Tensor [n2, n3, n4]) = 1 := by
  rw [lazyRawPureEigenvalue, rawPureEigenvalue]
  have havg : avg (fun _ : Tensor [n2] => (1 : ℝ)) = 1 := by
    unfold avg Probability.avg
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hcard : ((Fintype.card (Tensor [n2]) : ℕ) : ℝ) ≠ 0 := by
      have : Nonempty (Tensor [n2]) := ⟨0⟩
      exact_mod_cast (Fintype.card_ne_zero (α := Tensor [n2]))
    field_simp [hcard]
  simp [pureBias_zero_eq_one]
  change γ + (1 - γ) * avg (fun _ : Tensor [n2] => (1 : ℝ)) = 1
  rw [havg]
  ring_nf

@[simp] theorem selectedCodeword_empty
    (q : Fin 3 → Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4) :
    selectedCodeword q u v (∅ : Finset (Fin 3)) = 0 := by
  simp [selectedCodeword]

lemma triangleEmptySupport_filter_eq :
    (Finset.univ.filter (fun S : Finset (Fin 3) => S = ∅)) = {∅} := by
  ext S
  simp

lemma triangleNonemptySingletonSupport_filter_eq :
    ((Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)).filter
        (fun S : Finset (Fin 3) => S.card = 1))
      = Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro hcard
    exact ⟨by intro hS; simp [hS] at hcard, hcard⟩

lemma triangleNonemptyOtherSupport_filter_eq :
    ((Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)).filter
        (fun S : Finset (Fin 3) => ¬ S.card = 1))
      = Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1) := by
  ext S
  simp

theorem triangleLazyWeightedAcceptance_le_zero_singleton_other
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (γ : ℝ)
    (w : Finset (Fin 3) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hγ : γ ≤ 1) :
    triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
      ≤
    w ∅
      + (1 - (1 - γ) / 4) * triangleSingletonMass w
      + (1 - 7 * (1 - γ) / 16) * triangleOtherMass w := by
  classical
  let good : ℝ := 1 - (1 - γ) / 4
  let bad : ℝ := 1 - 7 * (1 - γ) / 16
  let eig : Finset (Fin 3) → ℝ := fun S =>
    lazyRawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      γ
      (selectedCodeword (triangleHead a b) u v S)
  have hsplit :
      triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
        =
      w ∅ * eig ∅
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
            w S * eig S := by
    unfold triangleLazyWeightedAcceptance
    change
      (∑ S : Finset (Fin 3), w S * eig S)
        =
      w ∅ * eig ∅
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
            w S * eig S
    have hempty :
        ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S = ∅)), w S * eig S
          = w ∅ * eig ∅ := by
      rw [triangleEmptySupport_filter_eq]
      simp
    have hsplitEmpty :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin 3))))
        (p := fun S : Finset (Fin 3) => S = ∅)
        (f := fun S : Finset (Fin 3) => w S * eig S)
    have hsplitCard :=
      Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ.filter fun S : Finset (Fin 3) => S ≠ ∅))
        (p := fun S : Finset (Fin 3) => S.card = 1)
        (f := fun S : Finset (Fin 3) => w S * eig S)
    calc
      (∑ S : Finset (Fin 3), w S * eig S)
        =
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S = ∅)), w S * eig S)
        +
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)), w S * eig S := by
          simpa using hsplitEmpty.symm
      _ =
      w ∅ * eig ∅
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)), w S * eig S := by
          rw [hempty]
      _ =
      w ∅ * eig ∅
        + ((∑ S ∈ ((Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)).filter
              (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S)
          + ∑ S ∈ ((Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)).filter
              (fun S : Finset (Fin 3) => ¬ S.card = 1)), w S * eig S) := by
          rw [hsplitCard.symm]
      _ =
      w ∅ * eig ∅
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S
        + ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
            w S * eig S := by
          rw [triangleNonemptySingletonSupport_filter_eq,
            triangleNonemptyOtherSupport_filter_eq]
          ring
  rw [hsplit]
  have hempty :
      eig ∅ = 1 := by
    simp [eig, lazyRawPureEigenvalue_zero_eq_one]
  rw [hempty]
  have hsingle :
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S)
        ≤ good * triangleSingletonMass w := by
    unfold triangleSingletonMass
    calc
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S)
        =
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * good := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        have hcard : S.card = 1 := (Finset.mem_filter.mp hS).2
        have hEq :
            eig S = good := by
          unfold eig good
          exact lazyRawPureEigenvalue_triangleBasisSelected_eq_good_of_card_eq_one
            (a := a) (b := b) (u := u) (v := v) (S := S) (γ := γ)
            ha hb hab hu hcard
        rw [hEq]
      _ ≤
      good * (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S) := by
        apply le_of_eq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro S hS
        ring
  have hother :
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
          w S * eig S)
        ≤ bad * triangleOtherMass w := by
    unfold triangleOtherMass
    calc
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
          w S * eig S)
        ≤
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
          w S * bad := by
        refine Finset.sum_le_sum ?_
        intro S hS
        have hS' : S ≠ ∅ ∧ S.card ≠ 1 := (Finset.mem_filter.mp hS).2
        have hBound :
            eig S ≤ bad := by
          unfold eig bad
          exact lazyRawPureEigenvalue_triangleBasisSelected_le_bad_of_card_ne_one
            (a := a) (b := b) (u := u) (v := v) (S := S) (γ := γ)
            ha hb hab hu hv (Finset.nonempty_iff_ne_empty.mpr hS'.1) hS'.2 hγ
        exact mul_le_mul_of_nonneg_left hBound (hw_nonneg S)
      _ =
      bad * (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
          w S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro S hS
        ring
  change w ∅ * 1
      + (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S * eig S)
      + (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)),
          w S * eig S)
      ≤ w ∅ + good * triangleSingletonMass w + bad * triangleOtherMass w
  nlinarith [hsingle, hother]

theorem triangleSingletonMass_add_triangleOtherMass_eq_nonzeroMass
    (w : Finset (Fin 3) → ℝ) :
    triangleSingletonMass w + triangleOtherMass w
      =
    ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)), w S := by
  classical
  unfold triangleSingletonMass triangleOtherMass
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ.filter fun S : Finset (Fin 3) => S ≠ ∅))
      (p := fun S : Finset (Fin 3) => S.card = 1)
      (f := fun S : Finset (Fin 3) => w S)
  calc
    (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)), w S)
        +
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅ ∧ S.card ≠ 1)), w S
      =
    (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin 3) => S ≠ ∅) with S.card = 1, w S)
      +
    ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin 3) => S ≠ ∅) with ¬ S.card = 1, w S := by
        rw [triangleNonemptySingletonSupport_filter_eq,
          triangleNonemptyOtherSupport_filter_eq]
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅), w S := by
        simpa using hsplit

theorem le_triangleSingletonMass_of_lazyWeightedAcceptance_gt_baseline
    (a b : Tensor [n2])
    (u : Fin 3 → Fin n3) (v : Fin 3 → Fin n4)
    (γ : ℝ)
    (Q : ℕ)
    (w : Finset (Fin 3) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hγ1 : γ < 1) :
    ((16 : ℝ) / (3 * (1 - γ))) *
        (triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
          - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q)))
      ≤
    triangleSingletonMass w := by
  have hγle : γ ≤ 1 := le_of_lt hγ1
  have hub :=
    triangleLazyWeightedAcceptance_le_zero_singleton_other
      (n2 := n2) (n3 := n3) (n4 := n4)
      (a := a) (b := b) (u := u) (v := v) (γ := γ) (w := w)
      ha hb hab hu hv hw_nonneg hγle
  have hnonzero :
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)), w S = 1 - w ∅ := by
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Finset (Fin 3))))
        (p := fun S : Finset (Fin 3) => S = ∅)
        (f := fun S : Finset (Fin 3) => w S)
    have hempty :
        ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S = ∅)), w S = w ∅ := by
      rw [triangleEmptySupport_filter_eq]
      simp
    calc
      ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => S ≠ ∅)), w S
        = ∑ S : Finset (Fin 3), w S - w ∅ := by
            rw [← hsplit, hempty]
            ring_nf
      _ = 1 - w ∅ := by rw [hsum]
  have hother :
      triangleOtherMass w = 1 - w ∅ - triangleSingletonMass w := by
    have hmass := triangleSingletonMass_add_triangleOtherMass_eq_nonzeroMass (w := w)
    nlinarith [hmass, hnonzero]
  have hub' :
      triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
        ≤
      (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q))
        + ((3 : ℝ) * (1 - γ) / 16) * triangleSingletonMass w := by
    rw [hother] at hub
    rw [hzero] at hub
    have hcalc :
        (1 / Q) + (1 - (1 - γ) / 4) * triangleSingletonMass w
          + (1 - 7 * (1 - γ) / 16) * (1 - 1 / Q - triangleSingletonMass w)
          =
        (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q))
          + ((3 : ℝ) * (1 - γ) / 16) * triangleSingletonMass w := by
      ring_nf
    exact hub.trans_eq hcalc
  have hcoeff_pos : 0 < (3 : ℝ) * (1 - γ) / 16 := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hmain :
      triangleLazyWeightedAcceptance (n2 := n2) (n3 := n3) (n4 := n4) a b u v γ w
        - (1 - 7 * (1 - γ) / 16 + (7 * (1 - γ)) / (16 * Q))
        ≤
      ((3 : ℝ) * (1 - γ) / 16) * triangleSingletonMass w := by
    linarith
  have hcoeff_nonneg : 0 ≤ ((16 : ℝ) / (3 * (1 - γ))) := by
    have : 0 < 3 * (1 - γ) := by nlinarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hmain hcoeff_nonneg
  have hcancel :
      ((16 : ℝ) / (3 * (1 - γ))) * (((3 : ℝ) * (1 - γ) / 16) * triangleSingletonMass w)
        = triangleSingletonMass w := by
    have hden : (3 : ℝ) * (1 - γ) ≠ 0 := by
      have hden_pos : 0 < (3 : ℝ) * (1 - γ) := by nlinarith
      exact ne_of_gt hden_pos
    have h1mg : 1 - γ ≠ 0 := by
      have h1mg_pos : 0 < 1 - γ := by linarith
      exact ne_of_gt h1mg_pos
    field_simp [hden, h1mg]
  simpa [hcancel] using hmul

end TriangleLazyMass

end
