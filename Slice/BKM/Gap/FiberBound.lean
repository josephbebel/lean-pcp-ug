import Slice.BKM.Gap.KDraws

/-!
# The per-exposure contraction bound (Section 6, step 3)

Fix a set `J` of `k` coordinates, two of them `i₁ ≠ i₂`, and let `W = J \ {i₁, i₂}`. Conditioned
on the pair-types exposed on `W`, the pair-types at `i₁` and `i₂` are two draws without
replacement from the residual population (`Slice.BKM.Gap.KDraws`). The contraction lemma of
Section 5 of the BKM multislice notes therefore applies on each fibre of the exposure map.

This file proves the bound on one fibre (`fiber_contraction_bound`): it identifies the edge sums
over one fibre with the weighted sums of Section 5 and derives

`|∑_{π over the fibre} f(left π) g(right π)| ≤ β √(∑ f(left π)²) √(∑ g(right π)²)`.

It also shows that orthogonality of `g` to lower juntas gives Section 5's degeneracy condition on
each fibre (`isDegenerateY_rightValue`). `Slice.BKM.Gap.EdgePairing` sums the fibres.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- The set of edge words realizing a given exposure on `W`. -/
def fiberSet {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3) :
    Finset (EdgeWord n) := by
  classical
  exact Finset.univ.filter (fun π : EdgeWord n => ∀ i ∈ W, π.1 i = u i)

lemma mem_fiberSet {n : ℕ} {W : Finset (Fin (6 * n))} {u : Fin (6 * n) → Fin 3 × Fin 3}
    {π : EdgeWord n} : π ∈ fiberSet W u ↔ ∀ i ∈ W, π.1 i = u i := by
  classical
  rw [fiberSet, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma card_fiberSet {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3) :
    (fiberSet W u).card = fiberCount W u := by
  classical
  rfl

/-! ### Grouping a fibre sum by a statistic of the two exposed coordinates -/

lemma sum_fiber_group {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (m : EdgeWord n → κ) (F : EdgeWord n → ℝ) (H : κ → ℝ)
    (hF : ∀ π ∈ fiberSet W u, F π = H (m π)) :
    ∑ π ∈ fiberSet W u, F π
      = ∑ c : κ, (((fiberSet W u).filter (fun π => m π = c)).card : ℝ) * H c := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to (s := fiberSet W u)
    (t := (Finset.univ : Finset κ)) (g := m) (f := F) (fun π _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hconst : ∀ π ∈ (fiberSet W u).filter (fun π => m π = c), F π = H c := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    rw [hF π hπ.1, hπ.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

lemma card_fiberSet_filter_pair {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (c : (Fin 3 × Fin 3) × Fin 3 × Fin 3) :
    ((fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₁, π.1 i₂) = c)).card
      = fiberCountPair W u i₁ i₂ c.1 c.2 := by
  classical
  rw [fiberCountPair]
  congr 1
  ext π
  simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]

lemma card_fiberSet_filter_x {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (c : Fin 3 × Fin 3) :
    ((fiberSet W u).filter (fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1) = c)).card
      = fiberCountX W u i₁ i₂ c.1 c.2 := by
  classical
  rw [fiberCountX]
  congr 1
  ext π
  simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]

lemma card_fiberSet_filter_y {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (c : Fin 3 × Fin 3) :
    ((fiberSet W u).filter (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2) = c)).card
      = fiberCountY W u i₁ i₂ c.1 c.2 := by
  classical
  rw [fiberCountY]
  congr 1
  ext π
  simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]

/-! ### The two exposed coordinates as a function of their colours

`f` is a junta on `W ∪ {i₁, i₂}` and every word in the fibre carries the same colours on `W`,
so `f (left π)` depends only on the two left colours at `i₁` and `i₂`. The function of those two
colours is defined as a fibrewise average, so no representative has to be chosen. -/

/-- `f` on left endpoints over one fibre, as a function of the two exposed left colours. -/
def leftValue {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (f : MultiSlice n → ℝ) (c : Fin 3 × Fin 3) : ℝ := by
  classical
  exact if ((fiberSet W u).filter
      (fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1) = c)).card = 0 then 0
    else (∑ π ∈ (fiberSet W u).filter
        (fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1) = c), f π.left)
      / (((fiberSet W u).filter
        (fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1) = c)).card : ℝ)

/-- `g` on right endpoints over one fibre, as a function of the two exposed right colours. -/
def rightValue {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (g : MultiSlice n → ℝ) (c : Fin 3 × Fin 3) : ℝ := by
  classical
  exact if ((fiberSet W u).filter
      (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2) = c)).card = 0 then 0
    else (∑ π ∈ (fiberSet W u).filter
        (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2) = c), g π.right)
      / (((fiberSet W u).filter
        (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2) = c)).card : ℝ)

lemma leftValue_apply {n : ℕ} {W : Finset (Fin (6 * n))} {u : Fin (6 * n) → Fin 3 × Fin 3}
    {i₁ i₂ : Fin (6 * n)} {f : MultiSlice n → ℝ}
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f)
    (π : EdgeWord n) (hπ : π ∈ fiberSet W u) :
    leftValue W u i₁ i₂ f ((π.1 i₁).1, (π.1 i₂).1) = f π.left := by
  classical
  set S := (fiberSet W u).filter
    (fun π' : EdgeWord n => ((π'.1 i₁).1, (π'.1 i₂).1) = ((π.1 i₁).1, (π.1 i₂).1)) with hS
  have hmem : π ∈ S := Finset.mem_filter.mpr ⟨hπ, rfl⟩
  have hcard : S.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero] at h
    rw [h] at hmem
    exact absurd hmem (Finset.notMem_empty π)
  have hconst : ∀ π' ∈ S, f π'.left = f π.left := by
    intro π' hπ'
    rw [hS, Finset.mem_filter] at hπ'
    obtain ⟨hπ'f, hcol⟩ := hπ'
    refine hfJ π'.left π.left (fun i hi => ?_)
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst hi
      exact (Prod.ext_iff.mp hcol).1
    · rcases Finset.mem_insert.mp hi with hi | hi
      · subst hi
        exact (Prod.ext_iff.mp hcol).2
      · show (π'.1 i).1 = (π.1 i).1
        rw [(mem_fiberSet.mp hπ'f) i hi, (mem_fiberSet.mp hπ) i hi]
  rw [leftValue, ← hS, ite_eq_right hcard, Finset.sum_congr rfl hconst, Finset.sum_const,
    nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  field_simp

lemma rightValue_apply {n : ℕ} {W : Finset (Fin (6 * n))} {u : Fin (6 * n) → Fin 3 × Fin 3}
    {i₁ i₂ : Fin (6 * n)} {g : MultiSlice n → ℝ}
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g)
    (π : EdgeWord n) (hπ : π ∈ fiberSet W u) :
    rightValue W u i₁ i₂ g ((π.1 i₁).2, (π.1 i₂).2) = g π.right := by
  classical
  set S := (fiberSet W u).filter
    (fun π' : EdgeWord n => ((π'.1 i₁).2, (π'.1 i₂).2) = ((π.1 i₁).2, (π.1 i₂).2)) with hS
  have hmem : π ∈ S := Finset.mem_filter.mpr ⟨hπ, rfl⟩
  have hcard : S.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero] at h
    rw [h] at hmem
    exact absurd hmem (Finset.notMem_empty π)
  have hconst : ∀ π' ∈ S, g π'.right = g π.right := by
    intro π' hπ'
    rw [hS, Finset.mem_filter] at hπ'
    obtain ⟨hπ'f, hcol⟩ := hπ'
    refine hgJ π'.right π.right (fun i hi => ?_)
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst hi
      exact (Prod.ext_iff.mp hcol).1
    · rcases Finset.mem_insert.mp hi with hi | hi
      · subst hi
        exact (Prod.ext_iff.mp hcol).2
      · show (π'.1 i).2 = (π.1 i).2
        rw [(mem_fiberSet.mp hπ'f) i hi, (mem_fiberSet.mp hπ) i hi]
  rw [rightValue, ← hS, ite_eq_right hcard, Finset.sum_congr rfl hconst, Finset.sum_const,
    nsmul_eq_mul]
  have : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  field_simp

/-! ### The three fibre sums -/

lemma sum_fiber_mul_eq {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (f g : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) :
    ∑ π ∈ fiberSet W u, f π.left * g π.right
      = ∑ p : (Fin 3 × Fin 3) × Fin 3 × Fin 3,
          (fiberCountPair W u i₁ i₂ p.1 p.2 : ℝ) *
            (leftValue W u i₁ i₂ f (p.1.1, p.2.1) * rightValue W u i₁ i₂ g (p.1.2, p.2.2)) := by
  classical
  rw [sum_fiber_group W u (fun π : EdgeWord n => (π.1 i₁, π.1 i₂))
    (fun π => f π.left * g π.right)
    (fun p => leftValue W u i₁ i₂ f (p.1.1, p.2.1) * rightValue W u i₁ i₂ g (p.1.2, p.2.2))
    (fun π hπ => by rw [leftValue_apply hfJ π hπ, rightValue_apply hgJ π hπ])]
  exact Finset.sum_congr rfl
    (fun p _ => by rw [card_fiberSet_filter_pair W u i₁ i₂ p])

lemma sum_fiber_left_sq_eq {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (f : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f) :
    ∑ π ∈ fiberSet W u, (f π.left) ^ 2
      = ∑ c : Fin 3 × Fin 3,
          (fiberCountX W u i₁ i₂ c.1 c.2 : ℝ) * (leftValue W u i₁ i₂ f c) ^ 2 := by
  classical
  rw [sum_fiber_group W u (fun π : EdgeWord n => ((π.1 i₁).1, (π.1 i₂).1))
    (fun π => (f π.left) ^ 2) (fun c => (leftValue W u i₁ i₂ f c) ^ 2)
    (fun π hπ => by rw [leftValue_apply hfJ π hπ])]
  exact Finset.sum_congr rfl (fun c _ => by rw [card_fiberSet_filter_x W u i₁ i₂ c])

lemma sum_fiber_right_sq_eq {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (g : MultiSlice n → ℝ)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) :
    ∑ π ∈ fiberSet W u, (g π.right) ^ 2
      = ∑ c : Fin 3 × Fin 3,
          (fiberCountY W u i₁ i₂ c.1 c.2 : ℝ) * (rightValue W u i₁ i₂ g c) ^ 2 := by
  classical
  rw [sum_fiber_group W u (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2))
    (fun π => (g π.right) ^ 2) (fun c => (rightValue W u i₁ i₂ g c) ^ 2)
    (fun π hπ => by rw [rightValue_apply hgJ π hπ])]
  exact Finset.sum_congr rfl (fun c _ => by rw [card_fiberSet_filter_y W u i₁ i₂ c])

/-! ### The Section 5 side: the contraction identity and Cauchy--Schwarz -/

lemma sum_prod_reindex (H : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ p : (Fin 3 × Fin 3) × Fin 3 × Fin 3, H p.1.1 p.1.2 p.2.1 p.2.2
      = ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, H a1 b1 a2 b2 := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a1 _ => Finset.sum_comm)

/-- **The joint sum is the `X`-weighted pairing with the contraction `K_M G`.** -/
lemma sum_jointWeight_eq_contraction (M : PopMap) (F G : Fin 3 × Fin 3 → ℝ) :
    ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (jointWeight M a1 a2 b1 b2 : ℝ) * (F (a1, a2) * G (b1, b2))
      = ∑ a1 : Fin 3, ∑ a2 : Fin 3,
          (pairWeightX M a1 a2 : ℝ) * (F (a1, a2) * twoCoordContraction M G (a1, a2)) := by
  classical
  refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
  by_cases hw : pairWeightX M a1 a2 = 0
  · have hsum : (∑ b1 : Fin 3, ∑ b2 : Fin 3, jointWeight M a1 a2 b1 b2) = 0 := by
      rw [← pairWeightX]; exact hw
    have h1 := Finset.sum_eq_zero_iff.mp hsum
    have hzero : ∀ b1 b2 : Fin 3, jointWeight M a1 a2 b1 b2 = 0 := by
      intro b1 b2
      exact Finset.sum_eq_zero_iff.mp (h1 b1 (Finset.mem_univ _)) b2 (Finset.mem_univ _)
    have hL : (∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (jointWeight M a1 a2 b1 b2 : ℝ) * (F (a1, a2) * G (b1, b2))) = 0 := by
      refine Finset.sum_eq_zero (fun b1 _ => Finset.sum_eq_zero (fun b2 _ => ?_))
      rw [hzero b1 b2]
      simp
    rw [hL, hw]
    simp
  · have hwR : (pairWeightX M a1 a2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw
    have hK : twoCoordContraction M G (a1, a2)
        = (∑ b1 : Fin 3, ∑ b2 : Fin 3, (jointWeight M a1 a2 b1 b2 : ℝ) * G (b1, b2))
            / (pairWeightX M a1 a2 : ℝ) := by
      rw [twoCoordContraction]
      simp only [ite_eq_right hwR]
    rw [hK]
    have hpull : (∑ b1 : Fin 3, ∑ b2 : Fin 3,
        (jointWeight M a1 a2 b1 b2 : ℝ) * (F (a1, a2) * G (b1, b2)))
        = F (a1, a2) * ∑ b1 : Fin 3, ∑ b2 : Fin 3,
            (jointWeight M a1 a2 b1 b2 : ℝ) * G (b1, b2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b1 _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b2 _ => by ring)
    rw [hpull]
    field_simp

/-- **Cauchy--Schwarz for the Section 5 weighted norm.** -/
lemma abs_sum_weighted_le (w : Fin 3 → Fin 3 → ℕ) (F H : Fin 3 × Fin 3 → ℝ) :
    |∑ a1 : Fin 3, ∑ a2 : Fin 3, (w a1 a2 : ℝ) * (F (a1, a2) * H (a1, a2))|
      ≤ Real.sqrt (weightedNormSq w F) * Real.sqrt (weightedNormSq w H) := by
  classical
  set φ : Fin 3 × Fin 3 → ℝ := fun c => Real.sqrt (w c.1 c.2) * F c with hφ
  set ψ : Fin 3 × Fin 3 → ℝ := fun c => Real.sqrt (w c.1 c.2) * H c with hψ
  have hsq : ∀ c : Fin 3 × Fin 3, Real.sqrt (w c.1 c.2) * Real.sqrt (w c.1 c.2)
      = (w c.1 c.2 : ℝ) := fun c => Real.mul_self_sqrt (by positivity)
  have hprod : ∀ c : Fin 3 × Fin 3, φ c * ψ c = (w c.1 c.2 : ℝ) * (F c * H c) := by
    intro c
    have h : φ c * ψ c
        = (Real.sqrt (w c.1 c.2) * Real.sqrt (w c.1 c.2)) * (F c * H c) := by
      rw [hφ, hψ]; ring
    rw [h, hsq c]
  have hnormF : ∑ c : Fin 3 × Fin 3, φ c ^ 2 = weightedNormSq w F := by
    rw [weightedNormSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    have h : φ (a1, a2) ^ 2
        = (Real.sqrt (w a1 a2) * Real.sqrt (w a1 a2)) * F (a1, a2) ^ 2 := by
      rw [hφ]; ring
    rw [h, hsq (a1, a2)]
  have hnormH : ∑ c : Fin 3 × Fin 3, ψ c ^ 2 = weightedNormSq w H := by
    rw [weightedNormSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    have h : ψ (a1, a2) ^ 2
        = (Real.sqrt (w a1 a2) * Real.sqrt (w a1 a2)) * H (a1, a2) ^ 2 := by
      rw [hψ]; ring
    rw [h, hsq (a1, a2)]
  have hreindex : (∑ a1 : Fin 3, ∑ a2 : Fin 3, (w a1 a2 : ℝ) * (F (a1, a2) * H (a1, a2)))
      = ∑ c : Fin 3 × Fin 3, φ c * ψ c := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl
      (fun a2 _ => (hprod (a1, a2)).symm))
  rw [hreindex, ← hnormF, ← hnormH]
  refine abs_le.mpr ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt _ φ ψ⟩
  have hneg := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3 × Fin 3)) φ (fun c => -ψ c)
  have hsame : ∑ c : Fin 3 × Fin 3, (fun c => -ψ c) c ^ 2 = ∑ c : Fin 3 × Fin 3, ψ c ^ 2 := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [hsame] at hneg
  have hL : ∑ c : Fin 3 × Fin 3, φ c * (fun c => -ψ c) c
      = -∑ c : Fin 3 × Fin 3, φ c * ψ c := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  rw [hL] at hneg
  linarith

/-! ### Reindexed fibre sums -/

lemma sum_fiber_mul_eq' {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (i₁ i₂ : Fin (6 * n)) (f g : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) :
    ∑ π ∈ fiberSet W u, f π.left * g π.right
      = ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
          (fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) : ℝ) *
            (leftValue W u i₁ i₂ f (a1, a2) * rightValue W u i₁ i₂ g (b1, b2)) := by
  rw [sum_fiber_mul_eq W u i₁ i₂ f g hfJ hgJ]
  exact sum_prod_reindex (fun a1 b1 a2 b2 =>
    (fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) : ℝ) *
      (leftValue W u i₁ i₂ f (a1, a2) * rightValue W u i₁ i₂ g (b1, b2)))

lemma sum_fiber_left_sq_eq' {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (f : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f) :
    ∑ π ∈ fiberSet W u, (f π.left) ^ 2
      = ∑ a1 : Fin 3, ∑ a2 : Fin 3,
          (fiberCountX W u i₁ i₂ a1 a2 : ℝ) * (leftValue W u i₁ i₂ f (a1, a2)) ^ 2 := by
  rw [sum_fiber_left_sq_eq W u i₁ i₂ f hfJ, Fintype.sum_prod_type]

lemma sum_fiber_right_sq_eq' {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (g : MultiSlice n → ℝ)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) :
    ∑ π ∈ fiberSet W u, (g π.right) ^ 2
      = ∑ b1 : Fin 3, ∑ b2 : Fin 3,
          (fiberCountY W u i₁ i₂ b1 b2 : ℝ) * (rightValue W u i₁ i₂ g (b1, b2)) ^ 2 := by
  rw [sum_fiber_right_sq_eq W u i₁ i₂ g hgJ, Fintype.sum_prod_type]

/-! ### The per-exposure bound -/

lemma weightedNormSq_nonneg (w : Fin 3 → Fin 3 → ℕ) (F : Fin 3 × Fin 3 → ℝ) :
    0 ≤ weightedNormSq w F := by
  rw [weightedNormSq]
  refine Finset.sum_nonneg (fun a1 _ => Finset.sum_nonneg (fun a2 _ => ?_))
  positivity

lemma real_two_point {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (a1 b1 a2 b2 : Fin 3) :
    (((6 * n - W.card) * (6 * n - W.card - 1) : ℕ) : ℝ)
        * (fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) : ℝ)
      = (jointWeight (residualPop W u) a1 a2 b1 b2 : ℝ) * (fiberCount W u : ℝ) := by
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ))
    (edgeWord_two_point_all W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 b1 a2 b2)

lemma real_pairX {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (a1 a2 : Fin 3) :
    (((6 * n - W.card) * (6 * n - W.card - 1) : ℕ) : ℝ) * (fiberCountX W u i₁ i₂ a1 a2 : ℝ)
      = (pairWeightX (residualPop W u) a1 a2 : ℝ) * (fiberCount W u : ℝ) := by
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ))
    (edgeWord_pairX_count W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 a2)

lemma real_pairY {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂) (b1 b2 : Fin 3) :
    (((6 * n - W.card) * (6 * n - W.card - 1) : ℕ) : ℝ) * (fiberCountY W u i₁ i₂ b1 b2 : ℝ)
      = (pairWeightY (residualPop W u) b1 b2 : ℝ) * (fiberCount W u : ℝ) := by
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ))
    (edgeWord_pairY_count W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 b1 b2)

/-- **The per-exposure contraction bound.** Fix an exposure `u` on `W` that is realized by an
edge word, and juntas `f, g` on `W ∪ {i₁, i₂}`. Suppose `β ≥ 0` satisfies the two-coordinate
contraction bound `hcontr` of Section 5 for every `ε0`-balanced population of total mass at
least `12`, the residual population of `u` is `ε0`-balanced with mass at least `12`, and
`rightValue W u i₁ i₂ g` is degenerate. Then the edge pairing over the fibre of `u` is at most
`β` times the product of the two fibrewise `L²` norms. -/
theorem fiber_contraction_bound {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂)
    (hm : 2 ≤ 6 * n - W.card)
    (f g : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g)
    (β ε0 : ℝ) (hβ : 0 ≤ β)
    (hcontr : ∀ M : PopMap, isBalancedPop M ε0 → 12 ≤ totalMass M →
        ∀ G : Fin 3 × Fin 3 → ℝ, isDegenerateY M G →
          weightedNormSq (pairWeightX M) (twoCoordContraction M G)
            ≤ β ^ 2 * weightedNormSq (pairWeightY M) G)
    (hbal : isBalancedPop (residualPop W u) ε0)
    (hmass : 12 ≤ totalMass (residualPop W u))
    (hdeg : isDegenerateY (residualPop W u) (rightValue W u i₁ i₂ g)) :
    |∑ π ∈ fiberSet W u, f π.left * g π.right|
      ≤ β * Real.sqrt (∑ π ∈ fiberSet W u, (f π.left) ^ 2)
          * Real.sqrt (∑ π ∈ fiberSet W u, (g π.right) ^ 2) := by
  classical
  set M : PopMap := residualPop W u with hM
  set F : Fin 3 × Fin 3 → ℝ := leftValue W u i₁ i₂ f with hF
  set G : Fin 3 × Fin 3 → ℝ := rightValue W u i₁ i₂ g with hG
  set D : ℝ := (((6 * n - W.card) * (6 * n - W.card - 1) : ℕ) : ℝ) with hDdef
  set C : ℝ := (fiberCount W u : ℝ) with hCdef
  set A : ℝ := ∑ π ∈ fiberSet W u, (f π.left) ^ 2 with hAdef
  set B : ℝ := ∑ π ∈ fiberSet W u, (g π.right) ^ 2 with hBdef
  set S : ℝ := ∑ π ∈ fiberSet W u, f π.left * g π.right with hSdef
  set nXF : ℝ := weightedNormSq (pairWeightX M) F with hnXF
  set nYG : ℝ := weightedNormSq (pairWeightY M) G with hnYG
  have hDpos : 0 < D := by
    rw [hDdef]
    have : 0 < (6 * n - W.card) * (6 * n - W.card - 1) := by
      have h1 : 0 < 6 * n - W.card := by omega
      have h2 : 0 < 6 * n - W.card - 1 := by omega
      exact Nat.mul_pos h1 h2
    exact_mod_cast this
  have hD0 : (0 : ℝ) ≤ D := hDpos.le
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hAdef]
    exact Finset.sum_nonneg (fun π _ => sq_nonneg _)
  have hB0 : (0 : ℝ) ≤ B := by
    rw [hBdef]
    exact Finset.sum_nonneg (fun π _ => sq_nonneg _)
  -- the three fibre sums in terms of Section 5's weighted sums
  have hSid : D * S = C * ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      (pairWeightX M a1 a2 : ℝ) * (F (a1, a2) * twoCoordContraction M G (a1, a2)) := by
    rw [← sum_jointWeight_eq_contraction M F G, hSdef,
      sum_fiber_mul_eq' W u i₁ i₂ f g hfJ hgJ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ =>
      Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => ?_))))
    have h := real_two_point W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 b1 a2 b2
    calc D * ((fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) : ℝ) * (F (a1, a2) * G (b1, b2)))
        = (D * (fiberCountPair W u i₁ i₂ (a1, b1) (a2, b2) : ℝ)) * (F (a1, a2) * G (b1, b2)) := by
          ring
      _ = ((jointWeight M a1 a2 b1 b2 : ℝ) * C) * (F (a1, a2) * G (b1, b2)) := by rw [h]
      _ = C * ((jointWeight M a1 a2 b1 b2 : ℝ) * (F (a1, a2) * G (b1, b2))) := by ring
  have hAid : D * A = C * nXF := by
    rw [hAdef, sum_fiber_left_sq_eq' W u i₁ i₂ f hfJ, hnXF, weightedNormSq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    have h := real_pairX W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 a1 a2
    calc D * ((fiberCountX W u i₁ i₂ a1 a2 : ℝ) * F (a1, a2) ^ 2)
        = (D * (fiberCountX W u i₁ i₂ a1 a2 : ℝ)) * F (a1, a2) ^ 2 := by ring
      _ = ((pairWeightX M a1 a2 : ℝ) * C) * F (a1, a2) ^ 2 := by rw [h]
      _ = C * ((pairWeightX M a1 a2 : ℝ) * F (a1, a2) ^ 2) := by ring
  have hBid : D * B = C * nYG := by
    rw [hBdef, sum_fiber_right_sq_eq' W u i₁ i₂ g hgJ, hnYG, weightedNormSq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => ?_))
    have h := real_pairY W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 b1 b2
    calc D * ((fiberCountY W u i₁ i₂ b1 b2 : ℝ) * G (b1, b2) ^ 2)
        = (D * (fiberCountY W u i₁ i₂ b1 b2 : ℝ)) * G (b1, b2) ^ 2 := by ring
      _ = ((pairWeightY M b1 b2 : ℝ) * C) * G (b1, b2) ^ 2 := by rw [h]
      _ = C * ((pairWeightY M b1 b2 : ℝ) * G (b1, b2) ^ 2) := by ring
  -- Section 5: Cauchy--Schwarz and the contraction bound
  have hcs := abs_sum_weighted_le (pairWeightX M) F (twoCoordContraction M G)
  have hnorm := hcontr M hbal hmass G hdeg
  have hsqrtK : Real.sqrt (weightedNormSq (pairWeightX M) (twoCoordContraction M G))
      ≤ β * Real.sqrt nYG := by
    have h1 : Real.sqrt (weightedNormSq (pairWeightX M) (twoCoordContraction M G))
        ≤ Real.sqrt (β ^ 2 * nYG) := Real.sqrt_le_sqrt hnorm
    have h2 : Real.sqrt (β ^ 2 * nYG) = β * Real.sqrt nYG := by
      rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
    rw [h2] at h1
    exact h1
  have hinner : |∑ a1 : Fin 3, ∑ a2 : Fin 3,
      (pairWeightX M a1 a2 : ℝ) * (F (a1, a2) * twoCoordContraction M G (a1, a2))|
      ≤ Real.sqrt nXF * (β * Real.sqrt nYG) := by
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_left hsqrtK (Real.sqrt_nonneg _)
  -- combine the normalizations
  have hprod : D * (Real.sqrt A * Real.sqrt B) = C * (Real.sqrt nXF * Real.sqrt nYG) := by
    have l1 : Real.sqrt (D * A) * Real.sqrt (D * B) = D * (Real.sqrt A * Real.sqrt B) := by
      rw [Real.sqrt_mul hD0, Real.sqrt_mul hD0]
      have hD2 : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0
      calc (Real.sqrt D * Real.sqrt A) * (Real.sqrt D * Real.sqrt B)
          = (Real.sqrt D * Real.sqrt D) * (Real.sqrt A * Real.sqrt B) := by ring
        _ = D * (Real.sqrt A * Real.sqrt B) := by rw [hD2]
    have l2 : Real.sqrt (C * nXF) * Real.sqrt (C * nYG)
        = C * (Real.sqrt nXF * Real.sqrt nYG) := by
      rw [Real.sqrt_mul hC0, Real.sqrt_mul hC0]
      have hC2 : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt hC0
      calc (Real.sqrt C * Real.sqrt nXF) * (Real.sqrt C * Real.sqrt nYG)
          = (Real.sqrt C * Real.sqrt C) * (Real.sqrt nXF * Real.sqrt nYG) := by ring
        _ = C * (Real.sqrt nXF * Real.sqrt nYG) := by rw [hC2]
    rw [← l1, ← l2, hAid, hBid]
  have hDS : D * |S| ≤ C * (Real.sqrt nXF * (β * Real.sqrt nYG)) := by
    have habs : D * |S| = |D * S| := by
      rw [abs_mul, abs_of_nonneg hD0]
    rw [habs, hSid, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_left hinner hC0
  have hfinal : D * |S| ≤ D * (β * Real.sqrt A * Real.sqrt B) := by
    have : D * (β * Real.sqrt A * Real.sqrt B) = β * (D * (Real.sqrt A * Real.sqrt B)) := by ring
    rw [this, hprod]
    have : C * (Real.sqrt nXF * (β * Real.sqrt nYG))
        = β * (C * (Real.sqrt nXF * Real.sqrt nYG)) := by ring
    rw [← this]
    exact hDS
  exact le_of_mul_le_mul_left hfinal hDpos

/-! ### The degeneracy of the fibrewise right-hand function

Conditioned on the exposure, the `Y`-marginal weight of the residual population is proportional
to the number of edge words with prescribed right colours, and that count factors through the
vertex `y` (the row-sum observation of the notes). So the vanishing of the conditional vertex
sums of `g`, i.e. orthogonality of `g` to juntas on `k-1` coordinates, gives Section 5's
degeneracy condition `isDegenerateY`. -/

lemma fiberSet_filter_right_eq {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (P : MultiSlice n → Prop) [DecidablePred P] :
    (fiberSet W u).filter (fun π : EdgeWord n => P π.right)
      = Finset.univ.filter (fun π : EdgeWord n => (∀ i ∈ W, π.1 i = u i) ∧ P π.right) := by
  classical
  ext π
  simp only [fiberSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The fibre sum of `g` over right endpoints satisfying `P` is the common fibre size times the
vertex sum of `g` over compatible endpoints satisfying `P`. -/
lemma sum_fiber_right_eq_const {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (y₀ : MultiSlice n) (hy₀ : ∀ i ∈ W, y₀.1 i = (u i).2)
    (P : MultiSlice n → Prop) [DecidablePred P] (g : MultiSlice n → ℝ) :
    ∑ π ∈ (fiberSet W u).filter (fun π : EdgeWord n => P π.right), g π.right
      = (fiberCardR W u y₀ : ℝ)
          * ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n =>
              (∀ i ∈ W, y.1 i = (u i).2) ∧ P y), g y := by
  classical
  rw [fiberSet_filter_right_eq W u P, sum_edgeWord_right_eq W u P g]
  rw [Finset.mul_sum]
  have hsub : Finset.univ.filter (fun y : MultiSlice n => (∀ i ∈ W, y.1 i = (u i).2) ∧ P y)
      ⊆ Finset.univ.filter P := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩
  have hzero : ∀ y ∈ Finset.univ.filter P,
      y ∉ Finset.univ.filter (fun y : MultiSlice n => (∀ i ∈ W, y.1 i = (u i).2) ∧ P y) →
      (fiberCardR W u y : ℝ) * g y = 0 := by
    intro y hy hy'
    have hPy : P y := (Finset.mem_filter.mp hy).2
    have hcompat : ¬ (∀ i ∈ W, y.1 i = (u i).2) := by
      intro hc
      exact hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hPy⟩)
    have hzeroC : fiberCardR W u y = 0 := by
      refine fiberCardR_eq_zero W u y ?_
      by_contra hcon
      apply hcompat
      intro i hi
      by_contra hne
      exact hcon ⟨i, hi, hne⟩
    rw [hzeroC]
    simp
  have hstep := Finset.sum_subset hsub hzero
  rw [← hstep]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  obtain ⟨hcompat, _⟩ := (Finset.mem_filter.mp hy).2
  have hval : fiberCardR W u y = fiberCardR W u y₀ := by
    refine fiberCardR_eq_of_agree W u y y₀ (fun i hi => ?_)
    rw [hcompat i hi, hy₀ i hi]
  rw [hval]

lemma sum_fiberCountY_fst {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (g : MultiSlice n → ℝ)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) (b1 : Fin 3) :
    ∑ b2 : Fin 3, (fiberCountY W u i₁ i₂ b1 b2 : ℝ) * rightValue W u i₁ i₂ g (b1, b2)
      = ∑ π ∈ (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₁).2 = b1), g π.right := by
  classical
  have hgroup := sum_fiber_group W u (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2))
    (fun π : EdgeWord n => if (π.1 i₁).2 = b1 then g π.right else 0)
    (fun c : Fin 3 × Fin 3 => if c.1 = b1 then rightValue W u i₁ i₂ g c else 0)
    (fun π hπ => by
      by_cases h : (π.1 i₁).2 = b1
      · rw [ite_eq_left h, ite_eq_left h, rightValue_apply hgJ π hπ]
      · rw [ite_eq_right h, ite_eq_right h])
  have hL : ∑ π ∈ fiberSet W u, (if (π.1 i₁).2 = b1 then g π.right else 0)
      = ∑ π ∈ (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₁).2 = b1), g π.right :=
    (Finset.sum_filter _ _).symm
  rw [hL] at hgroup
  rw [hgroup, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single b1]
  · refine Finset.sum_congr rfl (fun b2 _ => ?_)
    rw [ite_eq_left rfl, card_fiberSet_filter_y W u i₁ i₂ (b1, b2)]
  · intro c1 _ hc1
    refine Finset.sum_eq_zero (fun b2 _ => ?_)
    rw [ite_eq_right hc1]
    simp
  · intro h
    exact absurd (Finset.mem_univ b1) h

lemma sum_fiberCountY_snd {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3) (i₁ i₂ : Fin (6 * n)) (g : MultiSlice n → ℝ)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g) (b2 : Fin 3) :
    ∑ b1 : Fin 3, (fiberCountY W u i₁ i₂ b1 b2 : ℝ) * rightValue W u i₁ i₂ g (b1, b2)
      = ∑ π ∈ (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₂).2 = b2), g π.right := by
  classical
  have hgroup := sum_fiber_group W u (fun π : EdgeWord n => ((π.1 i₁).2, (π.1 i₂).2))
    (fun π : EdgeWord n => if (π.1 i₂).2 = b2 then g π.right else 0)
    (fun c : Fin 3 × Fin 3 => if c.2 = b2 then rightValue W u i₁ i₂ g c else 0)
    (fun π hπ => by
      by_cases h : (π.1 i₂).2 = b2
      · rw [ite_eq_left h, ite_eq_left h, rightValue_apply hgJ π hπ]
      · rw [ite_eq_right h, ite_eq_right h])
  have hL : ∑ π ∈ fiberSet W u, (if (π.1 i₂).2 = b2 then g π.right else 0)
      = ∑ π ∈ (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₂).2 = b2), g π.right :=
    (Finset.sum_filter _ _).symm
  rw [hL] at hgroup
  rw [hgroup, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  rw [Finset.sum_eq_single b2]
  · rw [ite_eq_left rfl, card_fiberSet_filter_y W u i₁ i₂ (b1, b2)]
  · intro c2 _ hc2
    rw [ite_eq_right hc2]
    simp
  · intro h
    exact absurd (Finset.mem_univ b2) h

/-- **Degeneracy on a fibre.** If the sums of `g` vanish after fixing the exposure on `W` and
either one of the two additional right colours, then `rightValue` satisfies Section 5's
degeneracy condition `isDegenerateY`. -/
theorem isDegenerateY_rightValue {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (i₁ i₂ : Fin (6 * n)) (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂)
    (g : MultiSlice n → ℝ) (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g)
    (hg₁ : ∀ b1 : Fin 3, ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n =>
        (∀ i ∈ W, y.1 i = (u i).2) ∧ y.1 i₁ = b1), g y = 0)
    (hg₂ : ∀ b2 : Fin 3, ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n =>
        (∀ i ∈ W, y.1 i = (u i).2) ∧ y.1 i₂ = b2), g y = 0) :
    isDegenerateY (residualPop W u) (rightValue W u i₁ i₂ g) := by
  classical
  set π₀' : EdgeWord n := ⟨π₀, mem_edgeWords_iff.mp hπ₀⟩ with hπ₀'
  have hmem : π₀' ∈ fiberSet W u := mem_fiberSet.mpr hagree
  have hy₀ : ∀ i ∈ W, (π₀'.right).1 i = (u i).2 := by
    intro i hi
    show (π₀ i).2 = (u i).2
    rw [hagree i hi]
  have hCpos : (0 : ℝ) < (fiberCount W u : ℝ) := by
    have : 0 < fiberCount W u := by
      rw [← card_fiberSet]
      exact Finset.card_pos.mpr ⟨π₀', hmem⟩
    exact_mod_cast this
  set D : ℝ := (((6 * n - W.card) * (6 * n - W.card - 1) : ℕ) : ℝ) with hDdef
  constructor
  · intro b1
    have hfilt : (fiberSet W u).filter (fun π : EdgeWord n => (π.right).1 i₁ = b1)
        = (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₁).2 = b1) :=
      Finset.filter_congr (fun π _ => Iff.rfl)
    have hzero : ∑ π ∈ (fiberSet W u).filter
        (fun π : EdgeWord n => (π.1 i₁).2 = b1), g π.right = 0 := by
      rw [← hfilt, sum_fiber_right_eq_const W u π₀'.right hy₀
        (fun y : MultiSlice n => y.1 i₁ = b1) g, hg₁ b1, mul_zero]
    have hmain : (fiberCount W u : ℝ)
        * ∑ b2 : Fin 3, (pairWeightY (residualPop W u) b1 b2 : ℝ)
            * rightValue W u i₁ i₂ g (b1, b2)
        = D * ∑ b2 : Fin 3, (fiberCountY W u i₁ i₂ b1 b2 : ℝ)
            * rightValue W u i₁ i₂ g (b1, b2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b2 _ => ?_)
      have h := real_pairY W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 b1 b2
      calc (fiberCount W u : ℝ) * ((pairWeightY (residualPop W u) b1 b2 : ℝ)
              * rightValue W u i₁ i₂ g (b1, b2))
          = ((pairWeightY (residualPop W u) b1 b2 : ℝ) * (fiberCount W u : ℝ))
              * rightValue W u i₁ i₂ g (b1, b2) := by ring
        _ = (D * (fiberCountY W u i₁ i₂ b1 b2 : ℝ)) * rightValue W u i₁ i₂ g (b1, b2) := by
              rw [← h]
        _ = D * ((fiberCountY W u i₁ i₂ b1 b2 : ℝ) * rightValue W u i₁ i₂ g (b1, b2)) := by ring
    rw [sum_fiberCountY_fst W u i₁ i₂ g hgJ b1, hzero, mul_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_left (ne_of_gt hCpos)
  · intro b2
    have hfilt : (fiberSet W u).filter (fun π : EdgeWord n => (π.right).1 i₂ = b2)
        = (fiberSet W u).filter (fun π : EdgeWord n => (π.1 i₂).2 = b2) :=
      Finset.filter_congr (fun π _ => Iff.rfl)
    have hzero : ∑ π ∈ (fiberSet W u).filter
        (fun π : EdgeWord n => (π.1 i₂).2 = b2), g π.right = 0 := by
      rw [← hfilt, sum_fiber_right_eq_const W u π₀'.right hy₀
        (fun y : MultiSlice n => y.1 i₂ = b2) g, hg₂ b2, mul_zero]
    have hmain : (fiberCount W u : ℝ)
        * ∑ b1 : Fin 3, (pairWeightY (residualPop W u) b1 b2 : ℝ)
            * rightValue W u i₁ i₂ g (b1, b2)
        = D * ∑ b1 : Fin 3, (fiberCountY W u i₁ i₂ b1 b2 : ℝ)
            * rightValue W u i₁ i₂ g (b1, b2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b1 _ => ?_)
      have h := real_pairY W u hπ₀ hagree i₁ i₂ h₁ h₂ h12 b1 b2
      calc (fiberCount W u : ℝ) * ((pairWeightY (residualPop W u) b1 b2 : ℝ)
              * rightValue W u i₁ i₂ g (b1, b2))
          = ((pairWeightY (residualPop W u) b1 b2 : ℝ) * (fiberCount W u : ℝ))
              * rightValue W u i₁ i₂ g (b1, b2) := by ring
        _ = (D * (fiberCountY W u i₁ i₂ b1 b2 : ℝ)) * rightValue W u i₁ i₂ g (b1, b2) := by
              rw [← h]
        _ = D * ((fiberCountY W u i₁ i₂ b1 b2 : ℝ) * rightValue W u i₁ i₂ g (b1, b2)) := by ring
    rw [sum_fiberCountY_snd W u i₁ i₂ g hgJ b2, hzero, mul_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_left (ne_of_gt hCpos)

end Slice.BKM.Gap
