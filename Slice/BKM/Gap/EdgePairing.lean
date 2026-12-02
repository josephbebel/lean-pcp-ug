import Slice.BKM.Gap.FiberBound

/-!
# The edge pairing of a degenerate junta (Section 6, step 3)

This file sums the per-exposure bound of `Slice.BKM.Gap.FiberBound` over all exposures and
obtains the Section 6 statement of the BKM multislice notes (`edge_pairing_bound`): for juntas
`f, g` on `W ∪ {i₁, i₂}` with `g` orthogonal to every `(|W|+1)`-junta, the edge pairing
`∑_π f(left π) g(right π)` is at most `β` times the product of the two `L²` norms, where `β` is a
constant for which the two-coordinate contraction bound of Section 5 holds.

The proof applies Cauchy–Schwarz twice: the fibrewise bound is a product of two fibrewise `L²`
norms, and `Real.sum_sqrt_mul_sqrt_le` turns the sum over exposures of that product into the
product of the global norms. The fibres of the exposure map partition the edge set, so the two
square sums add up exactly.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- The exposure of a word on `W`, normalized off `W` so that it is a function on all of
`Fin (6n)` and two words have the same exposure exactly when they agree on `W`. -/
def exposeOn {n : ℕ} (W : Finset (Fin (6 * n))) (π : EdgeWord n) :
    Fin (6 * n) → Fin 3 × Fin 3 := by
  classical
  exact fun i => if i ∈ W then π.1 i else (0, 1)

/-- On `W`, the exposure of `π` is the pair-type of `π`. -/
lemma exposeOn_apply_mem {n : ℕ} (W : Finset (Fin (6 * n))) (π : EdgeWord n)
    {i : Fin (6 * n)} (hi : i ∈ W) : exposeOn W π i = π.1 i := by
  classical
  rw [exposeOn, ite_eq_left hi]

/-- Two edge words have the same exposure on `W` exactly when they agree on `W`. -/
lemma exposeOn_eq_iff {n : ℕ} (W : Finset (Fin (6 * n))) (π π' : EdgeWord n) :
    exposeOn W π = exposeOn W π' ↔ ∀ i ∈ W, π.1 i = π'.1 i := by
  classical
  constructor
  · intro h i hi
    have := congrFun h i
    rwa [exposeOn_apply_mem W π hi, exposeOn_apply_mem W π' hi] at this
  · intro h
    funext i
    by_cases hi : i ∈ W
    · rw [exposeOn_apply_mem W π hi, exposeOn_apply_mem W π' hi, h i hi]
    · rw [exposeOn, exposeOn, ite_eq_right hi, ite_eq_right hi]

lemma filter_exposeOn_eq_fiberSet {n : ℕ} (W : Finset (Fin (6 * n))) (π₀ : EdgeWord n) :
    Finset.univ.filter (fun π : EdgeWord n => exposeOn W π = exposeOn W π₀)
      = fiberSet W (exposeOn W π₀) := by
  classical
  ext π
  rw [Finset.mem_filter, mem_fiberSet]
  constructor
  · rintro ⟨_, h⟩
    intro i hi
    rw [exposeOn_apply_mem W π₀ hi]
    exact (exposeOn_eq_iff W π π₀).mp h i hi
  · intro h
    refine ⟨Finset.mem_univ _, (exposeOn_eq_iff W π π₀).mpr (fun i hi => ?_)⟩
    rw [h i hi, exposeOn_apply_mem W π₀ hi]

/-! ### The residual population of an exposure is nearly balanced -/

lemma isBalancedPop_mono {M : PopMap} {ε ε' : ℝ} (h : isBalancedPop M ε) (hle : ε ≤ ε') :
    isBalancedPop M ε' := fun a b hab => (h a b hab).trans hle

lemma totalMass_residualPop {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i) :
    totalMass (residualPop W u) = 6 * n - W.card := by
  classical
  have hdiag : ∀ a : Fin 3, residualProfile W u (a, a) = 0 := by
    intro a
    rw [residualProfile, pairProfile_diag]
    omega
  have hsplit : totalMass (residualPop W u) = ∑ p : Fin 3 × Fin 3, residualProfile W u p := by
    rw [totalMass, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases hab : a = b
    · subst hab
      simp [hdiag a]
    · rw [ite_eq_right hab]
      rfl
  rw [hsplit]
  exact sum_residualProfile hπ₀ hagree

lemma residualPop_le {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    (a b : Fin 3) (hab : a ≠ b) : residualPop W u a b ≤ n := by
  show residualProfile W u (a, b) ≤ n
  rw [residualProfile, pairProfile_offDiag n hab]
  omega

lemma residualPop_ge {n : ℕ} (W : Finset (Fin (6 * n))) (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (a b : Fin 3) (hab : a ≠ b) : n ≤ residualPop W u a b + W.card := by
  classical
  have hle : exposedCount W u (a, b) ≤ W.card := by
    rw [exposedCount]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hadd := residualProfile_add hπ₀ hagree (a, b)
  rw [pairProfile_offDiag n hab] at hadd
  show n ≤ residualProfile W u (a, b) + W.card
  omega

/-- The residual population after exposing `W` is within `5|W| / (6(6n - |W|))` of uniform. -/
lemma isBalancedPop_residualPop {n : ℕ} (W : Finset (Fin (6 * n)))
    (u : Fin (6 * n) → Fin 3 × Fin 3)
    {π₀ : Fin (6 * n) → Fin 3 × Fin 3} (hπ₀ : π₀ ∈ edgeWords n) (hagree : ∀ i ∈ W, π₀ i = u i)
    (hlt : W.card < 6 * n) :
    isBalancedPop (residualPop W u)
      (5 * (W.card : ℝ) / (6 * (6 * (n : ℝ) - (W.card : ℝ)))) := by
  classical
  refine isBalancedPop_of_residual n W.card (residualPop W u) ?_ ?_ ?_ hlt
  · rw [totalMass_residualPop W u hπ₀ hagree]
    omega
  · exact fun a b hab => residualPop_ge W u hπ₀ hagree a b hab
  · exact fun a b hab => residualPop_le W u a b hab

/-! ### The global bound -/

/-- **The Section 6 edge-pairing bound.** Let `i₁ ≠ i₂` lie outside `W`, with `12 + |W| ≤ 6n`,
and let `f, g` be juntas on `W ∪ {i₁, i₂}` such that the sum of `g` over every subcube fixing at
most `|W| + 1` coordinates vanishes. Suppose `β ≥ 0` satisfies the two-coordinate contraction
bound `hcontr` of Section 5 for every population that is `ε0`-balanced with total mass at least
`12`, where `ε0 ≥ 5|W| / (6(6n - |W|))`. Then
`|∑_π f(left π) g(right π)| ≤ β √(∑_π f(left π)²) √(∑_π g(right π)²)`. -/
theorem edge_pairing_bound {n : ℕ} (W : Finset (Fin (6 * n))) (i₁ i₂ : Fin (6 * n))
    (h₁ : i₁ ∉ W) (h₂ : i₂ ∉ W) (h12 : i₁ ≠ i₂)
    (hm : 2 ≤ 6 * n - W.card) (hlt : W.card < 6 * n) (hmass : 12 + W.card ≤ 6 * n)
    (f g : MultiSlice n → ℝ)
    (hfJ : IsJunta n (insert i₁ (insert i₂ W)) f)
    (hgJ : IsJunta n (insert i₁ (insert i₂ W)) g)
    (hgorth : ∀ (K : Finset (Fin (6 * n))) (α : Fin (6 * n) → Fin 3), K.card ≤ W.card + 1 →
        ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n => ∀ i ∈ K, y.1 i = α i), g y = 0)
    (β ε0 : ℝ) (hβ : 0 ≤ β)
    (hcontr : ∀ M : PopMap, isBalancedPop M ε0 → 12 ≤ totalMass M →
        ∀ G : Fin 3 × Fin 3 → ℝ, isDegenerateY M G →
          weightedNormSq (pairWeightX M) (twoCoordContraction M G)
            ≤ β ^ 2 * weightedNormSq (pairWeightY M) G)
    (hε : 5 * (W.card : ℝ) / (6 * (6 * (n : ℝ) - (W.card : ℝ))) ≤ ε0) :
    |∑ π : EdgeWord n, f π.left * g π.right|
      ≤ β * Real.sqrt (∑ π : EdgeWord n, (f π.left) ^ 2)
          * Real.sqrt (∑ π : EdgeWord n, (g π.right) ^ 2) := by
  classical
  set T : Finset (Fin (6 * n) → Fin 3 × Fin 3) :=
    (Finset.univ : Finset (EdgeWord n)).image (exposeOn W) with hT
  set Afun : (Fin (6 * n) → Fin 3 × Fin 3) → ℝ := fun u =>
    ∑ π ∈ Finset.univ.filter (fun π : EdgeWord n => exposeOn W π = u), (f π.left) ^ 2 with hAfun
  set Bfun : (Fin (6 * n) → Fin 3 × Fin 3) → ℝ := fun u =>
    ∑ π ∈ Finset.univ.filter (fun π : EdgeWord n => exposeOn W π = u), (g π.right) ^ 2 with hBfun
  set Sfun : (Fin (6 * n) → Fin 3 × Fin 3) → ℝ := fun u =>
    ∑ π ∈ Finset.univ.filter (fun π : EdgeWord n => exposeOn W π = u),
      f π.left * g π.right with hSfun
  have hmaps : ∀ π ∈ (Finset.univ : Finset (EdgeWord n)), exposeOn W π ∈ T := by
    intro π _
    exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩
  have hsplit : ∀ F : EdgeWord n → ℝ,
      ∑ π : EdgeWord n, F π
        = ∑ u ∈ T, ∑ π ∈ Finset.univ.filter (fun π : EdgeWord n => exposeOn W π = u), F π :=
    fun F => (Finset.sum_fiberwise_of_maps_to hmaps F).symm
  have hA0 : ∀ u, 0 ≤ Afun u := fun u => Finset.sum_nonneg (fun π _ => sq_nonneg _)
  have hB0 : ∀ u, 0 ≤ Bfun u := fun u => Finset.sum_nonneg (fun π _ => sq_nonneg _)
  -- the fibrewise bound
  have hfiber : ∀ u ∈ T, |Sfun u| ≤ β * (Real.sqrt (Afun u) * Real.sqrt (Bfun u)) := by
    intro u hu
    obtain ⟨π₀, -, hπ₀eq⟩ := Finset.mem_image.mp hu
    subst hπ₀eq
    have hset := filter_exposeOn_eq_fiberSet W π₀
    have hw : π₀.1 ∈ edgeWords n := mem_edgeWords_iff.mpr π₀.2
    have hagree : ∀ i ∈ W, π₀.1 i = exposeOn W π₀ i :=
      fun i hi => (exposeOn_apply_mem W π₀ hi).symm
    have hbal : isBalancedPop (residualPop W (exposeOn W π₀)) ε0 :=
      isBalancedPop_mono (isBalancedPop_residualPop W _ hw hagree hlt) hε
    have hmass' : 12 ≤ totalMass (residualPop W (exposeOn W π₀)) := by
      rw [totalMass_residualPop W _ hw hagree]
      omega
    have hdeg : isDegenerateY (residualPop W (exposeOn W π₀))
        (rightValue W (exposeOn W π₀) i₁ i₂ g) := by
      refine isDegenerateY_rightValue W _ hw hagree i₁ i₂ h₁ h₂ h12 g hgJ ?_ ?_
      · intro b1
        have hK : (insert i₁ W).card ≤ W.card + 1 := by
          rw [Finset.card_insert_of_notMem h₁]
        have hfilt : Finset.univ.filter (fun y : MultiSlice n =>
            (∀ i ∈ W, y.1 i = (exposeOn W π₀ i).2) ∧ y.1 i₁ = b1)
            = Finset.univ.filter (fun y : MultiSlice n =>
              ∀ i ∈ insert i₁ W, y.1 i =
                (if i = i₁ then b1 else (exposeOn W π₀ i).2)) := by
          refine Finset.filter_congr (fun y _ => ?_)
          constructor
          · rintro ⟨hW, hi1⟩ i hi
            rcases Finset.mem_insert.mp hi with hi | hi
            · subst hi; simpa using hi1
            · have hne : i ≠ i₁ := fun hcon => h₁ (hcon ▸ hi)
              rw [ite_eq_right hne]
              exact hW i hi
          · intro hall
            refine ⟨fun i hi => ?_, ?_⟩
            · have hne : i ≠ i₁ := fun hcon => h₁ (hcon ▸ hi)
              have := hall i (Finset.mem_insert_of_mem hi)
              rwa [ite_eq_right hne] at this
            · have := hall i₁ (Finset.mem_insert_self _ _)
              simpa using this
        rw [hfilt]
        exact hgorth (insert i₁ W) _ hK
      · intro b2
        have hK : (insert i₂ W).card ≤ W.card + 1 := by
          rw [Finset.card_insert_of_notMem h₂]
        have hfilt : Finset.univ.filter (fun y : MultiSlice n =>
            (∀ i ∈ W, y.1 i = (exposeOn W π₀ i).2) ∧ y.1 i₂ = b2)
            = Finset.univ.filter (fun y : MultiSlice n =>
              ∀ i ∈ insert i₂ W, y.1 i =
                (if i = i₂ then b2 else (exposeOn W π₀ i).2)) := by
          refine Finset.filter_congr (fun y _ => ?_)
          constructor
          · rintro ⟨hW, hi2⟩ i hi
            rcases Finset.mem_insert.mp hi with hi | hi
            · subst hi; simpa using hi2
            · have hne : i ≠ i₂ := fun hcon => h₂ (hcon ▸ hi)
              rw [ite_eq_right hne]
              exact hW i hi
          · intro hall
            refine ⟨fun i hi => ?_, ?_⟩
            · have hne : i ≠ i₂ := fun hcon => h₂ (hcon ▸ hi)
              have := hall i (Finset.mem_insert_of_mem hi)
              rwa [ite_eq_right hne] at this
            · have := hall i₂ (Finset.mem_insert_self _ _)
              simpa using this
        rw [hfilt]
        exact hgorth (insert i₂ W) _ hK
    have hbound := fiber_contraction_bound W (exposeOn W π₀) hw hagree i₁ i₂ h₁ h₂ h12 hm
      f g hfJ hgJ β ε0 hβ hcontr hbal hmass' hdeg
    simp only [hSfun, hAfun, hBfun, hset]
    calc |∑ π ∈ fiberSet W (exposeOn W π₀), f π.left * g π.right|
        ≤ β * Real.sqrt (∑ π ∈ fiberSet W (exposeOn W π₀), (f π.left) ^ 2)
            * Real.sqrt (∑ π ∈ fiberSet W (exposeOn W π₀), (g π.right) ^ 2) := hbound
      _ = β * (Real.sqrt (∑ π ∈ fiberSet W (exposeOn W π₀), (f π.left) ^ 2)
            * Real.sqrt (∑ π ∈ fiberSet W (exposeOn W π₀), (g π.right) ^ 2)) := by ring
  -- sum over the fibres
  calc |∑ π : EdgeWord n, f π.left * g π.right|
      = |∑ u ∈ T, Sfun u| := by rw [hsplit (fun π => f π.left * g π.right)]
    _ ≤ ∑ u ∈ T, |Sfun u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ T, β * (Real.sqrt (Afun u) * Real.sqrt (Bfun u)) :=
        Finset.sum_le_sum hfiber
    _ = β * ∑ u ∈ T, Real.sqrt (Afun u) * Real.sqrt (Bfun u) := by rw [Finset.mul_sum]
    _ ≤ β * (Real.sqrt (∑ u ∈ T, Afun u) * Real.sqrt (∑ u ∈ T, Bfun u)) := by
        exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le T hA0 hB0) hβ
    _ = β * Real.sqrt (∑ π : EdgeWord n, (f π.left) ^ 2)
          * Real.sqrt (∑ π : EdgeWord n, (g π.right) ^ 2) := by
        rw [hsplit (fun π => (f π.left) ^ 2), hsplit (fun π => (g π.right) ^ 2)]
        ring

end Slice.BKM.Gap
