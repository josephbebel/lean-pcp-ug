import Slice.BKM.Gap.EdgePairing

/-!
# From the edge pairing to the walk operator

This file completes step 3 of Section 6 of the notes on the Braverman–Khot–Minzer (BKM) balanced
multislice (see `Slice.BKM.Gap.Basic`).  `Slice.BKM.Gap.EdgePairing`
bounds the edge pairing of a degenerate junta (`edge_pairing_bound`).  This file turns that into
the hypothesis of `walkE_levelE_bound`, i.e. into a bound on `⟪g, T_n g⟫` for
`g ∈ degenJuntaE n J k` (`degenJuntaE_walk_bound`), and hence into a level bound for `T_n`
(`exists_level_contraction`).

The two conversions are elementary: the walk operator is the edge sum divided by the (constant)
degree, and each vertex occurs as the left -- and, by the swap involution on words, as the right
-- endpoint of exactly `deg` edges.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-! ### The swap involution on edge words -/

/-- Swapping the two colours of every letter of an edge word. -/
def edgeWordSwap {n : ℕ} (π : EdgeWord n) : EdgeWord n :=
  ⟨fun i => ((π.1 i).2, (π.1 i).1), by
    classical
    refine ⟨fun i => (π.2.1 i).symm, fun a b hab => ?_⟩
    have hset : (Finset.univ.filter
        (fun i => ((π.1 i).2, (π.1 i).1) = (a, b)))
        = Finset.univ.filter (fun i => π.1 i = (b, a)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hset]
    exact π.2.2 b a (Ne.symm hab)⟩

lemma edgeWordSwap_left {n : ℕ} (π : EdgeWord n) : (edgeWordSwap π).left = π.right := rfl

lemma edgeWordSwap_involutive {n : ℕ} (π : EdgeWord n) :
    edgeWordSwap (edgeWordSwap π) = π := by
  apply Subtype.ext
  funext i
  rfl

/-! ### Counting edges by endpoint -/

lemma sum_edgeWord_left {n : ℕ} (hn : 1 ≤ n) (F : MultiSlice n → ℝ) :
    ∑ π : EdgeWord n, F π.left
      = ((neighbors n (balancedWord n hn)).card : ℝ) * ∑ x : MultiSlice n, F x := by
  classical
  rw [← sum_neighbors_eq_sum_edgeWords (fun x _ => F x)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, neighbors_card_eq n x (balancedWord n hn)]

lemma sum_edgeWord_right {n : ℕ} (hn : 1 ≤ n) (F : MultiSlice n → ℝ) :
    ∑ π : EdgeWord n, F π.right
      = ((neighbors n (balancedWord n hn)).card : ℝ) * ∑ x : MultiSlice n, F x := by
  classical
  have hbij : ∑ π : EdgeWord n, F π.right = ∑ π : EdgeWord n, F π.left := by
    refine Finset.sum_nbij' (fun π => edgeWordSwap π) (fun π => edgeWordSwap π) ?_ ?_ ?_ ?_ ?_
    · intro π _
      exact Finset.mem_univ _
    · intro π _
      exact Finset.mem_univ _
    · intro π _
      exact edgeWordSwap_involutive π
    · intro π _
      exact edgeWordSwap_involutive π
    · intro π _
      rw [edgeWordSwap_left]
  rw [hbij, sum_edgeWord_left hn]

/-! ### The Euclidean-space dictionary -/

lemma inner_eq_sum {n : ℕ} (a b : FnSpace n) :
    ⟪a, b⟫_ℝ = ∑ x : MultiSlice n, a x * b x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [RCLike.inner_apply, mul_comm]

lemma norm_sq_eq_sum {n : ℕ} (a : FnSpace n) : ‖a‖ ^ 2 = ∑ x : MultiSlice n, (a x) ^ 2 := by
  have h := real_inner_self_eq_norm_sq a
  rw [inner_eq_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun x _ => (sq (a x)).symm)

lemma inner_walkE_eq_edge_sum {n : ℕ} (hn : 1 ≤ n) (g : FnSpace n) :
    ⟪g, walkE n g⟫_ℝ
      = (∑ π : EdgeWord n, (WithLp.ofLp g) π.left * (WithLp.ofLp g) π.right)
          / ((neighbors n (balancedWord n hn)).card : ℝ) := by
  classical
  rw [inner_eq_sum]
  have hswap : ∑ x : MultiSlice n, g x * walkE n g x
      = ∑ x : MultiSlice n, walkE n g x * g x :=
    Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  rw [hswap]
  have h := sum_walkOp_mul n hn (WithLp.ofLp g) (WithLp.ofLp g)
  rw [show (fun x : MultiSlice n => walkE n g x * g x)
      = (fun x : MultiSlice n => walkOp n (WithLp.ofLp g) x * (WithLp.ofLp g) x) from rfl]
  rw [h]
  have hcomm : (∑ x : MultiSlice n, ∑ y ∈ neighbors n x,
      (WithLp.ofLp g) y * (WithLp.ofLp g) x)
      = ∑ x : MultiSlice n, ∑ y ∈ neighbors n x,
        (WithLp.ofLp g) x * (WithLp.ofLp g) y :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => mul_comm _ _))
  rw [hcomm, sum_neighbors_eq_sum_edgeWords
    (fun x y : MultiSlice n => (WithLp.ofLp g) x * (WithLp.ofLp g) y)]

/-! ### Orthogonality to low-degree juntas gives vanishing conditional sums -/

/-- The indicator of a coordinate pattern on `K` is a `K`-junta. -/
lemma isJunta_patternIndicator (n : ℕ) (K : Finset (Fin (6 * n))) (α : Fin (6 * n) → Fin 3) :
    IsJunta n K (fun y : MultiSlice n => if ∀ i ∈ K, y.1 i = α i then (1 : ℝ) else 0) := by
  classical
  intro x y hxy
  show (if ∀ i ∈ K, x.1 i = α i then (1 : ℝ) else 0)
    = (if ∀ i ∈ K, y.1 i = α i then (1 : ℝ) else 0)
  by_cases hx : ∀ i ∈ K, x.1 i = α i
  · have hy : ∀ i ∈ K, y.1 i = α i := fun i hi => by rw [← hxy i hi]; exact hx i hi
    rw [ite_eq_left hx, ite_eq_left hy]
  · have hy : ¬ ∀ i ∈ K, y.1 i = α i := by
      intro hcon
      exact hx (fun i hi => by rw [hxy i hi]; exact hcon i hi)
    rw [ite_eq_right hx, ite_eq_right hy]

/-- A vector orthogonal to all juntas on `d` coordinates has vanishing conditional sums over
every pattern on `d` coordinates. -/
lemma sum_pattern_eq_zero {n d : ℕ} {g : FnSpace n} (hg : g ∈ (lowDegE n d)ᗮ)
    (K : Finset (Fin (6 * n))) (hK : K.card ≤ d) (α : Fin (6 * n) → Fin 3) :
    ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n => ∀ i ∈ K, y.1 i = α i),
      (WithLp.ofLp g) y = 0 := by
  classical
  set χ : FnSpace n := WithLp.toLp 2
    (fun y : MultiSlice n => if ∀ i ∈ K, y.1 i = α i then (1 : ℝ) else 0) with hχ
  have hmem : χ ∈ lowDegE n d :=
    juntaE_le_lowDegE n hK (mem_juntaE.mpr (isJunta_patternIndicator n K α))
  have hzero : ⟪χ, g⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hg χ hmem
  rw [inner_eq_sum] at hzero
  rw [← hzero, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : ∀ i ∈ K, y.1 i = α i
  · rw [ite_eq_left hy]
    show (WithLp.ofLp g) y = χ y * (WithLp.ofLp g) y
    rw [hχ]
    show (WithLp.ofLp g) y = (if ∀ i ∈ K, y.1 i = α i then (1 : ℝ) else 0) * (WithLp.ofLp g) y
    rw [ite_eq_left hy, one_mul]
  · rw [ite_eq_right hy]
    show (0 : ℝ) = χ y * (WithLp.ofLp g) y
    rw [hχ]
    show (0 : ℝ) = (if ∀ i ∈ K, y.1 i = α i then (1 : ℝ) else 0) * (WithLp.ofLp g) y
    rw [ite_eq_right hy, zero_mul]

/-! ### The bound on a completely degenerate junta -/

/-- **Section 6's bound on a completely degenerate junta.**  Let `g` be a `J`-junta with
`|J| = k ≥ 2` orthogonal to every `(k-1)`-junta.  If `β ≥ 0` bounds the two-coordinate
contraction of Section 5 on `ε₀`-balanced populations of mass at least `12` (`hcontr`), and the
side conditions `hmass`, `hε` hold, then `|⟪g, T_n g⟫| ≤ β ‖g‖²`. -/
theorem degenJuntaE_walk_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (J : Finset (Fin (6 * n))) (hJ : J.card = k)
    (g : FnSpace n) (hg : g ∈ degenJuntaE n J k)
    (β ε0 : ℝ) (hβ : 0 ≤ β)
    (hcontr : ∀ M : PopMap, isBalancedPop M ε0 → 12 ≤ totalMass M →
        ∀ G : Fin 3 × Fin 3 → ℝ, isDegenerateY M G →
          weightedNormSq (pairWeightX M) (twoCoordContraction M G)
            ≤ β ^ 2 * weightedNormSq (pairWeightY M) G)
    (hmass : 12 + (k - 2) ≤ 6 * n)
    (hε : 5 * (((k - 2 : ℕ) : ℝ)) / (6 * (6 * (n : ℝ) - ((k - 2 : ℕ) : ℝ))) ≤ ε0) :
    |⟪g, walkE n g⟫_ℝ| ≤ β * ‖g‖ ^ 2 := by
  classical
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  set W : Finset (Fin (6 * n)) := (J.erase i₁).erase i₂ with hW
  have h₂W : i₂ ∉ W := Finset.notMem_erase _ _
  have h₁W : i₁ ∉ W := by
    rw [hW]
    intro hcon
    exact (Finset.notMem_erase i₁ J) (Finset.mem_of_mem_erase hcon)
  have hi₂' : i₂ ∈ J.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, hi₂⟩
  have hJW : insert i₁ (insert i₂ W) = J := by
    rw [hW, Finset.insert_erase hi₂', Finset.insert_erase hi₁]
  have hWcard : W.card = k - 2 := by
    rw [hW, Finset.card_erase_of_mem hi₂', Finset.card_erase_of_mem hi₁, hJ]
    omega
  have hgJ : IsJunta n (insert i₁ (insert i₂ W)) (WithLp.ofLp g) := by
    rw [hJW]
    exact mem_juntaE.mp hg.1
  have hgorth : ∀ (K : Finset (Fin (6 * n))) (α : Fin (6 * n) → Fin 3), K.card ≤ W.card + 1 →
      ∑ y ∈ Finset.univ.filter (fun y : MultiSlice n => ∀ i ∈ K, y.1 i = α i),
        (WithLp.ofLp g) y = 0 := by
    intro K α hK
    refine sum_pattern_eq_zero hg.2 K ?_ α
    omega
  have hmassW : 12 + W.card ≤ 6 * n := by rw [hWcard]; exact hmass
  have hεW : 5 * (W.card : ℝ) / (6 * (6 * (n : ℝ) - (W.card : ℝ))) ≤ ε0 := by
    rw [hWcard]; exact hε
  have hbound := edge_pairing_bound W i₁ i₂ h₁W h₂W h12 (by omega) (by omega) hmassW
    (WithLp.ofLp g) (WithLp.ofLp g) hgJ hgJ hgorth β ε0 hβ hcontr hεW
  -- the walk operator is the edge sum divided by the degree
  set deg : ℝ := ((neighbors n (balancedWord n hn)).card : ℝ) with hdeg
  have hdeg0 : 0 ≤ deg := Nat.cast_nonneg _
  have hnormsq : (0 : ℝ) ≤ ‖g‖ ^ 2 := sq_nonneg _
  have hAeq : ∑ π : EdgeWord n, ((WithLp.ofLp g) π.left) ^ 2 = deg * ‖g‖ ^ 2 := by
    rw [sum_edgeWord_left hn (fun x => ((WithLp.ofLp g) x) ^ 2), norm_sq_eq_sum]
  have hBeq : ∑ π : EdgeWord n, ((WithLp.ofLp g) π.right) ^ 2 = deg * ‖g‖ ^ 2 := by
    rw [sum_edgeWord_right hn (fun x => ((WithLp.ofLp g) x) ^ 2), norm_sq_eq_sum]
  have hsqrt : Real.sqrt (deg * ‖g‖ ^ 2) * Real.sqrt (deg * ‖g‖ ^ 2) = deg * ‖g‖ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hedge : |∑ π : EdgeWord n, (WithLp.ofLp g) π.left * (WithLp.ofLp g) π.right|
      ≤ β * (deg * ‖g‖ ^ 2) := by
    rw [hAeq, hBeq] at hbound
    calc |∑ π : EdgeWord n, (WithLp.ofLp g) π.left * (WithLp.ofLp g) π.right|
        ≤ β * Real.sqrt (deg * ‖g‖ ^ 2) * Real.sqrt (deg * ‖g‖ ^ 2) := hbound
      _ = β * (Real.sqrt (deg * ‖g‖ ^ 2) * Real.sqrt (deg * ‖g‖ ^ 2)) := by ring
      _ = β * (deg * ‖g‖ ^ 2) := by rw [hsqrt]
  rw [inner_walkE_eq_edge_sum hn g, abs_div, abs_of_nonneg hdeg0]
  rcases eq_or_lt_of_le hdeg0 with hzero | hpos
  · rw [← hzero]
    simp
    positivity
  · rw [div_le_iff₀ hpos]
    calc |∑ π : EdgeWord n, (WithLp.ofLp g) π.left * (WithLp.ofLp g) π.right|
        ≤ β * (deg * ‖g‖ ^ 2) := hedge
      _ = β * ‖g‖ ^ 2 * deg := by ring

/-! ### The level bound

Combining with the compression lemma `walkE_levelE_bound` gives the conclusion of Section 6:
every level `k ≥ 2` that is small enough relative to `n` is contracted by the Section 5 constant.
The `ε₀` side condition is the notes' `k ≤ δN`. -/

/-- A sufficient condition for the `ε₀` side condition: `5r ≤ 18 n ε₀` with `2r ≤ 6n` implies
`5r / (6(6n - r)) ≤ ε₀`. -/
lemma residual_eps_le (n r : ℕ) (ε0 : ℝ) (hn : 1 ≤ n) (hr : 2 * r ≤ 6 * n)
    (h : 5 * (r : ℝ) ≤ 18 * (n : ℝ) * ε0) :
    5 * (r : ℝ) / (6 * (6 * (n : ℝ) - (r : ℝ))) ≤ ε0 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrR : 2 * (r : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hr
  have hden : 18 * (n : ℝ) ≤ 6 * (6 * (n : ℝ) - (r : ℝ)) := by linarith
  have hdenpos : (0 : ℝ) < 18 * (n : ℝ) := by linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hstep : 5 * (r : ℝ) / (6 * (6 * (n : ℝ) - (r : ℝ))) ≤ 5 * (r : ℝ) / (18 * (n : ℝ)) :=
    div_le_div_of_nonneg_left (by linarith) hdenpos hden
  have hstep2 : 5 * (r : ℝ) / (18 * (n : ℝ)) ≤ ε0 := by
    rw [div_le_iff₀ hdenpos]
    linarith
  linarith

/-- **Section 6's level bound.**  There are `ε₀ > 0` and `0 ≤ β < 1/2` such that for every
`n ≥ 1` and every level `k ≥ 2` with `12 + (k-2) ≤ 6n` and `5(k-2)/(6(6n-(k-2))) ≤ ε₀`, each `h`
in the level-`k` space satisfies `|⟪h, T_n h⟫| ≤ β ‖h‖²`. -/
theorem exists_level_contraction :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧
      ∀ (n k : ℕ), 1 ≤ n → 2 ≤ k → 12 + (k - 2) ≤ 6 * n →
        5 * (((k - 2 : ℕ) : ℝ)) / (6 * (6 * (n : ℝ) - ((k - 2 : ℕ) : ℝ))) ≤ ε0 →
        ∀ h ∈ levelE n k, |⟪h, walkE n h⟫_ℝ| ≤ β * ‖h‖ ^ 2 := by
  obtain ⟨ε0, hε0, β, hβ0, hβ2, hcontr⟩ := twoCoordContraction_norm_le
  refine ⟨ε0, hε0, β, hβ0, hβ2, ?_⟩
  intro n k hn hk hmass hε h hh
  refine walkE_levelE_bound n k hn (by omega) β ?_ h hh
  intro J g hJ hgmem
  exact degenJuntaE_walk_bound hn hk J hJ g hgmem β ε0 hβ0 hcontr hmass hε

end Slice.BKM.Gap
