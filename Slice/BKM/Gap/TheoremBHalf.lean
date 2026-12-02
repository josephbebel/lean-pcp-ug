import Slice.BKM.Gap.Isoperimetry

/-!
# The Section 6 half of Theorem B, in the Euclidean-space language

This file combines the level bound of Section 6 of the notes on the Braverman–Khot–Minzer (BKM)
balanced multislice (see `Slice.BKM.Gap.Basic`)
(`exists_level_contraction`) with the isoperimetric comparison (`dirichlet_ge_of_perp_lowDegE`)
into

`⟪h, T_n h⟫ ≥ -β ‖h‖² - C D(h)`   for `h ⊥ V_{≤1}`,

with `β < 1/2` and `C` both independent of `n` (`walkE_ge_sub_dirichlet`).
`Slice.BKM.Gap.DirichletForm` restates it with the normalized inner product `innerProd` as
`walkOp_ge_sub_dirichlet`; the last section of this file proves the translation lemma
`toLp_mem_orthogonal_lowDegE_one` it needs.

The split is at junta degree `K = ⌊ε₀ n⌋`: below `K` the level bound applies (its side condition,
the notes' `k ≤ δN`, holds there), above `K` the isoperimetric comparison makes the Dirichlet
term pay for the crude bound `T_n ≥ -1/2`.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-! ### `T_n ≥ -1/2` in the Euclidean-space language -/

lemma card_multiSlice_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Fintype.card (MultiSlice n) :=
  Fintype.card_pos_iff.mpr ⟨balancedWord n hn⟩

lemma innerProd_eq_inner_div (n : ℕ) (a b : FnSpace n) :
    innerProd n (WithLp.ofLp a) (WithLp.ofLp b)
      = ⟪a, b⟫_ℝ / (Fintype.card (MultiSlice n) : ℝ) := by
  rw [inner_eq_sum, innerProd, Probability.avg]

lemma walkE_ge_neg_half (n : ℕ) (hn : 1 ≤ n) (v : FnSpace n) :
    -(1 / 2) * ‖v‖ ^ 2 ≤ ⟪v, walkE n v⟫_ℝ := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (MultiSlice n) : ℝ) := by
    exact_mod_cast card_multiSlice_pos n hn
  have hid := triangleIdentity n hn (WithLp.ofLp v)
  have : Nonempty (Triangle n) := by
    have hcardT : 0 < Fintype.card (Triangle n) := triangle_card_pos n hn
    exact Fintype.card_pos_iff.mp hcardT
  have havg : 0 ≤ Probability.avg (fun C : Triangle n =>
      (triangleIncidence n (WithLp.ofLp v) C) ^ 2) :=
    Probability.avg_nonneg (fun C => sq_nonneg _)
  have hnn : 0 ≤ innerProd n (WithLp.ofLp v) (walkOp n (WithLp.ofLp v))
      + (1 / 2) * innerProd n (WithLp.ofLp v) (WithLp.ofLp v) := by
    rw [hid]; linarith [havg]
  have h1 : innerProd n (WithLp.ofLp v) (walkOp n (WithLp.ofLp v))
      = ⟪v, walkE n v⟫_ℝ / (Fintype.card (MultiSlice n) : ℝ) :=
    innerProd_eq_inner_div n v (walkE n v)
  have h2 : innerProd n (WithLp.ofLp v) (WithLp.ofLp v)
      = ‖v‖ ^ 2 / (Fintype.card (MultiSlice n) : ℝ) := by
    rw [innerProd_eq_inner_div n v v, real_inner_self_eq_norm_sq]
  rw [h1, h2] at hnn
  have hmul := mul_nonneg hnn (le_of_lt hcard)
  field_simp at hmul
  linarith [hmul]

/-! ### The transposition average is a contraction -/

lemma inner_transE_le_norm_sq (n : ℕ) (hn : 1 ≤ n) (g : FnSpace n) :
    ⟪g, transE n g⟫_ℝ ≤ ‖g‖ ^ 2 := by
  classical
  have hkey := inner_transE_eq n hn g g
  have hterm : ∀ p : Fin (6 * n) × Fin (6 * n),
      ⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ ≤ ‖g‖ ^ 2 := by
    intro p
    have h1 : |⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ| ≤ ‖g‖ * ‖actE n (Equiv.swap p.1 p.2) g‖ :=
      abs_real_inner_le_norm _ _
    rw [(actE n (Equiv.swap p.1 p.2)).norm_map g] at h1
    have h2 := le_abs_self (⟪g, actE n (Equiv.swap p.1 p.2) g⟫_ℝ)
    nlinarith [h1, h2]
  have hle := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset
    (Fin (6 * n) × Fin (6 * n)))) => hterm p)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hc : (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) = (6 * n : ℝ) ^ 2 := by simp [sq]
  rw [hc, ← hkey] at hle
  have hpos : (0 : ℝ) < ((6 * n : ℝ) ^ 2) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  exact le_of_mul_le_mul_right (by linarith [hle]) hpos

/-! ### Orthogonal splitting along the filtration -/

lemma inner_split_of_invariant (n : ℕ) (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hsymm : R.IsSymmetric) (S : Submodule ℝ (FnSpace n)) [S.HasOrthogonalProjection]
    (hS : ∀ z ∈ S, R z ∈ S) (v : FnSpace n) :
    ⟪v, R v⟫_ℝ = ⟪S.starProjection v, R (S.starProjection v)⟫_ℝ
      + ⟪v - S.starProjection v, R (v - S.starProjection v)⟫_ℝ := by
  set w : FnSpace n := S.starProjection v with hw
  set u : FnSpace n := v - w with hu
  have hwS : w ∈ S := Submodule.coe_mem _
  have huS : u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hvwu : v = w + u := by rw [hu]; abel
  have hRu : R u ∈ Sᗮ := mem_orthogonal_of_symm_invariant n R hsymm S hS u huS
  have hRw : R w ∈ S := hS w hwS
  have e1 : ⟪w, R u⟫_ℝ = 0 := hRu w hwS
  have e2 : ⟪u, R w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact huS (R w) hRw
  calc ⟪v, R v⟫_ℝ = ⟪w + u, R (w + u)⟫_ℝ := by rw [← hvwu]
    _ = ⟪w, R w⟫_ℝ + ⟪w, R u⟫_ℝ + (⟪u, R w⟫_ℝ + ⟪u, R u⟫_ℝ) := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    _ = ⟪w, R w⟫_ℝ + ⟪u, R u⟫_ℝ := by rw [e1, e2]; ring

lemma norm_sq_split (n : ℕ) (S : Submodule ℝ (FnSpace n)) [S.HasOrthogonalProjection]
    (v : FnSpace n) :
    ‖v‖ ^ 2 = ‖S.starProjection v‖ ^ 2 + ‖v - S.starProjection v‖ ^ 2 := by
  set w : FnSpace n := S.starProjection v with hw
  set u : FnSpace n := v - w with hu
  have hwS : w ∈ S := Submodule.coe_mem _
  have huS : u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hvwu : v = w + u := by rw [hu]; abel
  have hwu : ⟪w, u⟫_ℝ = 0 := huS w hwS
  rw [hvwu, norm_add_sq_real, hwu]
  ring

/-! ### The low-degree part -/

/-- If every level `k` with `2 ≤ k ≤ K` satisfies `|⟪z, T_n z⟫| ≤ β ‖z‖²`, then so does every
`w ∈ V_{≤m}` orthogonal to `V_{≤1}`, for `m ≤ K`.  Proved by induction on `m` along the
filtration. -/
theorem walkE_lowDegE_bound (n : ℕ) (hn : 1 ≤ n) (K : ℕ) (β : ℝ)
    (hlev : ∀ k : ℕ, 2 ≤ k → k ≤ K → ∀ z : FnSpace n, z ∈ levelE n k →
      |⟪z, walkE n z⟫_ℝ| ≤ β * ‖z‖ ^ 2) :
    ∀ m : ℕ, m ≤ K → ∀ w : FnSpace n, w ∈ lowDegE n m → w ∈ (lowDegE n 1)ᗮ →
      |⟪w, walkE n w⟫_ℝ| ≤ β * ‖w‖ ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro _ w hw hperp
    have hw1 : w ∈ lowDegE n 1 := lowDegE_mono n (by omega) hw
    have : ⟪w, w⟫_ℝ = 0 := hperp w hw1
    have hw0 : w = 0 := inner_self_eq_zero.mp this
    subst hw0
    simp
  | succ m ih =>
    intro hmK w hw hperp
    by_cases hsmall : m + 1 ≤ 1
    · have hw1 : w ∈ lowDegE n 1 := lowDegE_mono n hsmall hw
      have : ⟪w, w⟫_ℝ = 0 := hperp w hw1
      have hw0 : w = 0 := inner_self_eq_zero.mp this
      subst hw0
      simp
    · set S : Submodule ℝ (FnSpace n) := lowDegE n m with hS
      set a : FnSpace n := S.starProjection w with ha
      set b : FnSpace n := w - a with hb
      have haS : a ∈ S := Submodule.coe_mem _
      have hbS : b ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal w
      have hwab : w = a + b := by rw [hb]; abel
      have haperp : a ∈ (lowDegE n 1)ᗮ := by
        intro x hx
        have hxS : x ∈ S := lowDegE_mono n (by omega) hx
        have h1 : ⟪x, w⟫_ℝ = 0 := hperp x hx
        have h2 : ⟪x, b⟫_ℝ = 0 := hbS x hxS
        rw [hwab, inner_add_right, h2, add_zero] at h1
        exact h1
      have hblev : b ∈ levelE n (m + 1) := by
        refine ⟨?_, hbS⟩
        have : a ∈ lowDegE n (m + 1) := lowDegE_mono n (Nat.le_succ m) haS
        have hbmem : b = w - a := rfl
        rw [hbmem]
        exact (lowDegE n (m + 1)).sub_mem hw this
      have hsplit := inner_split_of_invariant n (walkE n) (walkE_symmetric n hn) S
        (fun z hz => walkE_mem_lowDegE n m z hz) w
      have hnormsplit := norm_sq_split n S w
      have hA := ih (by omega) a haS haperp
      have hB := hlev (m + 1) (by omega) hmK b hblev
      rw [hsplit, hnormsplit]
      calc |⟪a, walkE n a⟫_ℝ + ⟪b, walkE n b⟫_ℝ|
          ≤ |⟪a, walkE n a⟫_ℝ| + |⟪b, walkE n b⟫_ℝ| := abs_add_le _ _
        _ ≤ β * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 := by linarith [hA, hB]
        _ = β * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring

/-! ### The Section 6 half -/

/-- **The Section 6 half of Theorem B**, in the Euclidean-space language.  There are constants
`0 ≤ β < 1/2` and `C > 0` such that for every `n ≥ 2` and every `h ⊥ V_{≤1}`,
`⟪h, T_n h⟫ ≥ -β ‖h‖² - C (‖h‖² - ⟪h, τ̄ h⟫)`.  The split is at junta degree `⌊ε₀ n⌋`: the
Section 6 level bound handles the low part, and the isoperimetric comparison makes the Dirichlet
term pay for `T_n ≥ -1/2` on the high part. -/
theorem walkE_ge_sub_dirichlet :
    ∃ β C : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ h : FnSpace n,
      h ∈ (lowDegE n 1)ᗮ →
      ⟪h, walkE n h⟫_ℝ ≥ -β * ‖h‖ ^ 2 - C * (‖h‖ ^ 2 - ⟪h, transE n h⟫_ℝ) := by
  classical
  obtain ⟨ε0, hε0, β, hβ0, hβ2, hlevbound⟩ := exists_level_contraction
  set ε : ℝ := min ε0 1 with hεdef
  have hεpos : 0 < ε := lt_min hε0 one_pos
  have hεle1 : ε ≤ 1 := min_le_right _ _
  have hεle0 : ε ≤ ε0 := min_le_left _ _
  refine ⟨β, 9 * (1 / 2 - β) / ε, hβ0, hβ2, by positivity, ?_⟩
  intro n hn h hperp
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set K : ℕ := ⌊ε * (n : ℝ)⌋₊ with hKdef
  have hKleR : (K : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
  have hKgeR : ε * (n : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hKn : K ≤ n := by
    have : (K : ℝ) ≤ (n : ℝ) := le_trans hKleR (by nlinarith [hεle1, hnR])
    exact_mod_cast this
  set M : ℕ := max K 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMn : M ≤ n := max_le hKn hn1
  -- the level bound, available up to `M`
  have hlev : ∀ k : ℕ, 2 ≤ k → k ≤ M → ∀ z : FnSpace n, z ∈ levelE n k →
      |⟪z, walkE n z⟫_ℝ| ≤ β * ‖z‖ ^ 2 := by
    intro k hk2 hkM z hz
    have hkK : k ≤ K := by
      rcases max_cases K 1 with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [hMdef, h1] at hkM; exact hkM
      · rw [hMdef, h1] at hkM; omega
    have hkn : k ≤ n := le_trans hkK hKn
    have hmass : 12 + (k - 2) ≤ 6 * n := by omega
    have heps : 5 * (((k - 2 : ℕ) : ℝ)) / (6 * (6 * (n : ℝ) - ((k - 2 : ℕ) : ℝ))) ≤ ε0 := by
      have hrK : ((k - 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k - 2 ≤ K)
      have hr0 : (0 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hrn : ((k - 2 : ℕ) : ℝ) ≤ ε * (n : ℝ) := le_trans hrK hKleR
      have hrle : ((k - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith [hεle1, hr0]
      have hden : (0 : ℝ) < 6 * (6 * (n : ℝ) - ((k - 2 : ℕ) : ℝ)) := by nlinarith [hnR, hrle]
      rw [div_le_iff₀ hden]
      nlinarith [hrn, hr0, hnR, hεle0, hε0.le, hrle]
    exact hlevbound n k hn1 hk2 hmass heps z hz
  -- split at degree `M`
  set S : Submodule ℝ (FnSpace n) := lowDegE n M with hS
  set w : FnSpace n := S.starProjection h with hw
  set u : FnSpace n := h - w with hu
  have hwS : w ∈ S := Submodule.coe_mem _
  have huS : u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal h
  have hhwu : h = w + u := by rw [hu]; abel
  have hwperp : w ∈ (lowDegE n 1)ᗮ := by
    intro x hx
    have hxS : x ∈ S := lowDegE_mono n hM1 hx
    have h1 : ⟪x, h⟫_ℝ = 0 := hperp x hx
    have h2 : ⟪x, u⟫_ℝ = 0 := huS x hxS
    rw [hhwu, inner_add_right, h2, add_zero] at h1
    exact h1
  have hnormsplit : ‖h‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 := norm_sq_split n S h
  have hwalksplit : ⟪h, walkE n h⟫_ℝ = ⟪w, walkE n w⟫_ℝ + ⟪u, walkE n u⟫_ℝ :=
    inner_split_of_invariant n (walkE n) (walkE_symmetric n hn1) S
      (fun z hz => walkE_mem_lowDegE n M z hz) h
  have htranssplit : ⟪h, transE n h⟫_ℝ = ⟪w, transE n w⟫_ℝ + ⟪u, transE n u⟫_ℝ :=
    inner_split_of_invariant n (transE n) (transE_symmetric n) S
      (fun z hz => transE_mem_lowDegE n M z hz) h
  -- the two bounds
  have hlow : |⟪w, walkE n w⟫_ℝ| ≤ β * ‖w‖ ^ 2 :=
    walkE_lowDegE_bound n hn1 M β hlev M (le_refl M) w hwS hwperp
  have hhigh : -(1 / 2) * ‖u‖ ^ 2 ≤ ⟪u, walkE n u⟫_ℝ := walkE_ge_neg_half n hn1 u
  have hDw : 0 ≤ ‖w‖ ^ 2 - ⟪w, transE n w⟫_ℝ := by
    have := inner_transE_le_norm_sq n hn1 w
    linarith
  have hDu := dirichlet_ge_of_perp_lowDegE n hn1 M u huS
  -- the isoperimetric constant is at least `ε/9`
  have hcpos : (0 : ℝ) < ((6 * n : ℝ) ^ 2) := by positivity
  have hMR : ε * (n : ℝ) ≤ (M : ℝ) + 1 := by
    have : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left K 1
    linarith [hKgeR]
  have hcbound : ε / 9 ≤ 2 * ((M : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2) := by
    rw [le_div_iff₀ hcpos]
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    nlinarith [hMR, hεpos.le, hn0]
  have hu2 : (0 : ℝ) ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hukey : (ε / 9) * ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 - ⟪h, transE n h⟫_ℝ := by
    have h1 : (ε / 9) * ‖u‖ ^ 2
        ≤ (2 * ((M : ℝ) + 1) * (2 * (n : ℝ) + 1) / ((6 * n : ℝ) ^ 2)) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcbound hu2
    rw [hnormsplit, htranssplit]
    linarith [hDu, hDw]
  -- assemble
  have habs := abs_le.mp hlow
  have hfinal : ⟪h, walkE n h⟫_ℝ ≥ -β * ‖h‖ ^ 2 - (1 / 2 - β) * ‖u‖ ^ 2 := by
    rw [hwalksplit, hnormsplit]
    linarith [habs.1, hhigh]
  have hcoef : (1 / 2 - β) * ‖u‖ ^ 2
      ≤ (9 * (1 / 2 - β) / ε) * (‖h‖ ^ 2 - ⟪h, transE n h⟫_ℝ) := by
    have hpos : 0 < 1 / 2 - β := by linarith
    have h9 : (0 : ℝ) < 9 / ε := by positivity
    have hstep := mul_le_mul_of_nonneg_left hukey h9.le
    have hid : (9 / ε) * ((ε / 9) * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by
      field_simp
    rw [hid] at hstep
    have hfin := mul_le_mul_of_nonneg_left hstep hpos.le
    have hid2 : (1 / 2 - β) * ((9 / ε) * (‖h‖ ^ 2 - ⟪h, transE n h⟫_ℝ))
        = (9 * (1 / 2 - β) / ε) * (‖h‖ ^ 2 - ⟪h, transE n h⟫_ℝ) := by
      field_simp
    rw [hid2] at hfin
    exact hfin
  linarith [hfinal, hcoef]

/-! ### Translation to the normalized inner product `innerProd` -/

lemma sum_class_eq_zero (n : ℕ) (h : MultiSlice n → ℝ) (havg : Probability.avg h = 0)
    (hperp : ∀ f ∈ degreeOneSpace n, innerProd n h f = 0) (i : Fin (6 * n)) (a : Fin 3) :
    ∑ x ∈ Finset.univ.filter (fun x : MultiSlice n => x.1 i = a), h x = 0 := by
  classical
  have hmem : coordIndicator n i a ∈ degreeOneSpace n :=
    Submodule.subset_span ⟨(i, a), rfl⟩
  have h1 := hperp _ hmem
  rw [innerProd, Probability.avg] at h1
  rw [Probability.avg] at havg
  have hsum1 : ∑ x : MultiSlice n, h x * coordIndicator n i a x = 0 := by
    rcases eq_or_ne (Fintype.card (MultiSlice n) : ℝ) 0 with hc | hc
    · have : ∑ x : MultiSlice n, h x * coordIndicator n i a x
          = (∑ x : MultiSlice n, h x * coordIndicator n i a x) := rfl
      have hzero : Fintype.card (MultiSlice n) = 0 := by exact_mod_cast hc
      have : (Finset.univ : Finset (MultiSlice n)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_univ, hzero]
      rw [this]
      simp
    · field_simp at h1
      linarith [h1]
  have hsum2 : ∑ x : MultiSlice n, h x = 0 := by
    rcases eq_or_ne (Fintype.card (MultiSlice n) : ℝ) 0 with hc | hc
    · have hzero : Fintype.card (MultiSlice n) = 0 := by exact_mod_cast hc
      have : (Finset.univ : Finset (MultiSlice n)) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_univ, hzero]
      rw [this]
      simp
    · field_simp at havg
      linarith [havg]
  have hexp : ∀ x : MultiSlice n,
      h x * coordIndicator n i a x + (1 / 3) * h x
        = (if x.1 i = a then h x else 0) := by
    intro x
    rw [coordIndicator]
    by_cases hx : x.1 i = a
    · rw [ite_eq_left hx, ite_eq_left hx]; ring
    · rw [ite_eq_right hx, ite_eq_right hx]; ring
  have hfin : ∑ x : MultiSlice n, (if x.1 i = a then h x else 0) = 0 := by
    rw [← Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib, hsum1,
      ← Finset.mul_sum, hsum2]
    ring
  rw [Finset.sum_filter]
  exact hfin

/-- A function with mean zero that is `innerProd`-orthogonal to the degree-one space `L₁` is, as a
vector of the Euclidean space, orthogonal to every `1`-junta. -/
theorem toLp_mem_orthogonal_lowDegE_one (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ)
    (havg : Probability.avg h = 0)
    (hperp : ∀ f ∈ degreeOneSpace n, innerProd n h f = 0) :
    (WithLp.toLp 2 h : FnSpace n) ∈ (lowDegE n 1)ᗮ := by
  classical
  have hclass := sum_class_eq_zero n h havg hperp
  have hi0 : (0 : ℕ) < 6 * n := by omega
  intro u hu
  refine Submodule.iSup_induction
    (motive := fun z => ⟪z, (WithLp.toLp 2 h : FnSpace n)⟫_ℝ = 0) _ hu ?_ ?_ ?_
  · intro J w hw
    have hjunta : IsJunta n J.1 (WithLp.ofLp w) := mem_juntaE.mp hw
    obtain ⟨j, hj⟩ : ∃ j : Fin (6 * n), J.1 ⊆ {j} := by
      rcases Finset.eq_empty_or_nonempty J.1 with he | ⟨j, hjmem⟩
      · exact ⟨⟨0, hi0⟩, by rw [he]; exact Finset.empty_subset _⟩
      · refine ⟨j, ?_⟩
        intro l hl
        have := Finset.card_le_one.mp J.2 l hl j hjmem
        simp [this]
    have hjunta' : IsJunta n {j} (WithLp.ofLp w) := hjunta.mono hj
    rw [inner_eq_sum]
    have hgroup := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (MultiSlice n))) (t := (Finset.univ : Finset (Fin 3)))
      (g := fun x : MultiSlice n => x.1 j)
      (f := fun x : MultiSlice n => (WithLp.ofLp w) x * (WithLp.toLp 2 h : FnSpace n) x)
      (fun x _ => Finset.mem_univ _)
    rw [← hgroup]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rcases Finset.eq_empty_or_nonempty
      ((Finset.univ : Finset (MultiSlice n)).filter (fun x => x.1 j = a)) with he | ⟨x₀, hx₀⟩
    · rw [he]
      simp
    · have hconst : ∀ x ∈ (Finset.univ : Finset (MultiSlice n)).filter (fun x => x.1 j = a),
          (WithLp.ofLp w) x * (WithLp.toLp 2 h : FnSpace n) x
            = (WithLp.ofLp w) x₀ * h x := by
        intro x hx
        have hxa : x.1 j = a := (Finset.mem_filter.mp hx).2
        have hx0a : x₀.1 j = a := (Finset.mem_filter.mp hx₀).2
        have : (WithLp.ofLp w) x = (WithLp.ofLp w) x₀ := by
          refine hjunta' x x₀ (fun l hl => ?_)
          rw [Finset.mem_singleton] at hl
          subst hl
          rw [hxa, hx0a]
        rw [this]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
      have := hclass j a
      rw [Finset.sum_filter] at this ⊢
      rw [this, mul_zero]
  · simp
  · intro a b ha hb
    rw [inner_add_left, ha, hb]
    ring

end Slice.BKM.Gap
