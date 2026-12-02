import UniqueGames.RichGames.Section4.RestrictionTail

/-!
# Rich Games analytic lemmas from two-to-one fourth moments

The large-dimension argument uses Lemma 4.12 to pass to the truncated function,
Lemmas 4.10 and 4.11 to control its influential restrictions, and the degree bound
on total influence. Joining this with the bounded-dimension argument gives
Lemmas 3.1 and 3.2 whenever the two-to-one fourth-moment estimate applies to the
conditioned influence. The finite-range versions use the verified permutation bounds.
-/

namespace UniqueGames.RichGames

open Finset Slice.SymmetricGroup
open scoped BigOperators

noncomputable section

/-- The large-dimension argument for Lemma 3.1 from the two-to-one fourth-moment estimate.
The Fourier-tail bound is chosen before the degree cutoff, as in Remark 3.3. -/
theorem badRestrictionFraction_largeRegime_of_fourthMomentBound (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ < n → TwoToOneFourthMomentBound (n - 1) (2 * d) →
        ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  classical
  obtain ⟨K, hK, γ, hγ, h412⟩ :=
    restrictInfluence_le_truncate_offBad m hm (δ / 4) (ζ / 2) (by positivity) (by positivity)
  refine ⟨γ, hγ, ?_⟩
  intro d
  obtain ⟨C₁, hC₁, h411⟩ := sum_influence_truncLowDegree_pow_le m hm K d
  obtain ⟨C₂, C₃, hC₂, hC₃, h410⟩ := badFraction_truncLowDegree_le_of_fourthMomentBound m hm K hK d
  set δ' : ℝ := δ / 4 with hδ'def
  have hδ' : 0 < δ' := by rw [hδ'def]; positivity
  set B : ℝ := C₂ / δ' ^ 4 with hBdef
  have hB : 0 < B := by rw [hBdef]; positivity
  obtain ⟨Q, hQ, hVbound⟩ := truncLowDegree_fourth_moment_le m hm d
  let E : ℝ := 4 * C₃ * Q ^ 2 / (δ' ^ 4 * ζ)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt E
  set ε : ℝ := ζ / (8 * B) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨N₂, h411'⟩ := h411 ε hε
  set τ : ℝ := min 1 (ζ / (8 * B * C₁ * ((d : ℝ) + 1))) with hτdef
  have hτ : 0 < τ := by
    rw [hτdef, lt_min_iff]
    exact ⟨one_pos, by positivity⟩
  have hτ1 : τ ≤ 1 := by rw [hτdef]; exact min_le_left _ _
  have hτ2 : τ ≤ ζ / (8 * B * C₁ * ((d : ℝ) + 1)) := by rw [hτdef]; exact min_le_right _ _
  refine ⟨τ, hτ, max (max (4 * d) N₂) N₃, ?_⟩
  intro n hn hsize f hf hγf
  have hn1 : 4 * d ≤ n - 1 := by
    have h4 : 4 * d < n := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    omega
  have hn2 : N₂ < n := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- **Lemma 4.12**, applied to the splitting `f = f^{≤d} + f^{>d}`
  have hdec : ∀ z, f z = lowDegreePartReal d f z + (f z - lowDegreePartReal d f z) :=
    fun z => by ring
  have hv : Probability.avg (fun z : LongCodePoint m (2 * n) =>
      (f z - lowDegreePartReal d f z) ^ 2) ≤ γ := by
    rw [avg_sq_sub_lowDegreePartReal]
    exact hγf
  have h412' := h412 n f (lowDegreePartReal d f)
    (fun z => f z - lowDegreePartReal d f z) hf hdec hv
  rw [← truncLowDegree_eq m n K d f] at h412'
  -- **Lemmas 4.10 and 4.11**
  have h410' := h410 n hn1 hsize δ' τ hδ' f
  have h411'' := h411' n hn2 τ f hf
  let V : ℝ := Probability.avg (fun z : LongCodePoint m (2 * n) =>
    (truncLowDegree m n K d f z) ^ 4)
  have hVle : V ≤ Q := by
    dsimp [V]
    exact hVbound n K f hf
  have hVnonneg : 0 ≤ V := by
    dsimp [V]
    exact Probability.avg_nonneg (fun z => by positivity)
  have hVsq : V ^ 2 ≤ Q ^ 2 := by
    exact (sq_le_sq₀ hVnonneg hQ).2 hVle
  have hn3real : (N₃ : ℝ) < (n : ℝ) := by exact_mod_cast hn3
  have hEn : E < (n : ℝ) + 1 := by
    exact lt_trans hN₃ (by nlinarith [hn3real])
  have hEeq : E = (4 * (C₃ * Q ^ 2 / δ' ^ 4)) / ζ := by
    dsimp [E]
    field_simp [show δ' ≠ 0 by positivity, show ζ ≠ 0 by positivity]
  have hAineq : 4 * (C₃ * Q ^ 2 / δ' ^ 4) < ((n : ℝ) + 1) * ζ := by
    have hEn' := hEn
    rw [hEeq] at hEn'
    exact (div_lt_iff₀ hζ).1 hEn'
  have herror : C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * V ^ 2 ≤ ζ / 4 := by
    have hpart : C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * V ^ 2 ≤
        C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * Q ^ 2 := by
      exact mul_le_mul_of_nonneg_left hVsq (by positivity)
    have hQerror : C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * Q ^ 2 ≤ ζ / 4 := by
      calc
        C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * Q ^ 2 =
            (C₃ * Q ^ 2 / δ' ^ 4) / ((n : ℝ) + 1) := by
              field_simp [show δ' ≠ 0 by positivity,
                show (n : ℝ) + 1 ≠ 0 by positivity]
        _ ≤ ζ / 4 := by
          apply (div_le_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).2
          nlinarith [hAineq]
    exact hpart.trans hQerror
  -- `∑_{i : I_i^{≤d}[f] ≤ τ} I_i^{≤d}[f]⁴ ≤ τ³ · d`
  have hlownn : ∀ i : Fin (2 * n), 0 ≤ longCodeLowDegreeInfluence d f i := by
    intro i
    exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _
  have hlowsum : (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
        longCodeLowDegreeInfluence d f i ≤ τ), longCodeLowDegreeInfluence d f i ^ 4)
      ≤ τ ^ 3 * (d : ℝ) := by
    have hpt : ∀ i ∈ univ.filter (fun i : Fin (2 * n) =>
        longCodeLowDegreeInfluence d f i ≤ τ),
        longCodeLowDegreeInfluence d f i ^ 4 ≤ τ ^ 3 * longCodeLowDegreeInfluence d f i := by
      intro i hi
      have hle := (Finset.mem_filter.1 hi).2
      have hnn := hlownn i
      have h3 : longCodeLowDegreeInfluence d f i ^ 3 ≤ τ ^ 3 := by gcongr
      nlinarith [h3, hnn]
    calc (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
            longCodeLowDegreeInfluence d f i ≤ τ), longCodeLowDegreeInfluence d f i ^ 4)
        ≤ ∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
            longCodeLowDegreeInfluence d f i ≤ τ),
              τ ^ 3 * longCodeLowDegreeInfluence d f i := Finset.sum_le_sum hpt
      _ ≤ ∑ i : Fin (2 * n), τ ^ 3 * longCodeLowDegreeInfluence d f i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
          have := hlownn i
          positivity
      _ = τ ^ 3 * ∑ i : Fin (2 * n), longCodeLowDegreeInfluence d f i := by rw [Finset.mul_sum]
      _ ≤ τ ^ 3 * (d : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (sum_lowDegreeInfluence_le (m := m) d f hf) (by positivity)
  -- the two error budgets add up to `ζ`
  have hbudget : B * (C₁ * (τ ^ 3 * (d : ℝ)) + ε) ≤ ζ / 4 := by
    have hεval : B * ε = ζ / 8 := by
      rw [hεdef]
      field_simp
    have hτ3 : τ ^ 3 ≤ τ := by
      simpa using (pow_le_pow_of_le_one hτ.le hτ1 (by omega : 1 ≤ 3))
    have hkey : B * (C₁ * (τ ^ 3 * (d : ℝ))) ≤ ζ / 8 := by
      have hstep : B * C₁ * τ * (d : ℝ) ≤ ζ / 8 := by
        have h1 : τ * (8 * B * C₁ * ((d : ℝ) + 1)) ≤ ζ := by
          rw [hτdef]
          have : min 1 (ζ / (8 * B * C₁ * ((d : ℝ) + 1)))
              ≤ ζ / (8 * B * C₁ * ((d : ℝ) + 1)) := min_le_right _ _
          have hpos : (0 : ℝ) < 8 * B * C₁ * ((d : ℝ) + 1) := by positivity
          calc min 1 (ζ / (8 * B * C₁ * ((d : ℝ) + 1))) *
                (8 * B * C₁ * ((d : ℝ) + 1))
              ≤ (ζ / (8 * B * C₁ * ((d : ℝ) + 1))) *
                (8 * B * C₁ * ((d : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right this hpos.le
            _ = ζ := by field_simp
        have hdle : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdle
          (show 0 ≤ 8 * B * C₁ * τ by positivity)
        have hstep' : 8 * (B * C₁ * τ * (d : ℝ)) ≤ ζ := by
          calc
            8 * (B * C₁ * τ * (d : ℝ)) ≤
                8 * B * C₁ * τ * ((d : ℝ) + 1) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
            _ = τ * (8 * B * C₁ * ((d : ℝ) + 1)) := by ring
            _ ≤ ζ := h1
        apply (le_div_iff₀ (show (0 : ℝ) < 8 by norm_num)).2
        calc
          B * C₁ * τ * (d : ℝ) * 8 =
              8 * (B * C₁ * τ * (d : ℝ)) := by ring
          _ ≤ ζ := hstep'
      have hmul : B * C₁ * (d : ℝ) * τ ^ 3 ≤ B * C₁ * (d : ℝ) * τ := by
        exact mul_le_mul_of_nonneg_left hτ3 (by positivity)
      calc
        B * (C₁ * (τ ^ 3 * (d : ℝ))) =
            B * C₁ * (d : ℝ) * τ ^ 3 := by ring
        _ ≤ B * C₁ * (d : ℝ) * τ := hmul
        _ = B * C₁ * τ * (d : ℝ) := by ring
        _ ≤ ζ / 8 := hstep
    calc
      B * (C₁ * (τ ^ 3 * (d : ℝ)) + ε) =
          B * (C₁ * (τ ^ 3 * (d : ℝ))) + B * ε := by ring
      _ ≤ ζ / 8 + ζ / 8 := add_le_add hkey (le_of_eq hεval)
      _ = ζ / 4 := by ring
  -- the bad set splits
  set Bad412 : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter (fun π => ¬ ∀ j : Fin n, longCodeInfluence (restrict f π) j
      ≤ 3 * longCodeInfluence (restrict (truncLowDegree m n K d f) π) j + δ') with hBad412def
  set Bad410 : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter (fun π => ∃ j : Fin n,
      δ' ≤ longCodeInfluence (restrict (truncLowDegree m n K d f) π) j ∧
        ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ) with hBad410def
  have hincl : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ)
      ⊆ Bad412 ∪ Bad410 := by
    intro π hπ
    obtain ⟨j, hj, hcl⟩ := (Finset.mem_filter.1 hπ).2
    rw [Finset.mem_union, hBad412def, hBad410def, Finset.mem_filter, Finset.mem_filter]
    by_cases hgood : ∀ j : Fin n, longCodeInfluence (restrict f π) j
        ≤ 3 * longCodeInfluence (restrict (truncLowDegree m n K d f) π) j + δ'
    · refine Or.inr ⟨Finset.mem_univ _, ⟨j, ?_, hcl⟩⟩
      have := hgood j
      rw [hδ'def] at this ⊢
      linarith
    · exact Or.inl ⟨Finset.mem_univ _, hgood⟩
  have hcard : ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
      ≤ (Bad412.card : ℝ) + (Bad410.card : ℝ) := by
    have h1 := Finset.card_le_card hincl
    have h2 := Finset.card_union_le Bad412 Bad410
    have : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card
        ≤ Bad412.card + Bad410.card := le_trans h1 h2
    exact_mod_cast this
  -- assemble
  have hA : (Bad412.card : ℝ) / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ / 2 :=
    h412'
  have hC : (Bad410.card : ℝ) / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ / 2 := by
    have h410V := h410'
    change (Bad410.card : ℝ) / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤
      C₂ / δ' ^ 4 * (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
        longCodeLowDegreeInfluence d f i ≤ τ),
        longCodeInfluence (truncLowDegree m n K d f) i ^ 4) +
        C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * V ^ 2 at h410V
    rw [hBdef.symm] at h410V
    refine h410V.trans ?_
    have hstep : (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
          longCodeLowDegreeInfluence d f i ≤ τ),
        longCodeInfluence (truncLowDegree m n K d f) i ^ 4)
        ≤ C₁ * (τ ^ 3 * (d : ℝ)) + ε := by
      refine h411''.trans ?_
      exact add_le_add_left (mul_le_mul_of_nonneg_left hlowsum hC₁.le) ε
    calc
      B * (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
          longCodeLowDegreeInfluence d f i ≤ τ),
          longCodeInfluence (truncLowDegree m n K d f) i ^ 4) +
          C₃ / (δ' ^ 4 * ((n : ℝ) + 1)) * V ^ 2 ≤
        B * (C₁ * (τ ^ 3 * (d : ℝ)) + ε) + ζ / 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hstep hB.le) herror
      _ ≤ ζ / 4 + ζ / 4 := add_le_add hbudget (le_refl _)
      _ = ζ / 2 := by ring
  rw [badRestrictionFraction, div_le_iff₀ hS]
  have hA' : (Bad412.card : ℝ) ≤ ζ / 2 * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    rw [div_le_iff₀ hS] at hA; exact hA
  have hC' : (Bad410.card : ℝ) ≤ ζ / 2 * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    rw [div_le_iff₀ hS] at hC; exact hC
  calc
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
        ≤ (Bad412.card : ℝ) + (Bad410.card : ℝ) := hcard
    _ ≤ ζ / 2 * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) +
        ζ / 2 * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) :=
      add_le_add hA' hC'
    _ = ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by ring

/-- Lemma 3.1 from the two-to-one fourth-moment estimate, with the low-dimensional cases included. -/
theorem mainAnalyticLemma_of_fourthMomentBound (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, TwoToOneFourthMomentBound (n - 1) (2 * d) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  obtain ⟨γ₁, hγ₁, hlarge⟩ := badRestrictionFraction_largeRegime_of_fourthMomentBound m hm δ ζ hδ hζ
  obtain ⟨γ₂, hγ₂, hsmall⟩ := badRestriction_smallRegime m hm δ ζ hδ hζ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro d
  obtain ⟨τ₁, hτ₁, N₀, hL⟩ := hlarge d
  obtain ⟨τ₂, hτ₂, hS⟩ := hsmall N₀
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro n hsize f hf htail
  rcases le_or_gt n N₀ with hn | hn
  · refine (badRestrictionFraction_mono n d δ (min_le_right τ₁ τ₂) f).trans ?_
    exact hS n hn d f hf (htail.trans (min_le_right _ _))
  · refine (badRestrictionFraction_mono n d δ (min_le_left τ₁ τ₂) f).trans ?_
    exact hL n hn hsize f hf (htail.trans (min_le_left _ _))

/-- Lemma 3.2 in the same range. If every input coordinate has low degree-`d` influence,
the extra restriction on preimages in Lemma 3.1 is automatic. -/
theorem mainAnalyticLemma_noInfluential_of_fourthMomentBound (m : ℕ) [NeZero m]
    (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, TwoToOneFourthMomentBound (n - 1) (2 * d) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        (∀ i, longCodeLowDegreeInfluence d f i ≤ τ) →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  obtain ⟨γ, hγ, hmain⟩ := mainAnalyticLemma_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d => ?_⟩
  obtain ⟨τ, hτ, hbound⟩ := hmain d
  refine ⟨τ, hτ, fun n hsize f hf htail hinf => ?_⟩
  exact (noInfluentialFraction_le_badRestrictionFraction n d δ τ f hinf).trans
    (hbound n hsize f hf htail)

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem badRestrictionFraction_largeRegime_of_small_degree_or_dimension (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ < n → (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) →
        ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  obtain ⟨γ, hγ, h⟩ := badRestrictionFraction_largeRegime_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d => ?_⟩
  obtain ⟨τ, hτ, N, h⟩ := h d
  exact ⟨τ, hτ, N, fun n hn hsize => h n hn (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem mainAnalyticLemma_of_small_degree_or_dimension (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  obtain ⟨γ, hγ, h⟩ := mainAnalyticLemma_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d => ?_⟩
  obtain ⟨τ, hτ, h⟩ := h d
  exact ⟨τ, hτ, fun n hsize => h n (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem mainAnalyticLemma_noInfluential_of_small_degree_or_dimension (m : ℕ) [NeZero m]
    (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        (∀ i, longCodeLowDegreeInfluence d f i ≤ τ) →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  obtain ⟨γ, hγ, h⟩ := mainAnalyticLemma_noInfluential_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d => ?_⟩
  obtain ⟨τ, hτ, h⟩ := h d
  exact ⟨τ, hτ, fun n hsize => h n (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

end

end UniqueGames.RichGames
