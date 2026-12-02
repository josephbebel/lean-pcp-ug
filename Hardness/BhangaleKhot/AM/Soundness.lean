import Hardness.BhangaleKhot.AM.Invariance
import Hardness.BhangaleKhot.AM.Value
import Hardness.BhangaleKhot.AM.Decoding

/-!
# Bhangale–Khot Lemma 6.2 (Austrin–Mossel soundness)

`amSoundness_holds : 0 < ε → ε ≤ 1 → PairwiseIndependent.AMSoundness P D ε`: the soundness
Lemma 6.2 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half*, which is the soundness
argument of Austrin–Mossel, *Approximation Resistant Predicates from Pairwise Independence*.  The
file ends with the unconditional Theorem 1.5 (`theorem_1_5`).

Proof (following Austrin–Mossel, with the decoding done by averaging over neighbours):

* `value = ∑ᵤ marg(u) ∑_{t ∈ P⁻¹(1)} E_{ν^L} ∏ⱼ g_{u,tⱼ}(z_{·j})` (`value_eq_sum_prod`), where
  `g_{u,a}` averages the neighbours' indicator tables `[f(v, x ∘ π_e) = a]`;
* a left vertex is *bad* if some `g_{u,a}` has a low-degree influence above `τ`;
  for good `u` the invariance step (`am_invariance`) and folding (`gFun_mean_le`) give
  `E ∏ g ≤ q^{-k} + η/(2|P⁻¹(1)|)`;
* bad vertices are decoded (`exists_labeling_of_lists`): by convexity and permutation invariance
  of influences, edges of weight at least `τ/2` (relative to `marg(u)`) at a bad `u` have the
  influential coordinate `π_e⁻¹(ℓ(u))` in the list of `v_e`, and lists have size
  `≤ q·k·⌊2d/τ⌋ + 1 = M`.  So the bad mass is at most `2Mδ/τ ≤ η/2`.

The label sizes `L = 0, 1` are degenerate: for `L = 1` every labeling has value `1 > δ`; for
`L = 0` a folded table exists only when `q = 1`, where the bound is trivial.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open Probability Hardness.BhangaleKhot Probability Hardness.BhangaleKhot.PairwiseIndependent Probability Probability Probability
open Invariance.Mossel

/-! ## Influence counting -/

section Influence

variable {N m : ℕ}

theorem lowDegreeInfluence_nonneg (Q : MultilinearCoefficientModel N m) (d : ℕ) (l : Fin N) :
    0 ≤ Q.lowDegreeInfluence d l :=
  Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact Q.coeffSq_nonneg σ
    · exact le_rfl

theorem lowDegreeInfluence_le_variance (Q : MultilinearCoefficientModel N m) (d : ℕ) (l : Fin N) :
    Q.lowDegreeInfluence d l ≤ Q.variance := by
  unfold Invariance.Mossel.MultilinearCoefficientModel.lowDegreeInfluence MultilinearCoefficientModel.variance
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h1 : Q.degree σ ≤ d ∧ σ l ≠ 0
  · rw [if_pos h1]
    have hσ : σ ≠ zeroMultiIndex N m := by
      intro h; apply h1.2; rw [h]; rfl
    rw [if_neg hσ]
  · rw [if_neg h1]
    split_ifs
    · exact le_rfl
    · exact Q.coeffSq_nonneg σ

/-- At most `d/θ` coordinates have low-degree influence above `θ` (when `Var ≤ 1`). -/
theorem card_large_influence_le (Q : MultilinearCoefficientModel N m) (hvar : Q.variance ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    (Finset.univ.filter fun l => θ < Q.lowDegreeInfluence d l).card ≤ ⌊(d : ℝ) / θ⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hθ]
  have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter fun l => θ < Q.lowDegreeInfluence d l)
    (fun l => Q.lowDegreeInfluence d l) θ (fun l hl => (Finset.mem_filter.1 hl).2.le)
  rw [nsmul_eq_mul] at h1
  have h2 : (∑ l ∈ Finset.univ.filter fun l => θ < Q.lowDegreeInfluence d l,
      Q.lowDegreeInfluence d l) ≤ ∑ l, Q.lowDegreeInfluence d l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => lowDegreeInfluence_nonneg Q d l
  have h3 := Q.sum_lowDegreeInfluence_le_degree_mul_variance d
  have h4 : (d : ℝ) * Q.variance ≤ d :=
    mul_le_of_le_one_right (Nat.cast_nonneg d) hvar
  linarith

/-- Markov step: if a sub-probability average of `[0,1]`-values exceeds `τ`, a mass greater
than `τ/2` of the values exceeds `τ/2`. -/
theorem markov_step {ι : Type*} (s : Finset ι) (c X : ι → ℝ) (hc0 : ∀ e ∈ s, 0 ≤ c e)
    (hc1 : ∑ e ∈ s, c e ≤ 1) (hX1 : ∀ e ∈ s, X e ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (h : τ < ∑ e ∈ s, c e * X e) :
    τ / 2 < ∑ e ∈ s, c e * (if τ / 2 < X e then 1 else 0) := by
  have hle : ∑ e ∈ s, c e * X e ≤
      ∑ e ∈ s, c e * (if τ / 2 < X e then 1 else 0) + (τ / 2) * ∑ e ∈ s, c e := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have := hc0 e he
    split_ifs with hX
    · nlinarith [hX1 e he]
    · push_neg at hX; nlinarith
  have : (τ / 2) * ∑ e ∈ s, c e ≤ τ / 2 := by
    have := mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ τ / 2); linarith
  linarith

end Influence

/-! ## Influence of the averaged table -/

section Averaged

variable {q : ℕ} [NeZero q] {A B Ed : Type*} {n : ℕ} (G : UGInstance A B Ed (n + 1 + 1))
variable {m : ℕ}

theorem finCoeff_zero_fun (P0 : FiniteProbabilityMass (Fin q)) (b : Fin (m + 1) → Fin q → ℝ)
    {N : ℕ} (σ : MultiIndex N m) : finCoeff P0 b (fun _ : Fin N → Fin q => (0 : ℝ)) σ = 0 := by
  unfold finCoeff; simp

/-- Each low-degree influence of the neighbour-averaged table `g_{u,a}` at coordinate `l` is at
most the `condEdge`-weighted sum, over the edges `e` at `u`, of the influence of the coordinate
`(perm e)⁻¹ l` in the table `[f(v_e, ·) = a]` (convexity and permutation invariance). -/
theorem influence_gFun_le (f : B → (Fin (n + 1 + 1) → Fin q) → Fin q) (u : A) (a : Fin q)
    (P0 : FiniteProbabilityMass (Fin q)) (b : Fin (m + 1) → Fin q → ℝ) (d : ℕ)
    (l : Fin (n + 1 + 1)) :
    (finModel P0 b (gFun G f u a)).lowDegreeInfluence d l
      ≤ ∑ e ∈ G.game.edges, condEdge G u e *
          (finModel P0 b (indFun f (G.game.right e) a)).lowDegreeInfluence d ((G.perm e).symm l) := by
  by_cases hu : leftMass G.game u = 0
  · have hz : gFun G f u a = fun _ => 0 := by
      funext x; unfold gFun; simp [condEdge_eq_zero_of_leftMass G u hu]
    have hRHS : ∑ e ∈ G.game.edges, condEdge G u e *
        (finModel P0 b (indFun f (G.game.right e) a)).lowDegreeInfluence d ((G.perm e).symm l)
          = 0 := by
      simp [condEdge_eq_zero_of_leftMass G u hu]
    rw [hRHS, hz]
    unfold Invariance.Mossel.MultilinearCoefficientModel.lowDegreeInfluence MultilinearCoefficientModel.coeffSq
    simp [finCoeff_zero_fun]
  · have hconv := lowDegreeInfluence_le_convex G.game.edges (condEdge G u)
      (fun e he => condEdge_nonneg G u e he) (sum_condEdge G u hu)
      (finModel P0 b (gFun G f u a))
      (fun e => finModel P0 b (fun x => indFun f (G.game.right e) a (fun i => x (G.perm e i))))
      (fun σ => by
        simp only [finModel_coeff]
        exact finCoeff_sum P0 b G.game.edges (condEdge G u)
          (fun e x => indFun f (G.game.right e) a (fun i => x (G.perm e i))) σ)
      d l
    refine hconv.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
    rw [lowDegreeInfluence_finModel_comp_perm]

end Averaged

/-! ## Degenerate label sets -/

section Degenerate

variable {q : ℕ} [NeZero q] {k : ℕ} {P : (Fin k → Fin q) → Bool}
variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

theorem value_le_one [Fintype A] (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (f : B → (Fin L → Fin q) → Fin q) : value G D ε f ≤ 1 := by
  unfold value
  calc ∑ u, leftMass G.game u * ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
        tupleWeight G k u e * innerValue G D ε f e
      ≤ ∑ u, leftMass G.game u * 1 := Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (contribution_le_one G D h0 h1 f u) (leftMass_nonneg _ _)
    _ = 1 := by simp [sum_leftMass G]

omit [NeZero q] in
theorem one_le_card_P (D : PairwiseDist k q P) :
    1 ≤ ((Finset.univ.filter fun t => P t = true).card : ℝ) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, D.weight t ≠ 0 := by
    by_contra h; push_neg at h
    have := D.total; simp [h] at this
  have hmem : t ∈ Finset.univ.filter fun t => P t = true := by simp [D.supp t ht]
  exact_mod_cast Finset.card_pos.2 ⟨t, hmem⟩

theorem edges_nonempty : G.game.edges.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := G.game.weight_total
  simp [h] at this

end Degenerate

/-! ## The soundness theorem -/

variable {q : ℕ} [NeZero q] {k : ℕ} {P : (Fin k → Fin q) → Bool}

/-- **Bhangale–Khot Lemma 6.2 (Austrin–Mossel soundness)**, for every noise rate `0 < ε ≤ 1`. -/
theorem amSoundness_holds (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    AMSoundness P D ε := by
  classical
  intro η hη
  obtain ⟨c, C, K, hc, hC, hK, Hinv⟩ := am_invariance D hε0 hε1
  set γ := amGamma k q ε with hγ
  have hγ0 : 0 < γ := amGamma_pos hε0
  set Nc : ℝ := ((Finset.univ.filter fun t => P t = true).card : ℝ) with hNc
  have hN0 : 0 ≤ Nc := Nat.cast_nonneg _
  set a := c * γ / K with ha_def
  have ha : 0 < a := by positivity
  set B0 : ℝ := (Nc + 1) * (((k : ℝ) + 1) ^ k * C) with hB0_def
  have hB0 : 0 < B0 := by positivity
  set x := η / (2 * B0) with hx_def
  have hx : 0 < x := by positivity
  set τ : ℝ := min (1 / 4) (x ^ (1 / a)) with hτ_def
  have hτ0 : 0 < τ := lt_min (by norm_num) (Real.rpow_pos_of_pos hx _)
  have hτ1 : τ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hτa : τ ^ a ≤ x := by
    calc τ ^ a ≤ (x ^ (1 / a)) ^ a :=
          Real.rpow_le_rpow hτ0.le (min_le_right _ _) ha.le
      _ = x := by
          rw [← Real.rpow_mul hx.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  have hErr : Nc * (((k : ℝ) + 1) ^ k * C * τ ^ a) ≤ η / 2 := by
    have hpos : 0 ≤ ((k : ℝ) + 1) ^ k * C := by positivity
    calc Nc * (((k : ℝ) + 1) ^ k * C * τ ^ a)
        ≤ (Nc + 1) * (((k : ℝ) + 1) ^ k * C * x) := by
          apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left hτa hpos
      _ = B0 * x := by rw [hB0_def]; ring
      _ = η / 2 := by rw [hx_def]; field_simp
  set d := smoothedTruncationPowerDegree c K τ with hd
  set M : ℕ := q * k * ⌊(d : ℝ) / (τ / 2)⌋₊ + 1 with hM_def
  have hMpos : 0 < M := Nat.succ_pos _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  set δ : ℝ := min (1 / 2) (η * τ / (4 * M)) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ0, ?_⟩
  intro A B Ed _ L G hval f hf
  rcases L with _ | _ | n
  · -- `L = 0`: a folded table exists only for `q = 1`
    by_cases hq1 : q = 1
    · subst hq1
      have h1 := value_le_one G D hε0.le hε1 f
      have h2 := one_le_card_P D
      simp only [Nat.cast_one, one_pow, div_one]
      linarith
    · exfalso
      obtain ⟨e, -⟩ := edges_nonempty G
      have hfe := hf (G.game.right e) (fun i => i.elim0) 1
      have hx : (fun i : Fin 0 => ((fun i : Fin 0 => (i.elim0 : Fin q)) i + 1)) =
          fun i : Fin 0 => (i.elim0 : Fin q) := funext fun i => i.elim0
      rw [hx] at hfe
      have h10 : (1 : Fin q) = 0 := by
        have := congrArg (fun y => y - f (G.game.right e) fun i => i.elim0) hfe
        simpa using this.symm
      exact hq1 (Fin.one_eq_zero_iff.1 h10)
  · -- `L = 1`: every labelling has value one
    exfalso
    let σ : G.Labeling := ⟨fun _ => 0, fun _ => 0⟩
    have h1 : G.val σ = 1 := by
      apply UniqueGames.DKKMS.WeightedGame.value_eq_one_of_forall
      intro e _
      rw [G.satisfies_iff]
      exact Subsingleton.elim (α := Fin 1) _ _
    have := hval σ
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  · -- the main case `L = n + 2`
    let P0 : Fin k → FiniteProbabilityMass (Fin q) := fun j => amMarg D hε0 hε1 j
    let bs : (j : Fin k) → Fin (Fintype.card (Fin q) - 1 + 1) → Fin q → ℝ :=
      fun j => (amEns D hε0 hε1 j).ensemble.basis
    let InfG : A → Fin q → Fin k → Fin (n + 1 + 1) → ℝ := fun u a j l =>
      (finModel (P0 j) (bs j) (gFun G f u a)).lowDegreeInfluence d l
    let InfF : B → Fin q → Fin k → Fin (n + 1 + 1) → ℝ := fun v a j l =>
      (finModel (P0 j) (bs j) (indFun f v a)).lowDegreeInfluence d l
    let bad : A → Prop := fun u => ∃ p : Fin q × Fin k × Fin (n + 1 + 1),
      τ < InfG u p.1 p.2.1 p.2.2
    let lab : A → Fin (n + 1 + 1) := fun u =>
      if h : bad u then (Classical.choose h).2.2 else 0
    let S : B → Finset (Fin (n + 1 + 1)) := fun v =>
      Finset.univ.filter fun l => ∃ p : Fin q × Fin k, τ / 2 < InfF v p.1 p.2 l
    have hvarF : ∀ v a j, (finModel (P0 j) (bs j) (indFun f v a)).variance ≤ 1 :=
      fun v a j => variance_finModel_le_one (amEns D hε0 hε1 j) (n + 1) (indFun f v a)
        (indFun_mem_Icc f v a)
    -- list sizes
    have hS : ∀ v, (S v).card ≤ M := by
      intro v
      have hsub : S v ⊆ (Finset.univ : Finset (Fin q × Fin k)).biUnion fun p =>
          Finset.univ.filter fun l => τ / 2 < InfF v p.1 p.2 l := by
        intro l hl
        obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hl).2
        exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
      calc (S v).card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ p : Fin q × Fin k, (Finset.univ.filter fun l => τ / 2 < InfF v p.1 p.2 l).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin q × Fin k, ⌊(d : ℝ) / (τ / 2)⌋₊ := Finset.sum_le_sum fun p _ =>
            card_large_influence_le _ (hvarF v p.1 p.2) (by linarith) d
        _ = q * k * ⌊(d : ℝ) / (τ / 2)⌋₊ := by
            simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        _ ≤ M := Nat.le_succ _
    -- decoding hypothesis
    have hdec : ∀ u, bad u → τ / 2 * leftMass G.game u ≤
        ∑ e ∈ G.game.edges,
          if G.game.left e = u ∧ (G.perm e).symm (lab u) ∈ S (G.game.right e)
          then G.game.weight e else 0 := by
      intro u hu
      have hlab : lab u = (Classical.choose hu).2.2 := dif_pos hu
      set p := Classical.choose hu with hp
      have hpspec : τ < InfG u p.1 p.2.1 p.2.2 := Classical.choose_spec hu
      have hnn : 0 ≤ ∑ e ∈ G.game.edges,
          (if G.game.left e = u ∧ (G.perm e).symm (lab u) ∈ S (G.game.right e)
            then G.game.weight e else 0) :=
        Finset.sum_nonneg fun e he => by
          split_ifs
          · exact G.game.weight_nonneg e he
          · exact le_rfl
      by_cases hu0 : leftMass G.game u = 0
      · rw [hu0, mul_zero]; exact hnn
      let X : Ed → ℝ := fun e => InfF (G.game.right e) p.1 p.2.1 ((G.perm e).symm p.2.2)
      have hInf : InfG u p.1 p.2.1 p.2.2 ≤ ∑ e ∈ G.game.edges, condEdge G u e * X e :=
        influence_gFun_le G f u p.1 (P0 p.2.1) (bs p.2.1) d p.2.2
      have hmk := markov_step G.game.edges (condEdge G u) X
        (fun e he => condEdge_nonneg G u e he) (sum_condEdge_le_one G u)
        (fun e _ => (lowDegreeInfluence_le_variance _ d _).trans (hvarF _ _ _)) hτ0
        (hpspec.trans_le hInf)
      have hlm : 0 < leftMass G.game u :=
        lt_of_le_of_ne (leftMass_nonneg _ _) (Ne.symm hu0)
      calc τ / 2 * leftMass G.game u
          ≤ leftMass G.game u * ∑ e ∈ G.game.edges,
              condEdge G u e * (if τ / 2 < X e then 1 else 0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmk.le hlm.le
        _ = ∑ e ∈ G.game.edges,
              (if G.game.left e = u ∧ τ / 2 < X e then G.game.weight e else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold condEdge
            by_cases hl : G.game.left e = u
            · by_cases hX : τ / 2 < X e
              · simp only [hl, hX, and_self, if_true, mul_one]
                field_simp
              · simp [hl, hX]
            · simp [hl]
        _ ≤ _ := Finset.sum_le_sum fun e he => by
            by_cases hl : G.game.left e = u
            · by_cases hX : τ / 2 < X e
              · have hmem : (G.perm e).symm (lab u) ∈ S (G.game.right e) := by
                  rw [hlab]
                  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(p.1, p.2.1), hX⟩⟩
                simp [hl, hX, hmem]
              · simp only [hl, hX, and_false, if_false]
                first | exact le_rfl | (split_ifs <;>
                  first | exact G.game.weight_nonneg e he | exact le_rfl)
            · simp only [hl, false_and, if_false]
              exact le_rfl
    obtain ⟨σ, hσ⟩ := exists_labeling_of_lists G bad lab S hMpos hS hdec
    set badMass := ∑ u, if bad u then leftMass G.game u else 0 with hbadMass
    have hbad : badMass ≤ η / 2 := by
      have h1 := hσ.trans (hval σ)
      have h2 : δ ≤ η * τ / (4 * M) := min_le_right _ _
      rw [div_le_iff₀ hMR] at h1
      have h3 : τ / 2 * badMass ≤ η * τ / 4 := by
        calc τ / 2 * badMass ≤ δ * M := h1
          _ ≤ η * τ / (4 * M) * M := mul_le_mul_of_nonneg_right h2 hMR.le
          _ = η * τ / 4 := by field_simp
      nlinarith
    -- the value bound
    rw [value_eq_sum_prod]
    have hgood : ∀ u, ¬ bad u → ∀ t : Fin k → Fin q,
        ∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
            (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j)
          ≤ (1 / (q : ℝ)) ^ k + ((k : ℝ) + 1) ^ k * C * τ ^ a := by
      intro u hu t
      have hsmall : ∀ j l, (finModel (amMarg D hε0 hε1 j) (amEns D hε0 hε1 j).ensemble.basis
          (gFun G f u (t j))).lowDegreeInfluence (smoothedTruncationPowerDegree c K τ) l ≤ τ := by
        intro j l
        by_contra hlt
        push_neg at hlt
        exact hu ⟨(t j, j, l), hlt⟩
      have H := Hinv τ hτ0 hτ1 n (fun j => gFun G f u (t j))
        (fun j y => gFun_mem_Icc G f u (t j) y) hsmall
      have hprod : ∏ j, ∑ y : Fin (n + 1 + 1) → Fin q,
          (1 / (q : ℝ)) ^ (n + 1 + 1) * gFun G f u (t j) y ≤ (1 / (q : ℝ)) ^ k := by
        calc ∏ j, ∑ y : Fin (n + 1 + 1) → Fin q, (1 / (q : ℝ)) ^ (n + 1 + 1) * gFun G f u (t j) y
            ≤ ∏ _j : Fin k, (1 / (q : ℝ)) := Finset.prod_le_prod₀
              (fun j _ => (gFun_mean_le G f hf u (t j)).1)
              (fun j _ => (gFun_mean_le G f hf u (t j)).2)
          _ = (1 / (q : ℝ)) ^ k := by simp
      have := (le_abs_self _).trans H
      linarith
    have hu_bound : ∀ u, leftMass G.game u * ∑ t, (if P t then (1 : ℝ) else 0) *
          ∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
            (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j)
        ≤ leftMass G.game u * ((if bad u then 1 else 0) + (Nc * (1 / (q : ℝ)) ^ k + η / 2)) := by
      intro u
      apply mul_le_mul_of_nonneg_left _ (leftMass_nonneg _ _)
      have hNsum : ∑ t : Fin k → Fin q, (if P t then (1 : ℝ) else 0) = Nc := by
        rw [hNc, ← Finset.sum_boole]
      by_cases hu : bad u
      · rw [if_pos hu]
        have h1 := contribution_le_one G D hε0.le hε1 f u
        rw [inner_eq_prod] at h1
        have : 0 ≤ Nc * (1 / (q : ℝ)) ^ k := by have := q_pos (q := q); positivity
        linarith
      · rw [if_neg hu, zero_add]
        calc ∑ t, (if P t then (1 : ℝ) else 0) *
              ∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
                (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j)
            ≤ ∑ t : Fin k → Fin q, (if P t then (1 : ℝ) else 0) *
                ((1 / (q : ℝ)) ^ k + ((k : ℝ) + 1) ^ k * C * τ ^ a) :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (hgood u hu t) (by split_ifs <;> norm_num)
          _ = Nc * (1 / (q : ℝ)) ^ k + Nc * (((k : ℝ) + 1) ^ k * C * τ ^ a) := by
              rw [← Finset.sum_mul, hNsum]; ring
          _ ≤ Nc * (1 / (q : ℝ)) ^ k + η / 2 := by linarith
    calc ∑ u, leftMass G.game u * ∑ t, (if P t then (1 : ℝ) else 0) *
          ∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
            (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j)
        ≤ ∑ u, leftMass G.game u * ((if bad u then 1 else 0) + (Nc * (1 / (q : ℝ)) ^ k + η / 2)) :=
          Finset.sum_le_sum fun u _ => hu_bound u
      _ = badMass + (Nc * (1 / (q : ℝ)) ^ k + η / 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_leftMass G, one_mul]
          congr 1
          rw [hbadMass]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> simp
      _ ≤ Nc / (q : ℝ) ^ k + η := by
          rw [one_div_pow, mul_one_div]
          linarith

end Hardness.BhangaleKhot.AMSoundness

/-! ## Theorem 1.5 without the soundness hypothesis -/

namespace Hardness.BhangaleKhot.PairwiseIndependent

/-- **Theorem 1.5 (composition), unconditional.**  For `0 < ε ≤ 1` and every `η > 0` there is
`δ > 0` such that for every Unique Games instance `G`:
1. completeness: any `c` with `sval c ≥ s` yields a folded assignment of value `≥ s(1-ε)`
   (hence `≥ s - ε` when `s ≤ 1`);
2. soundness: `val(G) ≤ δ` implies every folded assignment has value
   `≤ |P⁻¹(1)|/q^k + η`. -/
theorem theorem_1_5 {k q : ℕ} [NeZero q] {P : (Fin k → Fin q) → Bool} (D : PairwiseDist k q P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
        (∀ (c : G.Labeling) (s : ℝ), s ≤ G.sval c →
          ∃ f : B → (Fin L → Fin q) → Fin q, IsFolded f ∧ s * (1 - ε) ≤ value G D ε f ∧
            (s ≤ 1 → s - ε ≤ value G D ε f)) ∧
        ((∀ c : G.Labeling, G.val c ≤ δ) →
          ∀ f : B → (Fin L → Fin q) → Fin q, IsFolded f →
            value G D ε f ≤ ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η) :=
  theorem_1_5_of_soundness D h0 h1 (BhangaleKhot.AMSoundness.amSoundness_holds D h0 h1)

end Hardness.BhangaleKhot.PairwiseIndependent
