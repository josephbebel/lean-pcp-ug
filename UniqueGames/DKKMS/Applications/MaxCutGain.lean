import UniqueGames.KhotODonnell.Unweighting.SimpleGraph

/-!
# Max-Cut-Gain corollaries and their parameter ranges

This module proves `MaxCutGainStatement`, the Max-Cut-Gain corollary in Section 1.5 of the paper of
Dinur, Khot, Kindler, Minzer and Safra (DKKMS). It lives here rather than in
`UniqueGames.DKKMS.Statements` because its proof uses the Khot–O'Donnell reduction, and the
`UniqueGames.KhotODonnell` component imports `UniqueGames.DKKMS.Statements`.

`maxCutGainSharp_holds` restricts the error to
`0 < ε ≤ maxCutGainEpsMax`. It uses the weighted, multiplicity-preserving
Unique Games gap from `WeightedUnique.weightedCorollaryUG_holds` and the
Khot–O'Donnell reduction. `maxCutGainSharp_separated` shows that the target
YES and NO predicates are disjoint: the cap
`maxCutGainEpsMax ≤ exp (-(maxCutGainC1Sharp+1))` makes
`maxCutGainC1Sharp * ε / log(1/ε) < ε`.

`maxCutGain_holds` covers the wider range `0 < ε < 1/2`, with the larger
constant `maxCutGainC1 = max maxCutGainC1Sharp 20000`, chosen before `ε`.
Its proof splits at `1/1200`, not at `maxCutGainEpsMax`:

* For `ε ≤ 1/1200`, `small_eps_reduction` applies the Khot–O'Donnell
  construction at `ε' = 12ε` and incurs losses `ε/log(1/ε)` in diagonal
  removal and unweighting.
* For `ε > 1/1200`, the NO bound exceeds `1`, so every graph satisfies it.
  The constant map to `K2` also satisfies the YES condition. This range
  contributes no hardness separation; it does not use disjointness of the
  source promise as `gapReduces_of_degenerate` does.

The unweighting step uses `UniqueGames.KhotODonnell.exists_bundledGraph_of_diagFree`,
proved by quasirandom blow-up from Walsh cut-norm patterns. A complete
bipartite vertex blow-up alone has edge weights of product form `N_v * N_w`,
which cannot encode arbitrary weights even after diagonal removal.
-/

namespace UniqueGames.DKKMS

open scoped BigOperators

noncomputable section

/-! ## Elementary facts about `BundledGraph.cutFraction` -/

open scoped Classical in
/-- A cut can cross at most every edge. -/
lemma BundledGraph.cutFraction_le_one (G : BundledGraph) (t : Fin G.n → Bool) :
    G.cutFraction t ≤ 1 := by
  classical
  have hpos : (0 : ℝ) < (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr G.edges_nonempty
  rw [BundledGraph.cutFraction, div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

/-- The two-vertex graph with a single edge; its max cut is `1`. -/
def K2 : BundledGraph where
  n := 2
  edges := {((0 : Fin 2), (1 : Fin 2))}
  edges_nonempty := Finset.singleton_nonempty _

/-- `K₂` is entirely cut by the assignment separating its two vertices. -/
lemma cutFraction_K2 : K2.cutFraction (fun i => decide (i.val = 0)) = 1 := by
  classical
  have hcard : ((K2.edges.card : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < (K2.edges.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr K2.edges_nonempty
    linarith
  rw [BundledGraph.cutFraction, Finset.filter_true_of_mem]
  · exact div_self hcard
  · intro e he
    have hE : e = ((0 : Fin 2), (1 : Fin 2)) := Finset.mem_singleton.mp he
    subst hE
    decide

/-! ## `Real.log` arithmetic

Every bound here is a crude power-of-two estimate; there is no attempt at tight constants, since
a larger `c₁` and a smaller `ε` threshold are both always allowed.
-/

/-- `log x ≤ k · log 2` from `x ≤ 2ᵏ`. -/
lemma log_le_of_le_two_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (h : x ≤ 2 ^ k) :
    Real.log x ≤ k * Real.log 2 := by
  calc Real.log x ≤ Real.log (2 ^ k) := Real.log_le_log hx h
    _ = k * Real.log 2 := Real.log_pow 2 k

/-- `k · log 2 ≤ log x` from `2ᵏ ≤ x`. -/
lemma two_pow_le_log {x : ℝ} {k : ℕ} (h : (2 : ℝ) ^ k ≤ x) :
    (k : ℝ) * Real.log 2 ≤ Real.log x := by
  calc (k : ℝ) * Real.log 2 = Real.log (2 ^ k) := (Real.log_pow 2 k).symm
    _ ≤ Real.log x := Real.log_le_log (by positivity) h

lemma log_1200_lt : Real.log 1200 < 7.63 := by
  have h : Real.log 1200 ≤ (11 : ℕ) * Real.log 2 :=
    log_le_of_le_two_pow (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  push_cast at h
  linarith

lemma log_1200_gt : 6.93 < Real.log 1200 := by
  have h : ((10 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 1200 := two_pow_le_log (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h
  linarith

lemma log_12_lt : Real.log 12 < 2.78 := by
  have h : Real.log 12 ≤ (4 : ℕ) * Real.log 2 :=
    log_le_of_le_two_pow (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  push_cast at h
  linarith

lemma log_100_gt : 4.15 < Real.log 100 := by
  have h : ((6 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 100 := two_pow_le_log (by norm_num)
  have h2 := Real.log_two_gt_d9
  push_cast at h
  linarith

/-- `1/eps` is at least `c`, hence its log is. -/
lemma le_log_one_div {eps c : ℝ} (heps : 0 < eps) (hc : 0 < c) (h : eps ≤ 1 / c) :
    Real.log c ≤ Real.log (1 / eps) := by
  have hle : c ≤ 1 / eps := by
    rw [le_div_iff₀ heps]
    rw [le_div_iff₀ hc] at h
    nlinarith
  exact Real.log_le_log hc hle

/-- …and dually. -/
lemma log_one_div_le {eps c : ℝ} (heps : 0 < eps) (hc : 0 < c) (h : 1 / c ≤ eps) :
    Real.log (1 / eps) ≤ Real.log c := by
  have hle : 1 / eps ≤ c := by
    rw [div_le_iff₀ heps]
    rw [div_le_iff₀ hc] at h
    nlinarith
  exact Real.log_le_log (by positivity) hle

/-- `log(1/ε) > 0` for `0 < ε < 1`. -/
lemma log_one_div_pos {eps : ℝ} (heps : 0 < eps) (heps' : eps < 1) :
    0 < Real.log (1 / eps) :=
  Real.log_pos ((one_lt_div heps).mpr heps')

/-- **`log(1/ε) = log(1/(12ε)) + log 12`.**  The only identity relating the two logarithms that
the small-`ε` case compares. -/
lemma log_one_div_split {eps : ℝ} (heps : 0 < eps) :
    Real.log (1 / eps) = Real.log (1 / (12 * eps)) + Real.log 12 := by
  have hsplit : (1 : ℝ) / eps = (1 / (12 * eps)) * 12 := by
    field_simp
  rw [hsplit, Real.log_mul (by positivity) (by norm_num)]

/-- **`c ≤ log(1/ε)` from `ε ≤ e^{-c}`.**  The one estimate the separation argument needs. -/
lemma le_log_one_div_of_le_exp_neg {c eps : ℝ} (heps : 0 < eps) (h : eps ≤ Real.exp (-c)) :
    c ≤ Real.log (1 / eps) := by
  have hlog : Real.log eps ≤ -c := by
    calc Real.log eps ≤ Real.log (Real.exp (-c)) := Real.log_le_log heps h
      _ = -c := Real.log_exp _
  rw [one_div, Real.log_inv]
  linarith

/-- **The NO bar is strictly below the YES bar**, once `ε ≤ e^{-(c₁+1)}`.

This is what makes the sharp statement say anything: a `GapReduces` whose YES and NO target
predicates could hold simultaneously of one graph carries no information.  Here
`log(1/ε) ≥ c₁ + 1`, so `c₁ε/log(1/ε) ≤ c₁ε/(c₁+1) < ε`. -/
theorem sharp_no_lt_yes {c₁ eps : ℝ} (hc₁ : 0 < c₁) (heps : 0 < eps)
    (h : eps ≤ Real.exp (-(c₁ + 1))) :
    c₁ * eps / Real.log (1 / eps) < eps := by
  have hL : c₁ + 1 ≤ Real.log (1 / eps) := le_log_one_div_of_le_exp_neg heps h
  have hLpos : 0 < Real.log (1 / eps) := by linarith
  rw [div_lt_iff₀ hLpos]
  nlinarith

/-! ## The arithmetic of the two cases -/

/-- **For large `ε` the NO condition holds for every graph.**  For `ε > 1/1200` the NO bar
`1/2 + c₁ε/log(1/ε)` already exceeds `1`, so every cut of every graph respects it.

This is not `gapReduces_of_degenerate`: nothing about the source promise is used,
and the same target serves the YES side. -/
lemma large_eps_no_side_trivial {c1 eps : ℝ} (hc1 : 20000 ≤ c1) (hbig : 1 / 1200 < eps)
    (heps2 : eps < 1 / 2) (G : BundledGraph) (t : Fin G.n → Bool) :
    G.cutFraction t ≤ 1 / 2 + c1 * eps / Real.log (1 / eps) := by
  have heps : 0 < eps := by linarith
  have hLpos : 0 < Real.log (1 / eps) := log_one_div_pos heps (by linarith)
  have hLle : Real.log (1 / eps) ≤ Real.log 1200 :=
    log_one_div_le heps (by norm_num) (by linarith)
  have hL : Real.log (1 / eps) < 7.63 := lt_of_le_of_lt hLle log_1200_lt
  have hhalf : (1 : ℝ) / 2 ≤ c1 * eps / Real.log (1 / eps) := by
    rw [le_div_iff₀ hLpos]
    nlinarith
  linarith [G.cutFraction_le_one t]

/-- **The small-`ε` YES arithmetic.**  The gadget delivers `ε' / 9 = 12ε/9` and loses `2ε/L`;
`L ≥ 6` is enough. -/
lemma yes_side_arith {eps L : ℝ} (heps : 0 < eps) (hL : 6 ≤ L) :
    eps ≤ 12 * eps / 9 - 2 * (eps / L) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have h : eps / L ≤ eps / 6 := by
    apply div_le_div_of_nonneg_left heps.le (by norm_num) hL
  linarith

/-- **The small-`ε` NO arithmetic.**  `koGoodThreshold (12ε) + 2ε/L ≤ c₁ε/L`, given only that the
two logarithms are within a factor `1.7`. -/
lemma no_side_arith {C L L' eps c1 : ℝ} (hC : 0 < C) (hL' : 0 < L') (hL : 0 < L)
    (hratio : L ≤ 1.7 * L') (heps : 0 < eps) (hc1 : 50 * C + 10 ≤ c1) :
    2 * C * (12 * eps) / L' + 2 * (eps / L) ≤ c1 * eps / L := by
  have hkey : 2 * C * (12 * eps) / L' ≤ (c1 - 2) * eps / L := by
    rw [div_le_div_iff₀ hL' hL]
    have h1 : 24 * C * eps * L ≤ 24 * C * eps * (1.7 * L') :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    have h2 : 40.8 * C * (eps * L') ≤ (c1 - 2) * (eps * L') :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith [h1, h2]
  have he2 : (c1 - 2) * eps / L + 2 * (eps / L) = c1 * eps / L := by
    field_simp
    ring
  linarith

/-! ## The two cases -/

/-- **The large-`ε` case**, `1/1200 < ε < 1/2`: the constant map to `K₂`. -/
lemma large_eps_reduction {s c1 eps : ℝ} (hc1 : 20000 ≤ c1) (hbig : 1 / 1200 < eps)
    (heps2 : eps < 1 / 2) :
    GapReduces (Gap3LinYes 1) (Gap3LinNo s)
      (fun G : BundledGraph => ∃ t, 1 / 2 + eps ≤ G.cutFraction t)
      (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c1 * eps / Real.log (1 / eps)) := by
  refine ⟨fun _ => K2, ?_, fun _ _ t => large_eps_no_side_trivial hc1 hbig heps2 _ t⟩
  intro _ _
  refine ⟨fun i => decide (i.val = 0), ?_⟩
  simp only [cutFraction_K2]
  linarith

/-- **The small-`ε` case**, `0 < ε ≤ 1/1200`: the Khot–O'Donnell reduction at `ε' = 12ε`,
composed with the diagonal removal and the unweighting step.

Parameter accounting:

* `ε' = 12ε ≤ 1/100`, the range `exists_bundledNegProbOp_weighted_diagFree` serves;
* `δ = η = ε / log(1/ε)`, the two losses (diagonal removal, unweighting);
* YES: `1/2 + ε'/9 - δ - η = 1/2 + 4ε/3 - 2ε/log(1/ε) ≥ 1/2 + ε` since `log(1/ε) ≥ log 1200 > 6`;
* NO: `1/2 + koGoodThreshold ε' + δ + η ≤ 1/2 + c₁ε/log(1/ε)` since
  `log(1/ε)/log(1/(12ε)) = 1 + log 12/log(1/(12ε)) < 1 + 2.78/4.15 < 1.7`. -/
theorem small_eps_reduction {s : ℝ} (hUG : WeightedUnique.WeightedUGHalfStatementAt s)
    {c1 eps : ℝ} (hc1 : 50 * KhotODonnell.koSoundnessConst + 10 ≤ c1)
    (heps : 0 < eps) (hsmall : eps ≤ 1 / 1200) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      GapReduces (Gap3LinYes eps0) (Gap3LinNo s)
        (fun G : BundledGraph => ∃ t, 1 / 2 + eps ≤ G.cutFraction t)
        (fun G : BundledGraph =>
          ∀ t, G.cutFraction t ≤ 1 / 2 + c1 * eps / Real.log (1 / eps)) := by
  classical
  -- the two logarithms
  set L : ℝ := Real.log (1 / eps) with hLdef
  set L' : ℝ := Real.log (1 / (12 * eps)) with hL'def
  have hL6 : 6.93 ≤ L := le_trans log_1200_gt.le (le_log_one_div heps (by norm_num) (by linarith))
  have hLpos : 0 < L := by linarith
  have hL'4 : 4.15 ≤ L' :=
    le_trans log_100_gt.le (le_log_one_div (by positivity) (by norm_num) (by linarith))
  have hL'pos : 0 < L' := by linarith
  have hratio : L ≤ 1.7 * L' := by
    have hsplit : L = L' + Real.log 12 := log_one_div_split heps
    linarith [log_12_lt]
  -- the loss budget, spent once on the diagonal removal and once on the unweighting step
  have hdelta : 0 < eps / L := by positivity
  -- the Khot–O'Donnell parameter
  have heps'pos : (0 : ℝ) < 12 * eps := by positivity
  have heps'100 : (12 : ℝ) * eps ≤ 1 / 100 := by linarith
  -- the weighted Unique Games gap
  have hgamma : 0 < KhotODonnell.koGamma (12 * eps) / 2 := by
    linarith [KhotODonnell.koGamma_pos heps'pos heps'100]
  obtain ⟨eps0, heps0, sA, hred⟩ := hUG (KhotODonnell.koGamma (12 * eps) / 2) hgamma
  refine ⟨eps0, heps0, hred.trans ?_⟩
  -- the zero-diagonal weighted instance, then the unweighting step
  choose H hdiag hHyes hHno using fun G =>
    KhotODonnell.exists_bundledNegProbOp_weighted_diagFree heps'pos heps'100 hdelta G
  choose Gr hGyes hGno using fun G =>
    KhotODonnell.exists_bundledGraph_of_diagFree (H G) (hdiag G) hdelta
  refine ⟨Gr, ?_, ?_⟩
  · rintro G ⟨-, huniq, hyes⟩
    obtain ⟨t, ht⟩ := hHyes G ⟨huniq, hyes⟩
    obtain ⟨t', ht'⟩ := hGyes G t
    exact ⟨t', by linarith [yes_side_arith heps (by linarith : (6 : ℝ) ≤ L)]⟩
  · rintro G ⟨-, huniq, hno⟩ t'
    obtain ⟨t, ht⟩ := hGno G t'
    have hHt := hHno G ⟨huniq, hno⟩ t
    have harith := no_side_arith (C := KhotODonnell.koSoundnessConst) (L := L) (L' := L')
      (eps := eps) (c1 := c1) KhotODonnell.koSoundnessConst_pos hL'pos hLpos hratio heps hc1
    rw [KhotODonnell.koGoodThreshold, ← hL'def] at hHt
    linarith

/-! ## The constants -/

/-- The target constant `c₁`, shared by `maxCutGainSharp_holds` and `maxCutGain_holds`.  It is
large enough for `small_eps_reduction` (`≥ 50·koSoundnessConst + 10`) and for the large-`ε`
tautology of `maxCutGain_holds` (`≥ 20000`). -/
def maxCutGainC1 : ℝ := max (50 * KhotODonnell.koSoundnessConst + 10) 20000

lemma maxCutGainC1_ko : 50 * KhotODonnell.koSoundnessConst + 10 ≤ maxCutGainC1 := le_max_left _ _

lemma maxCutGainC1_ge : (20000 : ℝ) ≤ maxCutGainC1 := le_max_right _ _

lemma maxCutGainC1_pos : 0 < maxCutGainC1 := lt_of_lt_of_le (by norm_num) maxCutGainC1_ge

/-- The target constant of the **sharp** statement.  It is `maxCutGainC1` *without* the `20000`
clamp: that clamp exists only to make the large-`ε` tautology of `maxCutGain_holds` go through, and
carrying it into the sharp statement would weaken the statement twice over — a larger `c₁` is a
looser NO bar, and it shrinks the range on which `sharp_no_lt_yes` separates the two sides. -/
def maxCutGainC1Sharp : ℝ := 50 * KhotODonnell.koSoundnessConst + 10

lemma maxCutGainC1Sharp_ko : 50 * KhotODonnell.koSoundnessConst + 10 ≤ maxCutGainC1Sharp := le_rfl

lemma maxCutGainC1Sharp_pos : 0 < maxCutGainC1Sharp := by
  have := KhotODonnell.koSoundnessConst_pos
  unfold maxCutGainC1Sharp
  linarith

lemma maxCutGainC1Sharp_le : maxCutGainC1Sharp ≤ maxCutGainC1 := maxCutGainC1_ko

/-- The `ε` threshold of the **sharp** statement.  Two clamps:

* `ε ≤ 1/1200` is what `small_eps_reduction`, the Khot–O'Donnell reduction, requires;
* `ε ≤ e^{-(c₁+1)}` is what `sharp_no_lt_yes` requires.  Below it the NO
  bar `1/2 + c₁ε/log(1/ε)` lies strictly *below* the YES bar `1/2 + ε`, so the two sides of the gap
  are separated.

Both are stated against `maxCutGainC1Sharp`, not `maxCutGainC1`, so the range is as wide as the
constant of the construction allows. -/
def maxCutGainEpsMax : ℝ := min (1 / 1200) (Real.exp (-(maxCutGainC1Sharp + 1)))

lemma maxCutGainEpsMax_pos : 0 < maxCutGainEpsMax := lt_min (by norm_num) (Real.exp_pos _)

lemma maxCutGainEpsMax_le_small : maxCutGainEpsMax ≤ 1 / 1200 := min_le_left _ _

lemma maxCutGainEpsMax_le_exp : maxCutGainEpsMax ≤ Real.exp (-(maxCutGainC1Sharp + 1)) :=
  min_le_right _ _

/-! ## The Max-Cut-Gain corollary, sharp form -/

/-- **The Max-Cut-Gain corollary over the range the construction serves.**

Identical to `MaxCutGainStatement` except that the target `ε` is confined to `(0, ε_max]` for a
positive `ε_max` chosen after `c₁`.  On that range the NO bar `1/2 + c₁ε/log(1/ε)` is strictly
below the YES bar `1/2 + ε` (`maxCutGainSharp_separated`), so every instance of the `GapReduces`
separates its YES and NO sides. -/
def MaxCutGainStatementSharp : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ εmax : ℝ, 0 < εmax ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
          (fun G : BundledGraph => ∃ t, 1 / 2 + ε ≤ G.cutFraction t)
          (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε))

/-- **The sharp reduction at a named `ε`**, with the witnesses `maxCutGainC1Sharp` and
`maxCutGainEpsMax` exposed.  This is `small_eps_reduction` with the constants pinned; both
`maxCutGainSharp_holds` and `maxCutGainSharp_separated` are read off from it. -/
theorem maxCutGainSharp_at {s : ℝ} (hUG : WeightedUnique.WeightedUGHalfStatementAt s)
    {eps : ℝ} (heps : 0 < eps) (hle : eps ≤ maxCutGainEpsMax) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      GapReduces (Gap3LinYes eps0) (Gap3LinNo s)
        (fun G : BundledGraph => ∃ t, 1 / 2 + eps ≤ G.cutFraction t)
        (fun G : BundledGraph =>
          ∀ t, G.cutFraction t ≤ 1 / 2 + maxCutGainC1Sharp * eps / Real.log (1 / eps)) :=
  small_eps_reduction hUG maxCutGainC1Sharp_ko heps (hle.trans maxCutGainEpsMax_le_small)

/-- **The Max-Cut-Gain corollary, sharp form.**  The witnesses are `c₁ = maxCutGainC1Sharp` and
`εmax = maxCutGainEpsMax`; `s` and the source completeness come from
`UniqueGames.DKKMS.WeightedUnique.weightedCorollaryUG_holds`.

Every instance of this is `small_eps_reduction`, i.e. the Khot–O'Donnell reduction; no value of
`ε` is handled by a constant map. -/
theorem maxCutGainSharp_holds : MaxCutGainStatementSharp := by
  obtain ⟨s, hs1, hs2, hUG⟩ := WeightedUnique.weightedCorollaryUG_holds
  exact ⟨s, hs1, hs2, maxCutGainC1Sharp, maxCutGainC1Sharp_pos, maxCutGainEpsMax,
    maxCutGainEpsMax_pos,
    fun eps heps hle => maxCutGainSharp_at hUG heps hle⟩

/-- **On the sharp range the two sides are separated**: the NO bar is strictly below
the YES bar, so no single graph can witness both target predicates of
`maxCutGainSharp_holds`'s `GapReduces`.

For the wide statement, at `1/1200 < ε < 1/2` the NO predicate instead holds for every graph. -/
theorem maxCutGainSharp_separated {eps : ℝ} (heps : 0 < eps) (hle : eps ≤ maxCutGainEpsMax)
    (G : BundledGraph) :
    ¬ ((∃ t, 1 / 2 + eps ≤ G.cutFraction t) ∧
       (∀ t, G.cutFraction t ≤ 1 / 2 + maxCutGainC1Sharp * eps / Real.log (1 / eps))) := by
  rintro ⟨⟨t, hyes⟩, hno⟩
  have hsep : maxCutGainC1Sharp * eps / Real.log (1 / eps) < eps :=
    sharp_no_lt_yes maxCutGainC1Sharp_pos heps (hle.trans maxCutGainEpsMax_le_exp)
  linarith [hno t]

/-! ## The Max-Cut-Gain corollary over the paper's range -/

/-- **The Max-Cut-Gain corollary, over the range `0 < ε < 1/2` stated in the paper.**

`MaxCutGainStatement` quantifies over the whole range `0 < ε < 1/2`. Above the split at
`1/1200` the statement's *own* NO bar `1/2 + c₁ε/log(1/ε)` already exceeds `1`, so the NO
predicate is satisfied by every `BundledGraph` (`large_eps_no_side_trivial`) and that part of the
range is discharged by the constant map to `K₂`
(`large_eps_reduction`).  `maxCutGainSharp_separated` shows this cannot happen on the sharp range.

`corollary_MCG` and the statement in `UniqueGames.DKKMS.Statements` are phrased with this form.

The soundness constant `s` and the source completeness `ε₀` come from
`UniqueGames.DKKMS.WeightedUnique.weightedCorollaryUG_holds`; the target constant is `maxCutGainC1`, the same
one `maxCutGainSharp_holds` uses, large enough for both cases of the `ε` split. -/
theorem maxCutGain_holds : MaxCutGainStatement := by
  obtain ⟨s, hs1, hs2, hUG⟩ := WeightedUnique.weightedCorollaryUG_holds
  refine ⟨s, hs1, hs2, maxCutGainC1, maxCutGainC1_pos, ?_⟩
  intro eps heps heps2
  by_cases hbig : 1 / 1200 < eps
  · exact ⟨1, one_pos, large_eps_reduction maxCutGainC1_ge hbig heps2⟩
  · exact small_eps_reduction hUG maxCutGainC1_ko heps (not_lt.mp hbig)

/-- **The Max-Cut-Gain corollary follows from the Unique Games corollary with completeness `1/2`**
(`UGHalfStatement`), in the form stated in `UniqueGames.DKKMS.Statements`.  The hypothesis is not
used, since `maxCutGain_holds` takes none. -/
theorem corollary_MCG : UGHalfStatement → MaxCutGainStatement := fun _ => maxCutGain_holds

end

end UniqueGames.DKKMS
