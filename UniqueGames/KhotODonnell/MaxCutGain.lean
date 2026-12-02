import UniqueGames.KhotODonnell.Bundled
import UniqueGames.KhotODonnell.Unweighting.CompleteBipartite
import UniqueGames.DKKMS.Applications.CorrUG
import UniqueGames.KhotODonnell.Reduction.WeightApproximation
import UniqueGames.KhotODonnell.Reduction.RegularizeWeighted

/-!
# Max-Cut-Gain hardness from Unique Games with completeness `1/2`

This module composes the pointwise value transfer from `UniqueGames.KhotODonnell.Bundled`
with Unique Games hardness statements to obtain hardness for the weighted Max-Cut-Gain
objective (Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*).

There are two source statements:

* `weightedMaxCutGain_of_ugHalf` takes `UniqueGames.DKKMS.UGHalfStatement`, the unweighted
  Unique Games hypothesis with completeness `1/2` of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
  *Towards a proof of the 2-to-1 Games Conjecture?*.  It is an implication; this library does not
  prove `UGHalfStatement`.
* `weightedMaxCutGain_holds` uses
  `UniqueGames.DKKMS.WeightedUnique.weightedCorollaryUG_holds`, whose source games carry edge
  weights.  `exists_bundledNegProbOp_weighted` rounds the edge distribution to
  multiplicities (`UniqueGames.KhotODonnell.Reduction.WeightApproximation`), regularizes the result
  (`UniqueGames.KhotODonnell.Reduction.RegularizeWeighted`), and applies the Khot–O'Donnell
  construction.  The Grassmann expansion input is supplied by `UniqueGames.DKKMS.mainHypothesis`
  through `UniqueGames.BKS.mainHypothesis` and `Grassmann.Pseudorandom.theorem18`.

## Relation to the unweighted statement

`WeightedMaxCutGainStatement` targets `BundledNegProbOp`, the paper's quadratic
objective with all `a_ij ≤ 0`. `UniqueGames.DKKMS.MaxCutGainStatement` targets the unweighted
`BundledGraph`.  That composition is in `UniqueGames.DKKMS.Applications.MaxCutGain`, because
`UniqueGames.KhotODonnell.Bundled` imports `UniqueGames.DKKMS.Statements`.  It uses diagonal
removal and the unweighting theorem `exists_bundledGraph_of_diagFree` from
`UniqueGames.KhotODonnell.Unweighting.SimpleGraph`.

## Computability

`UniqueGames.DKKMS.GapReduces` carries no computability requirement and admits the degenerate
map `UniqueGames.DKKMS.gapReduces_of_degenerate`, so these hardness statements do not by
themselves give polynomial-time reductions.  The mathematical content of the construction is the
pointwise value transfer in `exists_negProbOp_of_bundledGame`; this module matches its parameters
to the Unique Games source statements.
-/

namespace UniqueGames.KhotODonnell

open scoped BigOperators

noncomputable section

/-- A finite Max-Cut-Gain instance with its size bundled in, so that one can quantify over all of
them.  The weighted analogue of `UniqueGames.DKKMS.BundledGraph`. -/
structure BundledNegProbOp where
  /-- number of vertices -/
  n : ℕ
  /-- the instance -/
  op : NegProbOp (Fin n)

/-- The soundness threshold `koGoodThreshold ε` is positive for `0 < ε ≤ 1/100`, by the same
computation as `koGamma_pos`. -/
lemma koGoodThreshold_pos {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) :
    0 < koGoodThreshold eps := by
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  have hCpos := koSoundnessConst_pos
  unfold koGoodThreshold
  positivity

/-- **A bundled game with an empty alphabet has no assignment at all**, because its edge set is
nonempty and so its left vertex set is too.  Hence its YES side is empty, which makes the degenerate
case of `exists_bundledNegProbOp` sound. -/
lemma not_yes_of_sA_eq_zero {G : DKKMS.BundledGame} (h : G.sA = 0) (c : ℝ) : ¬ G.Yes c := by
  rintro ⟨a, -⟩
  obtain ⟨e, -⟩ := G.game.edges_nonempty
  have hlt := (a.labelA e.1).isLt
  omega

/-- **The reduction as a total map.**  `exists_negProbOp_of_bundledGame` applies only to unique
games with a nonempty alphabet; off that set the target is the one-vertex self-loop, every cut of
which is `0`, so the NO side holds and the YES side is unreachable. -/
lemma exists_bundledNegProbOp {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (G : DKKMS.BundledGame) :
    ∃ H : BundledNegProbOp,
      ((G.IsUniqueGame ∧ G.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 8 ≤ H.op.cutFraction t) ∧
      ((G.IsUniqueGame ∧ G.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps) := by
  have hdegen : ∀ t : Fin 1 → Bool,
      (NegProbOp.selfLoop.cutFraction t) ≤ 1 / 2 + koGoodThreshold eps := by
    intro t
    rw [NegProbOp.cutFraction_selfLoop]
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : G.sA = 0
  · exact ⟨⟨1, NegProbOp.selfLoop⟩,
      fun h => absurd h.2 (not_yes_of_sA_eq_zero hsA _), fun _ => hdegen⟩
  · by_cases huniq : G.IsUniqueGame
    · obtain ⟨n, P, hyes, hno⟩ := exists_negProbOp_of_bundledGame heps heps' G huniq hsA
      exact ⟨⟨n, P⟩, fun h => hyes h.2, fun h => hno h.2⟩
    · exact ⟨⟨1, NegProbOp.selfLoop⟩, fun h => absurd h.1 huniq, fun _ => hdegen⟩

/-- **Max-Cut-Gain hardness over the weighted objective**, in the shape of
`UniqueGames.DKKMS.MaxCutGainStatement`.

The YES side asks for a cut of `1/2 + ε/9`; the NO side caps every cut at
`1/2 + koGoodThreshold ε = 1/2 + Θ(ε/log(1/ε))`.  That `ε` versus `Θ(ε/log(1/ε))` separation is
the Max-Cut-Gain corollary (DKKMS, Section 1.5), here for the weighted objective and for
`0 < ε ≤ 1/100`.  `UniqueGames.DKKMS.MaxCutGainStatement` instead asks for a cut of `1/2 + ε` and
ranges over `0 < ε < 1/2`. -/
def WeightedMaxCutGainStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 100 →
    ∃ eps0 : ℝ, 0 < eps0 ∧
      DKKMS.GapReduces (DKKMS.Gap3LinYes eps0) (DKKMS.Gap3LinNo s)
        (fun H : BundledNegProbOp => ∃ t, 1 / 2 + eps / 9 ≤ H.op.cutFraction t)
        (fun H : BundledNegProbOp => ∀ t, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps)

/-- **The Max-Cut-Gain corollary, before unweighting.**  Unique Games with completeness `1/2`
give Max-Cut-Gain hardness over the weighted objective.

The parameters line up exactly: `UGHalfStatement` supplies, for any soundness `γ > 0`, a reduction
from `Gap3Lin` producing unique games of value `≥ 1/2` versus `≤ γ`; feeding it
`γ = koGamma ε / 2` is precisely the hypothesis `exists_negProbOp_of_bundledGame` takes.
Composition is then `UniqueGames.DKKMS.GapReduces.trans`.

`GapReduces` imposes no computability requirement (see the module docstring); the mathematical
content is in `exists_negProbOp_of_bundledGame`. -/
theorem weightedMaxCutGain_of_ugHalf :
    DKKMS.UGHalfStatement → WeightedMaxCutGainStatement := by
  rintro ⟨s, hs1, hs2, hUG⟩
  refine ⟨s, hs1, hs2, fun eps heps heps' => ?_⟩
  have hgamma : 0 < koGamma eps / 2 := by linarith [koGamma_pos heps heps']
  obtain ⟨eps0, heps0, sA, hred⟩ := hUG (koGamma eps / 2) hgamma
  refine ⟨eps0, heps0, hred.trans ?_⟩
  choose Phi hyes hno using fun G => exists_bundledNegProbOp heps heps' G
  refine ⟨Phi, fun G hG => ?_, fun G hG => hno G ⟨hG.2.1, hG.2.2⟩⟩
  obtain ⟨t, ht⟩ := hyes G ⟨hG.2.1, hG.2.2⟩
  exact ⟨t, by linarith⟩


/-! ## Relating the rounded value to the real one -/

open scoped Classical in
/-- The multiplicity-rounded value is within the rounding error of the true weighted value. -/
lemma abs_wvalue_sub_value_le (G : DKKMS.WeightedBundledGame) (mult : Fin G.nE → ℕ) (M : ℕ)
    (hMpos : 0 < M) (hMsum : (∑ e ∈ G.game.edges, mult e) = M) {eta : ℝ}
    (hTV : ∑ e ∈ G.game.edges, |(mult e : ℝ) / M - G.game.weight e| ≤ eta)
    (lA : Fin G.nA → Fin G.sA) (lB : Fin G.nB → Fin G.sB) :
    |wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) lA lB
        - G.game.value ⟨lA, lB⟩| ≤ eta := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  set ind : Fin G.nE → ℝ := fun e =>
    wsatAt G.game.right (fun e => G.game.accepts e) (lA (G.game.left e)) lB e with hind
  have hind01 : ∀ e, 0 ≤ ind e ∧ ind e ≤ 1 := by
    intro e
    simp only [hind, wsatAt]
    split_ifs <;> norm_num
  have hval : G.game.value ⟨lA, lB⟩ = ∑ e ∈ G.game.edges, G.game.weight e * ind e := by
    rw [DKKMS.WeightedGame.value, DKKMS.wexp]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
  have hw : wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) lA lB
      = ∑ e ∈ G.game.edges, ((mult e : ℝ) / M) * ind e := by
    rw [wvalue, hMsum, Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by simp only [hind]; ring
  rw [hw, hval, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum ?_) hTV)
  intro e _
  have h01 := hind01 e
  rw [← sub_mul, abs_mul, abs_of_nonneg h01.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h01.2

/-! ## Composing with the DKKMS weighted theorem

`UniqueGames.DKKMS.UGHalfStatement` is the paper's unweighted hypothesis. The DKKMS theorem
supplies the weighted, multiplicity-preserving form
`UniqueGames.DKKMS.WeightedUnique.weightedCorollaryUG_holds : WeightedUGHalfStatement`, over
`UniqueGames.DKKMS.WeightedBundledGame`. The reduction starts from this form through
`exists_bundledNegProbOp_weighted` below.

Its Grassmann expansion input is
`UniqueGames.DKKMS.mainHypothesis := UniqueGames.BKS.mainHypothesis`, which composes
`Grassmann.Pseudorandom.theorem18` with the BKS shortcode reduction.
-/

open scoped Classical in
/-- A weighted game with an empty alphabet has no assignment: its edge set is nonempty (the weights
sum to `1`), so its left vertex set is too. -/
lemma not_yes_of_sA_eq_zero_weighted {G : DKKMS.WeightedBundledGame} (h : G.sA = 0) (c : ℝ) :
    ¬ G.Yes c := by
  rintro ⟨a, -⟩
  obtain ⟨e, he⟩ : G.game.edges.Nonempty := by
    rw [← Finset.card_pos, Finset.card_pos]
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have := G.game.weight_total
    rw [hcon, Finset.sum_empty] at this
    norm_num at this
  have hlt := (a.labelA (G.game.left e)).isLt
  omega

open scoped Classical in
/-- **The reduction from a weighted bundled unique game.**

Round the edge distribution to multiplicities (`exists_mult_approx`), regularize the rounded
instance (`exists_outer_of_weightedData`), and run the Khot–O'Donnell gadget on the result.

The rounding error is `η = min (koGamma ε / 4) (1/40)`, and the two halves use it very
differently.  On the YES side `koCutFraction_dictatorCut_ge` is parameterized by the *square* of
the outer value, so an outer value of `1/2 − η ≥ 19/40` already gives a cut of
`1/2 + ε(19/40)²/2 ≥ 1/2 + ε/9` — a constant error suffices.  On the NO side the soundness
contrapositive needs the outer value strictly below `koGamma ε` while the source only promises
`koGamma ε / 2`, so there the error must depend on `ε`. -/
theorem exists_bundledNegProbOp_weighted {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (G : DKKMS.WeightedBundledGame) :
    ∃ H : BundledNegProbOp,
      ((G.IsUniqueGame ∧ G.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 ≤ H.op.cutFraction t) ∧
      ((G.IsUniqueGame ∧ G.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps) := by
  classical
  have hgpos := koGamma_pos heps heps'
  have hdegen : ∀ t : Fin 1 → Bool,
      (NegProbOp.selfLoop.cutFraction t) ≤ 1 / 2 + koGoodThreshold eps := by
    intro t
    rw [NegProbOp.cutFraction_selfLoop]
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : G.sA = 0
  · exact ⟨⟨1, NegProbOp.selfLoop⟩,
      fun h => absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _), fun _ => hdegen⟩
  by_cases huniq : G.IsUniqueGame
  swap
  · exact ⟨⟨1, NegProbOp.selfLoop⟩, fun h => absurd h.1 huniq, fun _ => hdegen⟩
  -- round the edge distribution
  set eta : ℝ := min (koGamma eps / 4) (1 / 40) with hetadef
  have hetapos : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetag : eta ≤ koGamma eps / 4 := min_le_left _ _
  have heta40 : eta ≤ 1 / 40 := min_le_right _ _
  obtain ⟨mult, M, hMpos, hMsum, hTV⟩ := exists_mult_approx G.game.edges G.game.weight
    G.game.weight_nonneg G.game.weight_total hetapos
  have hMpos' : 0 < ∑ e ∈ G.game.edges, mult e := by rw [hMsum]; exact hMpos
  -- the per-edge bijections, in the form the regularization lemma takes
  have huniq' : ∀ e ∈ G.game.edges, ∃ f : Fin G.sA → Fin G.sB,
      (∀ x y, G.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin G.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
    intro e he
    obtain ⟨f, hf, hf1⟩ := huniq e he
    refine ⟨f, hf, fun y => ?_⟩
    have h1 := hf1 y
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  obtain ⟨D, Gout, hne, hD, hyes, hno⟩ := exists_outer_of_weightedData
    G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) hMpos' huniq'
  have : NeZero G.sA := ⟨hsA⟩
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have : DecidableEq Gout.V := Classical.decEq _
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  set P : NegProbOp (KOVertex Gout) := koOperator eps Gout heps0 heps1 with hP
  refine ⟨⟨Fintype.card (KOVertex Gout),
    P.reindex (Fintype.equivFin (KOVertex Gout)).symm⟩, ?_, ?_⟩
  · -- completeness
    rintro ⟨-, x, hx⟩
    have hwv : 1 / 2 - eta
        ≤ wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e)
            x.labelA x.labelB := by
      have habs := abs_wvalue_sub_value_le G mult M hMpos hMsum hTV x.labelA x.labelB
      have hxv : (1 : ℝ) / 2 ≤ G.game.value ⟨x.labelA, x.labelB⟩ := hx
      have := abs_le.mp habs
      linarith [this.1]
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2 - eta) ⟨x.labelA, x.labelB, hwv⟩
    refine ⟨fun a => koDictatorCut Gout labV ((Fintype.equivFin (KOVertex Gout)).symm a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    refine le_trans ?_ (koCutFraction_dictatorCut_ge eps Gout labU labV heps0 heps1)
    -- `v ≥ 19/40` forces `ε v²/2 ≥ ε/9`
    have hv : (19 : ℝ) / 40 ≤ UniqueGames.longCodeOuterValue Gout labU labV := by linarith
    have hsq : (2 : ℝ) / 9 ≤ (UniqueGames.longCodeOuterValue Gout labU labV) ^ 2 := by nlinarith
    nlinarith [heps0, hsq]
  · -- soundness
    rintro ⟨-, hNo⟩ t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps
        ≤ (P.reindex (Fintype.equivFin (KOVertex Gout)).symm).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    obtain ⟨labU, labV, hval⟩ := koReduction_soundness Gout heps heps' heps1 _ hgt
    have hbound : ∀ lA lB,
        wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) lA lB
          ≤ koGamma eps / 2 + eta := by
      intro lA lB
      have habs := abs_wvalue_sub_value_le G mult M hMpos hMsum hTV lA lB
      have hv := hNo ⟨lA, lB⟩
      have := abs_le.mp habs
      linarith [this.2]
    have hle := hno (koGamma eps / 2 + eta) hbound labU labV
    linarith

open scoped Classical in
/-- **`exists_bundledNegProbOp_weighted`, over a *polynomial-degree* regularization.**

Identical conclusion, different construction: the outer instance comes from
`exists_outer_of_weightedData_approx` rather than `exists_outer_of_weightedData`, so its slot count
is `M * (⌈1/η⌉ + 1)` instead of `M!`.  This is what makes the reduction
expressible as a map in `Complexity.FP`: the unweighting is already polynomial
(`Blowup.exists_bundledGraph_poly`), and the factorial slot count is the only super-polynomial
ingredient of `exists_bundledNegProbOp_weighted`.

The cost is one more additive `η`, since the approximate regularization only transfers values up to
`η`.  The error is halved to absorb it: `η = min (koGamma ε / 8) (1/80)` instead of
`min (koGamma ε / 4) (1/40)`, so that *two* slacks of `η` still leave the YES side above `19/40`
and the NO side strictly below `koGamma ε`. -/
theorem exists_bundledNegProbOp_weighted_approx {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (G : DKKMS.WeightedBundledGame) :
    ∃ H : BundledNegProbOp,
      ((G.IsUniqueGame ∧ G.Yes (1 / 2)) →
        ∃ t : Fin H.n → Bool, 1 / 2 + eps / 9 ≤ H.op.cutFraction t) ∧
      ((G.IsUniqueGame ∧ G.No (koGamma eps / 2)) →
        ∀ t : Fin H.n → Bool, H.op.cutFraction t ≤ 1 / 2 + koGoodThreshold eps) := by
  classical
  have hgpos := koGamma_pos heps heps'
  have hdegen : ∀ t : Fin 1 → Bool,
      (NegProbOp.selfLoop.cutFraction t) ≤ 1 / 2 + koGoodThreshold eps := by
    intro t
    rw [NegProbOp.cutFraction_selfLoop]
    linarith [koGoodThreshold_pos heps heps']
  by_cases hsA : G.sA = 0
  · exact ⟨⟨1, NegProbOp.selfLoop⟩,
      fun h => absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _), fun _ => hdegen⟩
  by_cases huniq : G.IsUniqueGame
  swap
  · exact ⟨⟨1, NegProbOp.selfLoop⟩, fun h => absurd h.1 huniq, fun _ => hdegen⟩
  -- the halved error: one `eta` for the rounding, one for the regularization
  set eta : ℝ := min (koGamma eps / 8) (1 / 80) with hetadef
  have hetapos : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetag : eta ≤ koGamma eps / 8 := min_le_left _ _
  have heta80 : eta ≤ 1 / 80 := min_le_right _ _
  obtain ⟨mult, M, hMpos, hMsum, hTV⟩ := exists_mult_approx G.game.edges G.game.weight
    G.game.weight_nonneg G.game.weight_total hetapos
  have hMpos' : 0 < ∑ e ∈ G.game.edges, mult e := by rw [hMsum]; exact hMpos
  have huniq' : ∀ e ∈ G.game.edges, ∃ f : Fin G.sA → Fin G.sB,
      (∀ x y, G.game.accepts e x y ↔ f x = y) ∧
      ∀ y : Fin G.sB, (Finset.univ.filter fun x => f x = y).card = 1 := by
    intro e he
    obtain ⟨f, hf, hf1⟩ := huniq e he
    refine ⟨f, hf, fun y => ?_⟩
    have h1 := hf1 y
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  obtain ⟨D, Gout, hne, hD, -, hyes, hno⟩ := exists_outer_of_weightedData_approx
    G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) hMpos' huniq' hetapos
  have : NeZero G.sA := ⟨hsA⟩
  have : Nonempty Gout.U := hne
  have : NeZero D := hD
  have : DecidableEq Gout.V := Classical.decEq _
  have heps0 : (0 : ℝ) ≤ eps := le_of_lt heps
  have heps1 : eps ≤ 1 / 2 := by linarith
  set P : NegProbOp (KOVertex Gout) := koOperator eps Gout heps0 heps1 with hP
  refine ⟨⟨Fintype.card (KOVertex Gout),
    P.reindex (Fintype.equivFin (KOVertex Gout)).symm⟩, ?_, ?_⟩
  · -- completeness
    rintro ⟨-, x, hx⟩
    have hwv : 1 / 2 - eta
        ≤ wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e)
            x.labelA x.labelB := by
      have habs := abs_wvalue_sub_value_le G mult M hMpos hMsum hTV x.labelA x.labelB
      have hxv : (1 : ℝ) / 2 ≤ G.game.value ⟨x.labelA, x.labelB⟩ := hx
      have := abs_le.mp habs
      linarith [this.1]
    obtain ⟨labU, labV, hval⟩ := hyes (1 / 2 - eta) ⟨x.labelA, x.labelB, hwv⟩
    refine ⟨fun a => koDictatorCut Gout labV ((Fintype.equivFin (KOVertex Gout)).symm a), ?_⟩
    rw [NegProbOp.cutFraction_reindex_comp]
    refine le_trans ?_ (koCutFraction_dictatorCut_ge eps Gout labU labV heps0 heps1)
    -- two slacks of `eta ≤ 1/80` still leave `v ≥ 19/40`, which forces `ε v²/2 ≥ ε/9`
    have hv : (19 : ℝ) / 40 ≤ UniqueGames.longCodeOuterValue Gout labU labV := by linarith
    have hsq : (2 : ℝ) / 9 ≤ (UniqueGames.longCodeOuterValue Gout labU labV) ^ 2 := by nlinarith
    nlinarith [heps0, hsq]
  · -- soundness
    rintro ⟨-, hNo⟩ t
    by_contra hcon
    have hgt : 1 / 2 + koGoodThreshold eps
        ≤ (P.reindex (Fintype.equivFin (KOVertex Gout)).symm).cutFraction t := by
      linarith [not_le.mp hcon]
    rw [NegProbOp.cutFraction_reindex] at hgt
    obtain ⟨labU, labV, hval⟩ := koReduction_soundness Gout heps heps' heps1 _ hgt
    have hbound : ∀ lA lB,
        wvalue G.game.edges G.game.left G.game.right mult (fun e => G.game.accepts e) lA lB
          ≤ koGamma eps / 2 + eta := by
      intro lA lB
      have habs := abs_wvalue_sub_value_le G mult M hMpos hMsum hTV lA lB
      have hv := hNo ⟨lA, lB⟩
      have := abs_le.mp habs
      linarith [this.2]
    have hle := hno (koGamma eps / 2 + eta) hbound labU labV
    linarith

/-- **The Max-Cut-Gain corollary from the weighted Unique Games statement**, the form of the DKKMS
corollary proved in this library (`weightedCorollaryUG_holds`).  Same composition as
`weightedMaxCutGain_of_ugHalf`, over `WeightedBundledGame`. -/
theorem weightedMaxCutGain_of_weightedUgHalf :
    DKKMS.WeightedUnique.WeightedUGHalfStatement → WeightedMaxCutGainStatement := by
  rintro ⟨s, hs1, hs2, hUG⟩
  refine ⟨s, hs1, hs2, fun eps heps heps' => ?_⟩
  have hgamma : 0 < koGamma eps / 2 := by linarith [koGamma_pos heps heps']
  obtain ⟨eps0, heps0, sA, hred⟩ := hUG (koGamma eps / 2) hgamma
  refine ⟨eps0, heps0, hred.trans ?_⟩
  choose Phi hyes hno using fun G => exists_bundledNegProbOp_weighted heps heps' G
  exact ⟨Phi, fun G hG => hyes G ⟨hG.2.1, hG.2.2⟩, fun G hG => hno G ⟨hG.2.1, hG.2.2⟩⟩

/-- Max-Cut-Gain hardness from the DKKMS weighted Unique Games theorem.

The source has completeness `1/2`; the Khot–O'Donnell construction gives an
`ε` versus `Θ(ε/log(1/ε))` weighted Max-Cut-Gain gap. `GapReduces` imposes no
computability requirement (see the module docstring).
-/
theorem weightedMaxCutGain_holds : WeightedMaxCutGainStatement :=
  weightedMaxCutGain_of_weightedUgHalf DKKMS.WeightedUnique.weightedCorollaryUG_holds


end

end UniqueGames.KhotODonnell
