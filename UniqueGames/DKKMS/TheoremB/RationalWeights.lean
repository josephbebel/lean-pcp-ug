import UniqueGames.DKKMS.Applications.CorrUG

/-!
# Rational weights in the DKKMS reduction

`MultWeightedGame.toWeighted` assigns weight `mult e / ∑ mult`, so every weight of a finitely
presented game is rational, and `UniqueGames.DKKMS.TheoremB.Interface` shows that games with an
irrational weight are not presentable.  This file shows that the weighted reduction of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?", has
rational weights when the restriction parameter `β` and the padding parameter `δ` are rational,
and that both parameters can be chosen rational.

The weights are field expressions in `β`, `δ` and cardinalities, and the file proves rationality
step by step:

* `ratReals`: the subfield `ℚ ⊆ ℝ`, closed under `+ - * / ∑ ∏`;
* `AllWeightsRat`: every weight of a `WeightedBundledGame` is rational;
* `stepWeight_mem_ratReals` to `foldedBundled_allWeightsRat`: the folded game, from `β`;
* `squareGame`, `splitGame`, `addPerfectMass`, `convertedBundled_allWeightsRat`: the
  2-to-2-to-Unique conversion, from the source game and `δ`;
* `uniqueReduction_allWeightsRat` and the fallback games, so that the whole reduction of
  `weightedMainResult`, including the degenerate case, is covered.

## Choosing rational padding (§6)

`WeightedUnique.weightedCorollaryUG` is quantified over a real target soundness `ε` and runs the
conversion at `δ := ε / 6`, which is irrational when `ε` is.  Since `WeightedBundledGame.No` is an
upper bound on the value (`no_mono`), running at any rational `0 < δ ≤ ε / 6` and concluding
`No (6δ)` gives `No ε`.  `weightedCorollaryUG_rat` is `weightedCorollaryUG` with that choice
made: the same conclusion, plus a rational `δ`.  Completeness is unaffected: `weightedMainResult`
holds for every `δ > 0`, and a smaller `δ` is a stronger promise on the 2-to-1 game.

## Choosing a rational restriction parameter (§7)

The restriction parameter has the form `β = T / k`.  `exists_rat_target_of_exp_lt` in
`UniqueGames.DKKMS.Soundness.Regime` provides a rational `T` with the same strict exponential
inequality; the variants `lem_s_rat` in `UniqueGames.DKKMS.Soundness.LemS` and
`foldedGame_soundness_ratBeta` in `UniqueGames.DKKMS.MainResult.Section53` record this choice, and
`ThreeLin.foldedGame_soundness_rat` restates it with `β ∈ ratReals`.

## The conclusion (§7)

`weightedCorollaryUG_ratWeights` gives a reduction to weighted Unique Games with rational weights,
at the same completeness `1/2` and soundness `ε` as the weighted corollary.
`weightedMainResultOn_rat` and `weightedMainResult_rat` are the corresponding statements for the
2-to-1 reduction, and the `…_ratShape` versions also record which game the reduction emits
(`FoldedShape`).

Rationality is necessary for a presentation as a `MultWeightedGame` but does not give one of
polynomial size: that also needs `edges = univ` and a common denominator of polynomial size
(`UniqueGames.DKKMS.TheoremB.Presentation`, `UniqueGames.DKKMS.TheoremB.DenominatorSize`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-! ## §1  Rational reals -/

/-- The reals that are rational, as a subfield of `ℝ` (the range of `ℚ → ℝ`), so that closure
under the field operations and under `Finset.sum`/`Finset.prod` comes from the `Subfield` API. -/
def ratReals : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem mem_ratReals {x : ℝ} : x ∈ ratReals ↔ ∃ r : ℚ, (r : ℝ) = x :=
  RingHom.mem_fieldRange

theorem ratCast_mem_ratReals (r : ℚ) : (r : ℝ) ∈ ratReals :=
  mem_ratReals.2 ⟨r, rfl⟩

theorem natCast_mem_ratReals (n : ℕ) : (n : ℝ) ∈ ratReals :=
  mem_ratReals.2 ⟨(n : ℚ), by push_cast; ring⟩

theorem ite_mem_ratReals {p : Prop} [Decidable p] {x y : ℝ} (hx : x ∈ ratReals)
    (hy : y ∈ ratReals) : (if p then x else y) ∈ ratReals := by
  split <;> assumption

/-! ## §2  The predicate on a bundled game -/

/-- Every weight of `G` is rational.  By
`UniqueGames.DKKMS.TheoremB.not_irrational_firstWeight_toWeighted`, every image of
`MultWeightedGame.toWeighted` satisfies this. -/
def AllWeightsRat (G : WeightedBundledGame) : Prop :=
  ∀ e : Fin G.nE, G.game.weight e ∈ ratReals

theorem allWeightsRat_iff (G : WeightedBundledGame) :
    AllWeightsRat G ↔ ∀ e : Fin G.nE, ∃ r : ℚ, G.game.weight e = (r : ℝ) :=
  forall_congr' fun _ => by
    rw [mem_ratReals]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- A game all of whose weights are rational has no irrational weight. -/
theorem not_irrational_of_allWeightsRat {G : WeightedBundledGame} (h : AllWeightsRat G)
    (e : Fin G.nE) : ¬ Irrational (G.game.weight e) := by
  obtain ⟨r, hr⟩ := mem_ratReals.1 (h e)
  exact fun hirr => hirr ⟨r, hr⟩

/-! ## §3  The folded game

Every weight of `G_folded` is a field expression in `β` and in cardinalities, so a rational `β`
makes all of them rational. -/

namespace ThreeLin

open Boolean Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem stepWeight_mem_ratReals {β : ℝ} (hβ : β ∈ ratReals) (e : E) (o : Option ι) :
    stepWeight inst β e o ∈ ratReals := by
  cases o with
  | none => exact Subfield.sub_mem _ (Subfield.one_mem _) hβ
  | some i =>
      rw [stepWeight_some]
      exact ite_mem_ratReals
        (Subfield.div_mem _ hβ (mem_ratReals.2 ⟨3, by norm_num⟩)) (Subfield.zero_mem _)

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem restrictionWeight_mem_ratReals {β : ℝ} (hβ : β ∈ ratReals) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) : restrictionWeight inst β U p ∈ ratReals :=
  Subfield.prod_mem _ fun e _ => stepWeight_mem_ratReals hβ e.1 (p e.1 e.2)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem edgeWeight_mem_ratReals {β : ℝ} (hβ : β ∈ ratReals) (x : EdgeIndex ι E ell) :
    edgeWeight inst β ell k x ∈ ratReals := by
  rw [edgeWeight]
  refine Subfield.mul_mem _ (Subfield.mul_mem _ ?_ (restrictionWeight_mem_ratReals hβ _ _))
    (Subfield.mul_mem _ ?_ ?_)
  · exact Subfield.inv_mem _ (natCast_mem_ratReals _)
  · exact ite_mem_ratReals (Subfield.inv_mem _ (natCast_mem_ratReals _)) (Subfield.zero_mem _)
  · exact ite_mem_ratReals (Subfield.inv_mem _ (natCast_mem_ratReals _)) (Subfield.zero_mem _)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem goodMass_mem_ratReals {β : ℝ} (hβ : β ∈ ratReals) :
    goodMass inst β ell k ∈ ratReals :=
  Subfield.sum_mem _ fun x _ => edgeWeight_mem_ratReals hβ x

theorem foldedGame_weight_mem_ratReals {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β}
    {h1 : β ≤ 1} {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}
    (hβ : β ∈ ratReals) (x : GoodEdge inst ell k) :
    (foldedGame hthin β h0 h1 hne hell hlk).weight x ∈ ratReals := by
  rw [foldedGame_weight]
  exact Subfield.div_mem _ (edgeWeight_mem_ratReals hβ _) (goodMass_mem_ratReals hβ)

/-- If `β` is rational, `foldedBundled` has all weights rational: `constAlphabet` and
`reindexVertices` only precompose the weight function with an equivalence. -/
theorem foldedBundled_allWeightsRat (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (hβ : β ∈ ratReals) :
    AllWeightsRat (foldedBundled hthin h0 h1 hne hell hlk) := by
  intro e
  exact foldedGame_weight_mem_ratReals (hthin := hthin) (h0 := h0) (h1 := h1) (hne := hne)
    (hell := hell) (hlk := hlk) hβ _

end ThreeLin

/-! ## §4  The 2-to-2-to-Unique conversion

`convertedBundled` squares the game on its right vertices, splits each squared constraint into its
two matchings, and adds a fully satisfiable padding component of mass `appendixPaddingMass (2δ)`.
Each of the three steps is a field expression in the source weights and in `δ`. -/

namespace WeightedTwoToOneSquare

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
  [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem rightMass_mem_ratReals (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hw : ∀ e, G.weight e ∈ ratReals) (b : B) : rightMass G b ∈ ratReals :=
  Subfield.sum_mem _ fun e _ => hw e

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
  [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem pairWeight_mem_ratReals (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hw : ∀ e, G.weight e ∈ ratReals) (p : SquareEdge G) :
    pairWeight G p ∈ ratReals :=
  Subfield.div_mem _ (Subfield.mul_mem _ (hw _) (hw _)) (rightMass_mem_ratReals G hw _)

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
  [DecidableEq A] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
theorem squareGame_weight_mem_ratReals (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))
    (hG : G.IsDTo1 2) (hw : ∀ e, G.weight e ∈ ratReals) (p : SquareEdge G) :
    (squareGame G hG).weight p ∈ ratReals :=
  pairWeight_mem_ratReals G hw p

end WeightedTwoToOneSquare

namespace WeightedGame

variable {A B Ed Label : Type*} [DecidableEq Ed]

omit [DecidableEq Ed] in
theorem TwoToTwoSplit.splitGame_weight_mem_ratReals
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) (h : G.TwoToTwoSplit)
    (hw : ∀ e, G.weight e ∈ ratReals) (ei : Ed × Fin 2) :
    (TwoToTwoSplit.splitGame G h).weight ei ∈ ratReals :=
  Subfield.div_mem _ (hw ei.1) (mem_ratReals.2 ⟨2, by norm_num⟩)

theorem addPerfectMass_weight_mem_ratReals
    (G : WeightedGame A B Ed (fun _ => Label) (fun _ => Label)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη : η ∈ ratReals) (hw : ∀ e, G.weight e ∈ ratReals)
    (e : Ed ⊕ Unit) : (G.addPerfectMass η hη0 hη1).weight e ∈ ratReals := by
  cases e with
  | inl e => exact Subfield.mul_mem _ (Subfield.sub_mem _ (Subfield.one_mem _) hη) (hw e)
  | inr u => exact hη

end WeightedGame

/-- `appendixPaddingMass ε = 2ε/(1+2ε)` is rational whenever `ε` is. -/
theorem appendixPaddingMass_mem_ratReals {ε : ℝ} (hε : ε ∈ ratReals) :
    appendixPaddingMass ε ∈ ratReals := by
  rw [appendixPaddingMass]
  exact Subfield.div_mem _ (Subfield.mul_mem _ (mem_ratReals.2 ⟨2, by norm_num⟩) hε)
    (Subfield.add_mem _ (Subfield.one_mem _)
      (Subfield.mul_mem _ (mem_ratReals.2 ⟨2, by norm_num⟩) hε))

namespace WeightedUnique

/-- The Unique Games conversion preserves rationality of weights for rational `δ`: squaring,
splitting and padding only multiply, divide and add the source weights and the padding mass. -/
theorem convertedBundled_allWeightsRat (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδrat : δ ∈ ratReals) (hGrat : AllWeightsRat G) :
    AllWeightsRat (convertedBundled G hG δ hδ) := by
  intro e
  have hpad : appendixPaddingMass (2 * δ) ∈ ratReals :=
    appendixPaddingMass_mem_ratReals
      (Subfield.mul_mem _ (mem_ratReals.2 ⟨2, by norm_num⟩) hδrat)
  have h2δ : (0 : ℝ) ≤ 2 * δ := by linarith
  exact WeightedGame.addPerfectMass_weight_mem_ratReals _
    (appendixPaddingMass_nonneg h2δ) (appendixPaddingMass_le_one h2δ) hpad
    (fun ei => WeightedGame.TwoToTwoSplit.splitGame_weight_mem_ratReals _ _
      (fun p => WeightedTwoToOneSquare.squareGame_weight_mem_ratReals _ hG hGrat p) ei) _

end WeightedUnique

/-! ## §5  The fallback games, and the total reduction

`weightedMainResult` is defined on every instance: outside `NonDegenerate` it emits one of the
explicit games of `UniqueGames.DKKMS.MainResult.Fallback`, and `WeightedUnique.uniqueReduction`
emits `trivialWeightedBundledGame` when its input is not `IsDTo1 2`.  These games have weights `1`
or `1/m`. -/

theorem trivialWeightedBundledGame_allWeightsRat :
    AllWeightsRat trivialWeightedBundledGame := fun _ => Subfield.one_mem _

theorem perfectProjectionBundledGame_allWeightsRat (m : ℕ) [NeZero m] :
    AllWeightsRat (perfectProjectionBundledGame m) := fun _ => Subfield.one_mem _

theorem cyclicProjectionBundledGame_allWeightsRat (m : ℕ) [NeZero m] :
    AllWeightsRat (cyclicProjectionBundledGame m) := fun _ =>
  Subfield.inv_mem _ (natCast_mem_ratReals m)

namespace WeightedUnique

/-- For rational `δ`, `uniqueReduction` preserves all-rational weights, including in the degenerate
case. -/
theorem uniqueReduction_allWeightsRat {δ : ℝ} (hδ : 0 ≤ δ) (hδrat : δ ∈ ratReals)
    (G : WeightedBundledGame) (hGrat : AllWeightsRat G) :
    AllWeightsRat (uniqueReduction δ hδ G) := by
  rw [uniqueReduction]
  split
  · exact convertedBundled_allWeightsRat G ‹_› hδ hδrat hGrat
  · exact trivialWeightedBundledGame_allWeightsRat

end WeightedUnique

/-! ## §6  The padding parameter can be taken rational

`WeightedUnique.weightedCorollaryUG` runs the reduction at `δ := ε / 6` for the real target
soundness `ε`, and that `δ` is irrational when `ε` is.  But `δ` need not be `ε / 6`:

* on the NO side, `WeightedBundledGame.No` is an upper bound on the value, so monotone in the
  threshold (`no_mono`), and `No (6δ)` with `6δ ≤ ε` gives `No ε`;
* on the YES side the conversion outputs `Yes (1/2)` for every `δ`;
* `weightedMainResult` holds for every `δ > 0`, and a smaller `δ` is a stronger promise on the
  2-to-1 game.

So any rational `δ ∈ (0, ε/6]` works, and `exists_rat_padding` provides one. -/

/-- `WeightedBundledGame.No` is monotone in its threshold: `No a` and `a ≤ b` give `No b`. -/
theorem WeightedBundledGame.no_mono {G : WeightedBundledGame} {a b : ℝ} (hab : a ≤ b)
    (h : G.No a) : G.No b := fun c => (h c).trans hab

/-- For `ε > 0` there is a rational `δ > 0` with `6δ ≤ ε`. -/
theorem exists_rat_padding {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ 6 * (δ : ℝ) ≤ ε := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 6 by linarith)
  exact ⟨δ, by exact_mod_cast hδ0, by linarith⟩

/-- **`weightedCorollaryUG` at a rational padding parameter.**  The conclusion of
`WeightedUnique.weightedCorollaryUG`, with a rational padding parameter `δ`, `0 < δ`, `6δ ≤ ε`,
exhibited.

The reduction is quantified existentially, as in `GapReduces`, so the statement does not say that
the emitted games have rational weights; it provides the rational `δ` that
`uniqueReduction_allWeightsRat` needs. -/
theorem weightedCorollaryUG_rat (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ 6 * (δ : ℝ) ≤ ε ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
      GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε) := by
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, hmain⟩ := weightedMainResult s hs1 (δ : ℝ) hδR
  refine ⟨δ, hδ0, hδε, ε₀, hε₀, sA, ?_⟩
  have hconvert := WeightedUnique.twoToOneToUniqueReduction sA (δ : ℝ) hδR.le
  obtain ⟨f, hfy, hfn⟩ := hmain.trans hconvert
  refine ⟨f, hfy, fun I hI => ?_⟩
  obtain ⟨hsA, hU, hno⟩ := hfn I hI
  exact ⟨hsA, hU, WeightedBundledGame.no_mono hδε hno⟩

/-! ## §7  Rational restriction parameter and the reduction statements -/

namespace ThreeLin

open ConstantRegime Grassmann.Pseudorandom

/-- The soundness of the folded game with a rational restriction parameter: for `s < 1` and every
`δ > 0` there is `ℓ₀` such that for `ell ≥ ℓ₀` there is `k₀` such that for `k ≥ k₀` some
`β ∈ (0, 1] ∩ ℚ` makes every assignment of the folded game of every instance with
`satFrac ≤ s`, `k³ ≤ n`, `ell + 2 < k` have value at most `δ + 2^{ell+2}/2^k`.

The parameter is `β := T/k` with rational `T` (`exists_rat_target_of_exp_lt`).  This restates
`foldedGame_soundness_ratBeta` of `UniqueGames.DKKMS.MainResult.Section53` with `β ∈ ratReals`. -/
theorem foldedGame_soundness_rat (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ β : ℝ, β ∈ ratReals ∧ ∃ hβ : 0 < β ∧ β ≤ 1,
        ∀ I : BundledThreeLin, (∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s) →
          ∀ (hne : (legitTuples I.inst k).Nonempty) (_hsize : k ^ 3 ≤ I.n)
            (hell : ell ≤ k) (hlk : ell + 2 < k)
            (c : (foldedGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk).Assignment),
            (foldedGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk).value c
              ≤ δ + (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
  intro δ hδ
  obtain ⟨ℓ₀, hl⟩ := foldedGame_soundness_ratBeta s hs1 δ hδ
  refine ⟨ℓ₀, fun ell hell₀ => ?_⟩
  obtain ⟨k₀, hk⟩ := hl ell hell₀
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨β, ⟨b, hb⟩, hβ, hmain⟩ := hk k hk₀
  exact ⟨β, mem_ratReals.2 ⟨b, hb.symm⟩, hβ, hmain⟩

end ThreeLin

/-! ### A gap reduction that also certifies rational weights -/

/-- `GapReduces` with a map `f` all of whose outputs have rational weights: `f` sends YES instances
to games satisfying `ty` and NO instances to games satisfying `tn`. -/
def GapReducesRat {S : Type*} (sy sn : S → Prop)
    (ty tn : WeightedBundledGame → Prop) : Prop :=
  ∃ f : S → WeightedBundledGame,
    (∀ s, AllWeightsRat (f s)) ∧ (∀ s, sy s → ty (f s)) ∧ (∀ s, sn s → tn (f s))

theorem GapReducesRat.gapReduces {S : Type*} {sy sn : S → Prop}
    {ty tn : WeightedBundledGame → Prop} (h : GapReducesRat sy sn ty tn) :
    GapReduces sy sn ty tn := by
  obtain ⟨f, _, hy, hn⟩ := h
  exact ⟨f, hy, hn⟩

/-- Composing with `WeightedUnique.uniqueReduction` at a rational parameter preserves rationality
of the weights. -/
theorem GapReducesRat.trans_uniqueReduction {S : Type*} {sy sn : S → Prop}
    {ty tn : WeightedBundledGame → Prop} {ty' tn' : WeightedBundledGame → Prop}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδrat : δ ∈ ratReals)
    (h : GapReducesRat sy sn ty tn)
    (hy : ∀ G, ty G → ty' (WeightedUnique.uniqueReduction δ hδ G))
    (hn : ∀ G, tn G → tn' (WeightedUnique.uniqueReduction δ hδ G)) :
    GapReducesRat sy sn ty' tn' := by
  obtain ⟨f, hrat, hfy, hfn⟩ := h
  refine ⟨fun s => WeightedUnique.uniqueReduction δ hδ (f s), ?_, ?_, ?_⟩
  · exact fun s => WeightedUnique.uniqueReduction_allWeightsRat hδ hδrat _ (hrat s)
  · exact fun s hs => hy _ (hfy s hs)
  · exact fun s hs => hn _ (hfn s hs)

/-! ### The 2-to-1 reduction with rational weights, and the shape of its map

`weightedMainResultOn_rat` is `weightedMainResultOn` with `foldedGame_soundness` replaced by
`foldedGame_soundness_rat`, and the rationality of the weights proved by
`foldedBundled_allWeightsRat` in the main case and by the fallback lemmas in the degenerate one.

Since `GapReducesRat` quantifies the map existentially, its statement carries no size
information about the emitted games.  `weightedMainResultOn_ratShape` therefore records, as one
more conjunct, which game the map emits: `FoldedShape`, a structural rather than numeric
statement.  `RoundedChain.exists_pow_bound_of_foldedShape` turns it into a numeric bound using the
size bounds `UniqueGames.DKKMS.DenominatorSize.foldedBundled_nE_le` and
`UniqueGames.DKKMS.FoldedVertexCount.card_foldedVertex_le_poly`, which are proved in modules that
import this one. -/

/-- **The shape of the map of the 2-to-1 reduction.**  There are `ell ≥ 2` and `β ∈ [0, 1]`, chosen
before the instance, with `ell + 2 < k`, such that on every instance `I` satisfying
`NonDegenerate k I` the map `f` is the folded game `ThreeLin.foldedBundled` at `ell`, `k`, `β`,
and on every other instance `nE`, `nA` and `sA` of `f I` are at most `D`.

There is no clause for `nB`: `foldedBundled.nB` is at least `2^{n - (ell - 1)}`
(`UniqueGames.DKKMS.DenominatorSize.two_pow_le_foldedBundled_nB`), and it does not affect the
emitted Unique Game, whose two vertex counts are both the source's `nA` plus one
(`DenominatorSize.convertedBundled_nB_eq`). -/
def FoldedShape (k D : ℕ) (f : BundledThreeLin → WeightedBundledGame) : Prop :=
  ∃ (ell : ℕ) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hell : ell ≤ k) (hlk : ell + 2 < k),
    2 ≤ ell ∧
    (∀ (I : BundledThreeLin) (h : NonDegenerate k I),
        f I = ThreeLin.foldedBundled I.regular.thin h0 h1 h.1 hell hlk) ∧
      ∀ I : BundledThreeLin, ¬ NonDegenerate k I →
        (f I).nE ≤ D ∧ (f I).nA ≤ D ∧ (f I).sA ≤ D

theorem FoldedShape.mono {k D D' : ℕ} {f : BundledThreeLin → WeightedBundledGame}
    (h : FoldedShape k D f) (hD : D ≤ D') : FoldedShape k D' f := by
  obtain ⟨ell, β, h0, h1, hell, hlk, hell2, hfold, hdeg⟩ := h
  exact ⟨ell, β, h0, h1, hell, hlk, hell2, hfold,
    fun I hI => ⟨(hdeg I hI).1.trans hD, (hdeg I hI).2.1.trans hD, (hdeg I hI).2.2.trans hD⟩⟩

/-- `WeightedMainResultOnAt` with `GapReducesRat` in place of `GapReduces`: the emitted games also
have rational weights. -/
def WeightedMainResultOnRatAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧ ∃ m k : ℕ,
    0 < m ∧ (m : ℝ)⁻¹ ≤ δ ∧
    GapReducesRat (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
      (fun I => Gap3LinNo s I ∧ NonDegenerate k I)
      (fun G : WeightedBundledGame =>
        G.sA = 2 * m ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = 2 * m ∧ G.IsDTo1 2 ∧ G.No δ)

/-- The folded presentation with its rational restriction parameter exposed. -/
def RationalFoldedShape (k D : ℕ) (f : BundledThreeLin → WeightedBundledGame) : Prop :=
  13 ≤ k ∧ ∃ (ell : ℕ) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
      (hell : ell ≤ k) (hlk : ell + 2 < k),
    β ∈ ratReals ∧ 2 ≤ ell ∧
    (∀ (I : BundledThreeLin) (h : NonDegenerate k I),
      f I = ThreeLin.foldedBundled I.regular.thin h0 h1 h.1 hell hlk) ∧
    ∀ I : BundledThreeLin, ¬NonDegenerate k I →
      (f I).nE ≤ D ∧ (f I).nA ≤ D ∧ (f I).sA ≤ D

/-- The rational weighted main result with the reduction map and its folded shape exposed. -/
def WeightedMainResultOnRatShapeAt (s : ℝ)
    (shape : ℕ → ℕ → (BundledThreeLin → WeightedBundledGame) → Prop := FoldedShape) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧ ∃ m k : ℕ,
    0 < m ∧ (m : ℝ)⁻¹ ≤ δ ∧
    ∃ f : BundledThreeLin → WeightedBundledGame,
      shape k 1 f ∧ (∀ I, AllWeightsRat (f I)) ∧
      (∀ I, Gap3LinYes ε₀ I ∧ NonDegenerate k I →
        (f I).sA = 2 * m ∧ (f I).IsDTo1 2 ∧ (f I).AlmostPerfect δ ∧ (f I).Yes (1 - δ)) ∧
      (∀ I, Gap3LinNo s I ∧ NonDegenerate k I →
        (f I).sA = 2 * m ∧ (f I).IsDTo1 2 ∧ (f I).No δ)

open Classical in
/-- The guarantees of `weightedMainResultOn` (`UniqueGames.DKKMS.MainResult.Weighted`), together
with rational weights for every output and the `FoldedShape` of the map.  Soundness comes from
`ThreeLin.foldedGame_soundness_rat`. -/
theorem weightedMainResultOn_rationalFoldedShape (s : ℝ) (hs1 : s < 1) :
    WeightedMainResultOnRatShapeAt s RationalFoldedShape := by
  classical
  intro δ hδ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 / δ < (2 : ℝ) ^ t :=
    pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨ℓ₀, hl⟩ := ThreeLin.foldedGame_soundness_rat s hs1 (δ / 2) (by linarith)
  obtain ⟨k₀, hk⟩ := hl (max (max ℓ₀ 2) (t + 1))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  -- `k` must exceed the threshold of the soundness lemma and `ℓ+2`, and make the discarded mass
  -- small
  obtain ⟨n', hn'⟩ : ∃ n : ℕ,
      (2 : ℝ) ^ (max (max ℓ₀ 2) (t + 1) + 2) * 2 / δ < 2 ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  let n := max n' 13
  have hn := hn'.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (le_max_left n' 13))
  obtain ⟨β, hβrat, hβ, hmain⟩ := hk (max (max k₀ (max (max ℓ₀ 2) (t + 1) + 3)) n)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C, hCpos, hdeg⟩ := exists_tupleDeg_bound
    (max (max k₀ (max (max ℓ₀ 2) (t + 1) + 3)) n)
  set ell := max (max ℓ₀ 2) (t + 1) with hell_def
  set k := max (max k₀ (ell + 3)) n with hk_def
  -- `2 ≤ ell`, not only `1 ≤ ell` (as `FoldedShape` requires), so that the `B`-side windows have
  -- positive dimension `ell - 1`.  This is compatible with choosing `k` afterwards as
  -- `max (max k₀ (ell + 3)) n`, since every constraint on `ell` is an upper bound in terms of `k`.
  have hell2 : 2 ≤ ell := by omega
  have hell1 : 1 ≤ ell := by omega
  have hlk : ell + 2 < k := by
    have : ell + 3 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hell_le : ell ≤ k := by omega
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  -- the discarded mass is at most `δ/2`
  have htail : (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ δ / 2 := by
    have hnk : (2 : ℝ) ^ n ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) le_rfl)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have : (2 : ℝ) ^ (ell + 2) * 2 / δ < 2 ^ k := lt_of_lt_of_le hn hnk
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hmpos : 0 < 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
    have : (2 : ℝ) ^ (ell + 2) / 2 ^ k < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) hlk
    linarith
  set m := 2 ^ (ell - 1) with hm_def
  have hmnat : 0 < m := by simp [m]
  have htell : t ≤ ell - 1 := by omega
  have htm : (2 : ℝ) ^ t ≤ m := by
    rw [hm_def, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) htell
  have hmδ : (m : ℝ)⁻¹ ≤ δ := by
    have h1m : 1 / δ < (m : ℝ) := ht.trans_le htm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hmnat
    rw [inv_le_iff_one_le_mul₀' hmreal]
    rw [div_lt_iff₀ hδ] at h1m
    linarith
  have hsA : 2 ^ ell = 2 * m := by
    calc
      2 ^ ell = 2 ^ (ell - 1 + 1) := by rw [Nat.sub_add_cancel hell1]
      _ = 2 ^ (ell - 1) * 2 := by rw [pow_succ]
      _ = 2 * m := by rw [hm_def, mul_comm]
  let εraw := δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) / (C * k)
  let ε₀ := min εraw ((1 - s) / 2)
  have hεraw : 0 < εraw := by
    dsimp [εraw]
    positivity
  have hεgap : 0 < (1 - s) / 2 := by linarith
  have hε₀ : 0 < ε₀ := lt_min hεraw hεgap
  have hε₀raw : ε₀ ≤ εraw := min_le_left _ _
  have hε₀gap : ε₀ < 1 - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε₀, hε₀, hε₀gap, m, k, hmnat, hmδ, ?_⟩
  refine ⟨fun I => if h : NonDegenerate k I then
      ThreeLin.foldedBundled I.regular.thin hβ.1.le hβ.2 h.1 hell_le hlk
    else trivialWeightedBundledGame, ?_, ?_, ?_, ?_⟩
  · -- the shape of the map
    have hk13 : 13 ≤ k := (le_max_right n' 13).trans (le_max_right _ _)
    refine ⟨hk13, ell, β, hβ.1.le, hβ.2, hell_le, hlk, hβrat, hell2,
      fun I h => ?_, fun I h => ?_⟩
    · simp only []
      rw [dite_eq_left h]
    · simp only []
      rw [dite_eq_right h]
      exact ⟨le_rfl, le_rfl, le_rfl⟩
  · -- all weights rational
    intro I
    simp only []
    split
    · exact ThreeLin.foldedBundled_allWeightsRat _ _ _ _ _ _ hβrat
    · exact trivialWeightedBundledGame_allWeightsRat
  · -- YES
    rintro I ⟨⟨α, hsat⟩, hnd⟩
    simp only []
    rw [dite_eq_left hnd]
    have hgood : 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k
        ≤ ThreeLin.goodMass I.inst β ell k :=
      ThreeLin.one_sub_le_goodMass hβ.1.le hβ.2 hnd.1 hell_le
    have hgpos : 0 < ThreeLin.goodMass I.inst β ell k := by linarith
    have hdegI : ∀ e : Fin I.m, (ThreeLin.tupleDeg I.inst k e : ℝ)
        * (Fintype.card (Fin I.m) : ℝ)
        ≤ C * k * ((ThreeLin.legitTuples I.inst k).card : ℝ) := by
      intro e
      rw [Fintype.card_fin]
      exact hdeg I e
    have hparam : ε₀ * C * k / ThreeLin.goodMass I.inst β ell k ≤ δ := by
      rw [div_le_iff₀ hgpos]
      calc
        ε₀ * C * k ≤ εraw * C * k := by
          gcongr
        _ = δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) := by
          dsimp [εraw]
          field_simp
        _ ≤ δ * ThreeLin.goodMass I.inst β ell k := by nlinarith
    have hlossδ : (∑ e ∈ ThreeLin.unsatEqs I.inst α, (ThreeLin.tupleDeg I.inst k e : ℝ))
        / (((ThreeLin.legitTuples I.inst k).card : ℝ) * ThreeLin.goodMass I.inst β ell k)
        ≤ δ := by
      exact (ThreeLin.completeness_loss_le (β := β) hnd.1 hsat (by positivity)
        hCpos.le hgpos hdegI).trans hparam
    refine ⟨hsA, ThreeLin.foldedBundled_isDTo1 _ _ _ _ _ _ hell1, ?_, ?_⟩
    · -- the `AlmostPerfect` clause
      exact ThreeLin.foldedBundled_almostPerfect I.regular.thin hβ.1.le hβ.2 hnd.1 hell_le hlk α
        (le_trans (ThreeLin.sum_weight_classUnassignable_le I.regular.thin hβ.1.le hβ.2
          hnd.1 hell_le hlk α) hlossδ)
    · -- and the value clause
      refine ThreeLin.foldedBundled_yes _ _ _ _ _ _ (t := 1 - δ)
        (c := ThreeLin.completenessAssignment I.regular.thin hβ.1.le hβ.2 hnd.1 hell_le hlk α) ?_
      refine le_trans ?_ (ThreeLin.foldedGame_completeness_of_degBound I.regular.thin hβ.1.le
        hβ.2 hnd.1 hell_le hlk hsat (by positivity) hCpos.le hdegI)
      linarith
  · -- NO
    rintro I ⟨hno, hnd⟩
    simp only []
    rw [dite_eq_left hnd]
    refine ⟨hsA, ThreeLin.foldedBundled_isDTo1 _ _ _ _ _ _ hell1, ?_⟩
    refine ThreeLin.foldedBundled_no _ _ _ _ _ _ fun c => ?_
    have := hmain I hno hnd.1 hnd.2 hell_le hlk c
    linarith

theorem weightedMainResultOn_ratShape (s : ℝ) (hs1 : s < 1) :
    WeightedMainResultOnRatShapeAt s := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hgap, m, k, hm, hmδ, f, hshape, hrat, hyes, hno⟩ :=
    weightedMainResultOn_rationalFoldedShape s hs1 δ hδ
  obtain ⟨_, ell, β, h0, h1, hell, hlk, _, hell2, hfold, hfallback⟩ := hshape
  exact ⟨ε₀, hε₀, hgap, m, k, hm, hmδ, f,
    ⟨ell, β, h0, h1, hell, hlk, hell2, hfold, hfallback⟩, hrat, hyes, hno⟩

/-- `weightedMainResultOn` with rational weights: `weightedMainResultOn_ratShape` with the
`FoldedShape` conjunct dropped and the map bundled into `GapReducesRat`. -/
theorem weightedMainResultOn_rat (s : ℝ) (hs1 : s < 1) : WeightedMainResultOnRatAt s := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hεgap, m, k, hm, hmδ, f, -, hrat, hy, hn⟩ :=
    weightedMainResultOn_ratShape s hs1 δ hδ
  exact ⟨ε₀, hε₀, hεgap, m, k, hm, hmδ, f, hrat, hy, hn⟩

/-! ### The total reduction and the Unique Games corollary

The same for `weightedMainResult` and for `WeightedUnique.weightedCorollaryUG` (the Unique Games
corollary of Section 1.5 of DKKMS).  The first only has to treat the two explicit fallback games;
the second is `GapReducesRat.trans_uniqueReduction` applied to `WeightedUnique.convertedBundled_yes`
and `_no`, as in `WeightedUnique.twoToOneToUniqueReduction`. -/

/-- `WeightedMainResultStatementAt` with `GapReducesRat` in place of `GapReduces`: the emitted games
also have rational weights. -/
def WeightedMainResultStatementRatAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
    GapReducesRat (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ)

/-- `WeightedMainResultStatementRatAt` with the map exposed and its `FoldedShape` recorded, for
some constant `D`.  In the main theorem `D` is the alphabet parameter `m`: the two fallback games
have `nA = 1` and `nE ∈ {1, m}`. -/
def WeightedMainResultStatementRatShapeAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA k D : ℕ,
    ∃ f : BundledThreeLin → WeightedBundledGame,
      FoldedShape k D f ∧ (∀ I, AllWeightsRat (f I)) ∧
      (∀ I, Gap3LinYes ε₀ I →
        (f I).sA = sA ∧ (f I).IsDTo1 2 ∧ (f I).AlmostPerfect δ ∧ (f I).Yes (1 - δ)) ∧
      (∀ I, Gap3LinNo s I → (f I).sA = sA ∧ (f I).IsDTo1 2 ∧ (f I).No δ)

open Classical in
/-- `weightedMainResult` with rational weights and the shape of its map, on all source instances.
In the degenerate case the map emits `perfectProjectionBundledGame` or
`cyclicProjectionBundledGame`, whose weights are `1` and `1/m` and whose size fields are at most
`m`. -/
theorem weightedMainResult_ratShape (s : ℝ) (hs1 : s < 1) :
    WeightedMainResultStatementRatShapeAt s := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hεgap, m, k, hm, hmδ, f, hshape, hfrat, hfy, hfn⟩ :=
    weightedMainResultOn_ratShape s hs1 δ hδ
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine ⟨ε₀, hε₀, 2 * m, k, 2 * m, ?_⟩
  refine ⟨fun I => if hnd : NonDegenerate k I then f I
    else if hy : Gap3LinYes ε₀ I then perfectProjectionBundledGame m
    else cyclicProjectionBundledGame m, ?_, ?_, ?_, ?_⟩
  · -- the shape of the composite map
    obtain ⟨ell, β, h0, h1, hell, hlk, hell2, hfold, -⟩ := hshape
    refine ⟨ell, β, h0, h1, hell, hlk, hell2, fun I h => ?_, fun I h => ?_⟩
    · simp only [h, ↓reduceDIte]
      exact hfold I h
    · simp only [h, ↓reduceDIte]
      by_cases hy : Gap3LinYes ε₀ I
      · simp only [hy, ↓reduceDIte]
        refine ⟨?_, ?_, le_rfl⟩
        · show (1 : ℕ) ≤ 2 * m
          omega
        · show (1 : ℕ) ≤ 2 * m
          omega
      · simp only [hy, ↓reduceDIte]
        refine ⟨?_, ?_, le_rfl⟩
        · show m ≤ 2 * m
          omega
        · show (1 : ℕ) ≤ 2 * m
          omega
  · intro I
    by_cases hnd : NonDegenerate k I
    · simp only [hnd, ↓reduceDIte]
      exact hfrat I
    · by_cases hy : Gap3LinYes ε₀ I
      · simp only [hnd, hy, ↓reduceDIte]
        exact perfectProjectionBundledGame_allWeightsRat m
      · simp only [hnd, hy, ↓reduceDIte]
        exact cyclicProjectionBundledGame_allWeightsRat m
  · intro I hy
    by_cases hnd : NonDegenerate k I
    · simp only [hnd, ↓reduceDIte]
      exact hfy I ⟨hy, hnd⟩
    · simp only [hnd, hy, ↓reduceDIte]
      refine ⟨rfl, perfectProjectionBundledGame_isDTo1 m,
        perfectProjectionBundledGame_almostPerfect m hδ.le, ?_⟩
      obtain ⟨c, hc⟩ := perfectProjectionBundledGame_yes m
      exact ⟨c, by linarith⟩
  · intro I hno
    by_cases hnd : NonDegenerate k I
    · simp only [hnd, ↓reduceDIte]
      exact hfn I ⟨hno, hnd⟩
    · have hnotYes : ¬ Gap3LinYes ε₀ I := by
        rintro ⟨x, hx⟩
        have hnx := hno x
        linarith
      simp only [hnd, hnotYes, ↓reduceDIte]
      refine ⟨rfl, cyclicProjectionBundledGame_isDTo1 m, ?_⟩
      intro c
      exact (cyclicProjectionBundledGame_no m c).trans hmδ

/-- `weightedMainResult` with rational weights: `weightedMainResult_ratShape` with the `FoldedShape`
conjunct dropped and the map bundled into `GapReducesRat`. -/
theorem weightedMainResult_rat (s : ℝ) (hs1 : s < 1) : WeightedMainResultStatementRatAt s := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, sA, k, D, f, -, hrat, hy, hn⟩ := weightedMainResult_ratShape s hs1 δ hδ
  exact ⟨ε₀, hε₀, sA, f, hrat, hy, hn⟩

/-- **`WeightedUnique.weightedCorollaryUG` with rational weights.**  For `s < 1` and `ε > 0` there
is a rational padding parameter `δ` with `0 < δ`, `6δ ≤ ε`, and the Unique Games corollary of
Section 1.5 of DKKMS (the 2-to-1 reduction `weightedMainResult`, the common-alphabet square, the
split into two matchings, and the padding) gives a reduction from `Gap3Lin` to weighted Unique
Games all of whose weights are rational, at completeness `1/2` and soundness `ε`.

The two ingredients are a rational `β` (from a rational target `T`,
`UniqueGames.DKKMS.exists_rat_target_of_exp_lt`) and a rational padding parameter `δ`
(`WeightedBundledGame.no_mono`). -/
theorem weightedCorollaryUG_ratWeights (s : ℝ) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ 6 * (δ : ℝ) ≤ ε ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
      GapReducesRat (Gap3LinYes ε₀) (Gap3LinNo s)
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
        (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε) := by
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_padding hε
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  obtain ⟨ε₀, hε₀, sA, hmain⟩ := weightedMainResult_rat s hs1 (δ : ℝ) hδR
  refine ⟨δ, hδ0, hδε, ε₀, hε₀, sA, ?_⟩
  refine hmain.trans_uniqueReduction hδR.le (ratCast_mem_ratReals δ) ?_ ?_
  · rintro G ⟨hsA, hG, _, hy⟩
    simp only [WeightedUnique.uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, WeightedUnique.convertedBundled_isUniqueGame G hG _ hδR.le,
      WeightedUnique.convertedBundled_yes G hG _ hδR.le hy⟩
  · rintro G ⟨hsA, hG, hn⟩
    simp only [WeightedUnique.uniqueReduction, dite_eq_left hG]
    exact ⟨hsA, WeightedUnique.convertedBundled_isUniqueGame G hG _ hδR.le,
      WeightedBundledGame.no_mono hδε (WeightedUnique.convertedBundled_no G hG _ hδR.le hn)⟩

end UniqueGames.DKKMS

end
