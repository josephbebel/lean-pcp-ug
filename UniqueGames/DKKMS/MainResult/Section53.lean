import UniqueGames.DKKMS.Soundness.FoldedBridge
import UniqueGames.DKKMS.Completeness.EdgeLabels

/-!
# DKKMS Section 5.3: putting the reduction together

Section 5.3 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?", reads:

> Fix `δ > 0`.  For this `δ`, [the paper's main hypothesis] guarantees a global linear function as
> long as `ℓ` and `k` are large enough … We choose `k` large enough so that soundness holds, and
> then choose the completeness parameter `ε` in the initial 3-Lin instance small enough so that
> `1-kε ≥ 1-δ`, so completeness holds as well.  The reduction from the 3-Lin instance to
> `G_folded` together with the completeness and soundness lemmas prove [the main theorem].

The main hypothesis is `MainHypothesis` (Section 3.3), the completeness and soundness lemmas are
those of Sections 5.1 and 5.2, and the main theorem is `MainResultStatement` (Section 1.2).

This file proves the soundness half of that paragraph: `foldedGame_soundness` says that if the
source `3`-Lin instance has no assignment satisfying more than an `s` fraction of its equations,
then no assignment to `G_folded` has value more than `δ + 2^{ℓ+2}/2^k`.  It also states the
completeness lemma in the form the main theorem uses (`foldedGame_completeness_of_satFrac`,
`foldedGame_completeness_of_degBound`), and shows that the folded left vertex set is finite.

The soundness proof composes two results:

* `UniqueGames.DKKMS.Soundness.FoldedBridge` turns a folded-game assignment into invariant
  unfolded tables and compares their values, paying for the discarded edge mass;
* `Soundness.lem_s` (the soundness lemma of Section 5.2) converts sufficiently large unfolded
  acceptance into a source assignment beating `s`, contradicting the satisfaction bound.

`Soundness.lem_s` uses the main hypothesis on the Grassmann agreement test, which is proved as
`UniqueGames.DKKMS.mainHypothesis` from the Grassmann expansion theorem of Khot–Minzer–Safra and
the shortcode argument of Barak–Kothari–Steurer (`UniqueGames.BKS.mainHypothesis`).

The term `2^{ℓ+2}/2^k` accounts for conditioning the edge distribution on `L ∩ H_U = {0}` and
renormalizing the surviving mass.  Since `lem_s` fixes `ell` before choosing large `k`, this term
tends to zero in the stated regime.

## Weighted and unweighted forms of the main result

The completeness theorem below comes from `UniqueGames.DKKMS.Completeness.EdgeLabels`.  Its
deletion estimates concern edge mass.  This differs from the vertex-fraction condition in the
unweighted `BundledGame.AlmostPerfect`: `BundledGame.exists_padB_almostPerfect` satisfies that
condition by padding the B side with isolated vertices and deleting all A vertices.  That padding
preserves value but does not identify vertex fraction with weighted edge mass.

The finite endpoint and alphabet equivalences here and in `UniqueGames.DKKMS.Reduction.Alphabet`
provide indexing by `Fin`.  Converting the weighted edge distribution to a uniform simple-edge
distribution is a separate step: a `Finset (A × B)` cannot represent multiplicities by repeated
edges, and blowing up vertices allows copies to receive different labels, so soundness requires a
comparison argument.  `UniqueGames.DKKMS.exists_bundledGame_of_weightedBundled` (in
`UniqueGames.DKKMS.Applications.Unweighted`) gives a transfer preserving completeness with an
additive soundness loss, using `UniqueGames.DKKMS.Applications.Blowup` and the quasirandom
set-system result `UniqueGames.DKKMS.exists_quasirandomBlowup`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

namespace ThreeLin

/-! ## `Ã` is a finite type

The `AlmostPerfect` clause of the main theorem is about a fraction of the vertices, so it can only
be stated once the folded left vertex set is finite.  It is: an `A`-vertex is determined by its
tuple and its subspace (every other field is a `Prop`), both of which range over finite types, and
`Ã` is a quotient of that.
-/

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ}

omit [Fintype ι] in
instance instFiniteAVertex [Finite E] [Finite (Space ι)] : Finite (AVertex inst k ell) := by
  classical
  have : Finite (Submodule F2 (Space ι)) :=
    Finite.of_injective (fun p : Submodule F2 (Space ι) => (p : Set (Space ι)))
      SetLike.coe_injective
  exact Finite.of_injective (fun a : AVertex inst k ell => (a.U, a.L))
    fun a b h => AVertex.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)

omit [Fintype ι] in
/-- **`Ã` is finite.**  A quotient of a finite type. -/
instance instFiniteFoldedVertex [Finite E] [Finite (Space ι)] {hthin : inst.PairwiseThin} :
    Finite (FoldedVertex hthin k ell) := by
  unfold FoldedVertex
  infer_instance

omit [Fintype ι] in
/-- **The `A` side is indexed by `Fin nA`.**  With `bVertexEquivFin` (in
`UniqueGames.DKKMS.Reduction.Alphabet`) this gives the vertex indexing of the reindexed game
`foldedBundled`. -/
noncomputable def foldedVertexEquivFin [Finite E] [Finite (Space ι)]
    {hthin : inst.PairwiseThin} :
    FoldedVertex hthin k ell ≃ Fin (Nat.card (FoldedVertex hthin k ell)) := by
  classical
  haveI : Fintype (FoldedVertex hthin k ell) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card (α := FoldedVertex hthin k ell)).symm

/-! ## Soundness -/

/-- **`foldedGame_soundness` with a rational restriction parameter.**

The statement of `foldedGame_soundness` (see its docstring) with one conjunct added: the `β` it
produces is rational.  The proof uses `Soundness.lem_s_rat` in place of `Soundness.lem_s`;
`foldedGame_soundness` is derived from this statement by dropping the conjunct.

`UniqueGames.DKKMS.TheoremB.RationalWeights` uses this: every weight of `G_folded` is a field
expression in `β` and in cardinalities, so a rational `β` makes every weight rational. -/
theorem foldedGame_soundness_ratBeta (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ β : ℝ, (∃ b : ℚ, β = (b : ℝ)) ∧ ∃ hβ : 0 < β ∧ β ≤ 1,
        ∀ I : BundledThreeLin, (∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s) →
          ∀ (hne : (legitTuples I.inst k).Nonempty) (_hsize : k ^ 3 ≤ I.n)
            (hell : ell ≤ k) (hlk : ell + 2 < k)
            (c : (foldedGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk).Assignment),
            (foldedGame I.regular.thin β hβ.1.le hβ.2 hne hell hlk).value c
              ≤ δ + (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
  intro δ hδ
  obtain ⟨ℓ₀, hl⟩ := lem_s_rat s hs1 δ hδ
  refine ⟨ℓ₀, fun ell hell₀ => ?_⟩
  obtain ⟨k₀, hk⟩ := hl ell hell₀
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨β, hβrat, hβ0, hβ1, hmain⟩ := hk k hk₀
  refine ⟨β, hβrat, ⟨hβ0, hβ1⟩, ?_⟩
  intro I hno hne hsize hell hlk c
  by_contra hcon
  push Not at hcon
  -- the unfolded value of the unfolded tables is then at least `δ`
  have hbr := value_le_unfoldedValue_add (inst := I.inst) (ell := ell) (k := k)
    (hthin := I.regular.thin) (β := β) (h0 := hβ0.le) (h1 := hβ1)
    (hne := hne) (hell := hell) (hlk := hlk) c
  have hval : δ ≤ unfoldedValue I.inst β ell k
      (unfoldTable I.regular.thin c.labelA) (bTable c.labelB) := by linarith
  -- so the soundness lemma produces an assignment beating `s`, contradicting the NO promise
  obtain ⟨x, hx⟩ := hmain I hne hsize (unfoldTable I.regular.thin c.labelA) (bTable c.labelB)
    (fun _ => foldedWindowTable I.regular.thin c.labelA)
    (fun U hU p hp L hL hdisj =>
      foldedWindowTable_eq_unfoldTable c.labelA {
        card := card_of_mem_legitTuples hU
        legit := legit_of_mem_legitTuples hU
        legitB := legitB_of_mem_legitTuples hU
        le := hL.trans (coordSpace_restrictVars_le
          (validRestriction_of_restrictionWeight_ne_zero hp))
        inf := hdisj })
    (fun U _ => isInvariant_unfoldTable c.labelA U) hval
  exact absurd (hno x) (not_le.2 hx)

/-- **The soundness of the reduction, on `G_folded`.**  Let `s < 1` and `δ > 0`.  For all large
enough `ℓ` and then `k` there is a restriction parameter `0 < β ≤ 1` such that, for every source
`3`-Lin instance `I` with `satFrac ≤ s` for every assignment and `k³ ≤ I.n`, every assignment to
`G_folded` has value at most `δ + 2^{ℓ+2}/2^k`.

The quantifier order is that of the soundness lemma (`∀δ ∃ℓ₀ ∀ℓ ∃k₀ ∀k ∃β ∀I`), with the instance
quantified after `k`: over a fixed finite equation type `legitTuples inst k` is empty once
`k > |E|`, so no "for all large `k`" statement about a fixed instance has content.

`ℓ + 2 < k` is what makes `foldedGame` well defined.

`hsize : k ^ 3 ≤ I.n` is `lem_s`'s instance-size hypothesis: DKKMS assume that the source
instance is large relative to `k` (the paper's `O(k²/|X|)` bound on the illegitimate fraction).
See `UniqueGames/DKKMS/ERRATA.md` E2, hypothesis H3.  The cubic size condition makes the
legitimacy loss `241k(k-1)/(2·I.m)` decay as `O(1/k)` for regular instances, whereas a squared-size
condition only bounds it by `O(1)`. -/
theorem foldedGame_soundness (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ β : ℝ, ∃ hβ : 0 < β ∧ β ≤ 1,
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
  obtain ⟨β, -, hβ, hmain⟩ := hk k hk₀
  exact ⟨β, hβ, hmain⟩

/-! ## Completeness

The counterpart of `foldedGame_soundness`, in the form the main theorem uses: a `Gap3Lin` YES
instance gives an assignment to `G_folded` of large value.

`UniqueGames.DKKMS.Completeness.EdgeLabels` proves the bound with the loss written as
`Σ_{e ∈ Eq'} deg e`, a union bound weighted by tuple degrees.  The paper writes `kε`, which is that
sum when the degrees are equal; `IsRegular` constrains the variable degree, not the tuple degree,
so the equal-degree form is not available and the bound below takes an explicit degree bound `D`
instead.  With `D = k|𝒰|/|E|` (the value forced by `sum_tupleDeg` under equal degrees) the loss is
`kε` exactly.
-/

variable [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean
omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The failed equations are few.**  `satFrac ≥ 1-ε` bounds `|Eq'|` by `ε|E|`. -/
theorem card_unsatEqs_le {ε : ℝ} {α : Space ι} (hsat : 1 - ε ≤ inst.satFrac α) :
    ((unsatEqs inst α).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
  classical
  have hsplit : (Finset.univ.filter fun e => inst.Satisfies α e).card
      + (unsatEqs inst α).card = Fintype.card E := by
    rw [unsatEqs]
    exact Finset.card_filter_add_card_filter_not _
  have hcast : ((Finset.univ.filter fun e => inst.Satisfies α e).card : ℝ)
      + ((unsatEqs inst α).card : ℝ) = (Fintype.card E : ℝ) := by exact_mod_cast hsplit
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | hpos
  · have hz : (unsatEqs inst α).card = 0 := by omega
    rw [hz, h0]
    simp
  · have hEpos : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast hpos
    rw [satFrac, le_div_iff₀ hEpos] at hsat
    linarith

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The degree-weighted loss, bounded by `ε|E|D`.** -/
theorem sum_tupleDeg_unsatEqs_le {ε : ℝ} {α : Space ι} {k D : ℕ}
    (hsat : 1 - ε ≤ inst.satFrac α) (hD : ∀ e, tupleDeg inst k e ≤ D) :
    ∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ)
      ≤ ε * (Fintype.card E : ℝ) * (D : ℝ) := by
  classical
  have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  calc ∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ)
      ≤ ∑ _e ∈ unsatEqs inst α, (D : ℝ) :=
        Finset.sum_le_sum fun e _ => by exact_mod_cast hD e
    _ = ((unsatEqs inst α).card : ℝ) * (D : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ε * (Fintype.card E : ℝ)) * (D : ℝ) :=
        mul_le_mul_of_nonneg_right (card_unsatEqs_le hsat) hDnn

open Classical in
/-- **The completeness lemma in the form the main theorem uses.**  If `α` satisfies at least a
`1 - ε` fraction of the equations and every tuple degree is at most `D`, the completeness
assignment to `G_folded` has value at least `1 - ε|E|D/(|𝒰| · goodMass)`. -/
theorem foldedGame_completeness_of_satFrac {k : ℕ} (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) {ε : ℝ} {α : Space ι} (hsat : 1 - ε ≤ inst.satFrac α) {D : ℕ}
    (hD : ∀ e, tupleDeg inst k e ≤ D) :
    1 - ε * (Fintype.card E : ℝ) * (D : ℝ)
          / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)
      ≤ (foldedGame hthin β h0 h1 hne hell hlk).value
          (completenessAssignment hthin h0 h1 hne hell hlk α) := by
  classical
  have hpos : 0 < goodMass inst β ell k := goodMass_pos h0 h1 hne hell hlk
  have hcpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hne
  refine le_trans ?_ (foldedGame_completeness hthin h0 h1 hne hell hlk α)
  have hden : (0 : ℝ) < ((legitTuples inst k).card : ℝ) * goodMass inst β ell k :=
    mul_pos hcpos hpos
  have := div_le_div_of_nonneg_right (sum_tupleDeg_unsatEqs_le hsat hD) hden.le
  linarith [this]

/-! ## The completeness loss, in the paper's form

With the tuple-degree estimate the loss becomes `εCk/goodMass`: the paper's `kε`, up to the
estimate's constant and the renormalization by `goodMass`.  The reduction uses this form because it
lets `ε₀` be chosen from `δ`, `C` and `k` alone, before the instance is given.
-/

open Boolean
open Classical in
/-- The kept mass is at least `1 - 2^{ℓ+2}/2^k`, from `badEdgeWeight_small`. -/
theorem one_sub_le_goodMass {k : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) :
    1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ goodMass inst β ell k := by
  have hbad := badEdgeWeight_small inst β h0 h1 ell k hell
  have hsum := goodMass_add_badMass (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell
  linarith

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The completeness loss under the tuple-degree estimate.**  `Σ_{e ∈ Eq'} deg e ≤ εCk|𝒰|`, so
the loss is `εCk/goodMass`. -/
theorem sum_tupleDeg_unsatEqs_le_of_bound {k : ℕ} {ε C : ℝ} {α : Space ι}
    (hsat : 1 - ε ≤ inst.satFrac α) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hdeg : ∀ e : E, (tupleDeg inst k e : ℝ) * (Fintype.card E : ℝ)
      ≤ C * k * ((legitTuples inst k).card : ℝ)) :
    ∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ)
      ≤ ε * C * k * ((legitTuples inst k).card : ℝ) := by
  classical
  have hUnn : (0 : ℝ) ≤ ((legitTuples inst k).card : ℝ) := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0E | hEpos
  · -- no equations at all: `Eq'` is empty
    have hz : unsatEqs inst α = ∅ := by
      rw [unsatEqs, Finset.filter_eq_empty_iff]
      intro e _
      exact absurd (Fintype.card_pos_iff.2 ⟨e⟩) (by omega)
    rw [hz, Finset.sum_empty]
    positivity
  · have hE : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast hEpos
    -- each degree is at most the average bound
    have hstep : ∀ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ)
        ≤ C * k * ((legitTuples inst k).card : ℝ) / (Fintype.card E : ℝ) := by
      intro e _
      rw [le_div_iff₀ hE]
      exact hdeg e
    calc ∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ)
        ≤ ∑ _e ∈ unsatEqs inst α,
            C * k * ((legitTuples inst k).card : ℝ) / (Fintype.card E : ℝ) :=
          Finset.sum_le_sum hstep
      _ = ((unsatEqs inst α).card : ℝ)
            * (C * k * ((legitTuples inst k).card : ℝ) / (Fintype.card E : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε * (Fintype.card E : ℝ))
            * (C * k * ((legitTuples inst k).card : ℝ) / (Fintype.card E : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (card_unsatEqs_le hsat) ?_
          positivity
      _ = ε * C * k * ((legitTuples inst k).card : ℝ) := by
          field_simp

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The completeness loss, bounded by `εCk/goodMass`.**  Both YES clauses of the main theorem use
it: the value bound and the `AlmostPerfect` mass bound are bounded by the same quantity. -/
theorem completeness_loss_le {k : ℕ} {β : ℝ} (hne : (legitTuples inst k).Nonempty)
    {ε C : ℝ} {α : Space ι} (hsat : 1 - ε ≤ inst.satFrac α) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hgpos : 0 < goodMass inst β ell k)
    (hdeg : ∀ e : E, (tupleDeg inst k e : ℝ) * (Fintype.card E : ℝ)
      ≤ C * k * ((legitTuples inst k).card : ℝ)) :
    (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
        / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)
      ≤ ε * C * k / goodMass inst β ell k := by
  classical
  have hcpos : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hne
  have hden : (0 : ℝ) < ((legitTuples inst k).card : ℝ) * goodMass inst β ell k :=
    mul_pos hcpos hgpos
  have hb := div_le_div_of_nonneg_right
    (sum_tupleDeg_unsatEqs_le_of_bound hsat hε hC hdeg) hden.le
  have hrw : ε * C * k * ((legitTuples inst k).card : ℝ)
      / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)
      = ε * C * k / goodMass inst β ell k := by
    field_simp
  rwa [hrw] at hb

open Classical in
/-- **The completeness lemma with the loss in the paper's form.**  Under the tuple-degree estimate
the completeness assignment has value at least `1 - εCk/goodMass`. -/
theorem foldedGame_completeness_of_degBound {k : ℕ} (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k) {ε C : ℝ} {α : Space ι} (hsat : 1 - ε ≤ inst.satFrac α) (hε : 0 ≤ ε)
    (hC : 0 ≤ C)
    (hdeg : ∀ e : E, (tupleDeg inst k e : ℝ) * (Fintype.card E : ℝ)
      ≤ C * k * ((legitTuples inst k).card : ℝ)) :
    1 - ε * C * k / goodMass inst β ell k
      ≤ (foldedGame hthin β h0 h1 hne hell hlk).value
          (completenessAssignment hthin h0 h1 hne hell hlk α) := by
  classical
  have hpos : 0 < goodMass inst β ell k := goodMass_pos h0 h1 hne hell hlk
  refine le_trans ?_ (foldedGame_completeness hthin h0 h1 hne hell hlk α)
  linarith [completeness_loss_le (β := β) hne hsat hε hC hpos hdeg]

end ThreeLin

end UniqueGames.DKKMS
