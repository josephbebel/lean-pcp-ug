import Hardness.FourToOne.Middle.Game2a
import Hardness.FourToOne.AppendixD.GrassmannEdge
import Hardness.FourToOne.AppendixD.TwoSidedBudget
import Hardness.FourToOne.AppendixD.ColumnFibration
import Hardness.FourToOne.AppendixD.EdgeSampling
import Grassmann.EKL.RankLeOneOperator
import Grassmann.EKL.WeightedLowLevels

/-!
# Soundness of `Game2a` (TR26-179, Section 5.3)

This file formalizes Section 5.3 of TR26-179, "On the Hardness of 4-to-1 Games with Perfect
Completeness": Lemma 5.15 (§5.3.1, "preparing for Grassmann decoding",
`grassmannEqualityTest_ge`), Lemma 5.16 (§5.3.2, "invoking the Grassmann decoding theorem",
`prob_goodForms_nonempty_cond_ge`), Definition 5.17 and Proposition 5.18 (η-pruning) and
Lemma 5.19 (§5.3.3, `Game2a` soundness, `value_game2a_le_pow`).  It also proves the
`Σ`-alphabet part of Appendix D (Lemma D.6, Lemma D.8 and Theorem 3.3), on which Lemma 5.16
rests.

The vocabulary is the one set up in `Hardness.FourToOne.Middle.Game2a` (Notations
5.11-5.14): `dMid` is `𝒟_mid`, `aliceQ`/`bobQ` are the two question marginals,
`AliceTable`/`BobTable` are the partial tables and `Vrf`/`vrfProb` the verifier indicator and its
expectation.  The target is `value_game2a_le_of_forall_tables` of that module, which turns a
bound on `Vrf_{F,G}` valid for every pair of tables into a bound on `val(Game2a)`.

## Encoding decisions

* **Conditional expectations are `midCond`.**  The paper's `Vrf_{F,G}(E, A_in, *, *, *)` and its
  relatives (Notations 5.12 and 5.14) are conditional expectations of the verifier indicator
  under `𝒟_mid`.  `midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev` is `ℙ[Tgt | Ev]` under `𝒟_mid`, with the
  convention that a null condition gives `0` (the paper only defines the symbol on tuples of
  nonzero probability, so this only *totalises* the definition).  `vrfIn` and `vrfQ` are the two
  instances Section 5.3 uses.
* **`Gr(𝔽₂^E, ℓ)` is a `Finset` of ambient submodules.**  Following Remark 5.2 (and
  `Hardness.FourToOne.Middle.grContaining`), the ambient convention of
  `Hardness.FourToOne.Prelim.Ambient` makes `Gr(𝔽₂^S, ℓ)` a *predicate* on ambient submodules;
  `grAmbient`, `grEdgeAmbient` and `zoomAmbient` collect the vertices, the ordered edges and the
  zoom window `{U | Q ⊆ U ⊆ W, dim U = ℓ}` as `Finset`s, and `finsetProb` is the uniform
  probability on a `Finset` (zero on the empty one, as in `Hardness.FourToOne.unifProb`).
* **The Grassmann decoding theorem enters through Theorem 3.3** (`theorem_3_3` below), stated
  *with* a zoom-out `W`; the zoom-out-free strengthening is false
  (`UniqueGames.KMS.NoZoomOut.not_mainHypothesis_noZoomOut`).  Its constant is the parameter `C`
  of the predicate `Theorem33At C`, because that predicate is **upward closed** in `C` (a larger
  `C` weakens the conclusion) and Lemma 5.16 needs an *upper* bound on it — see the next section.

## Statement correction: Lemma 5.16 needs a link between two constants

Lemma 5.16 does not follow from Theorem 3.3 under Condition 3.9 alone.  Step 1 of the paper's
proof feeds Theorem 3.3's agreement `2^{-C₃ q₂²}` into Lemma B.5, whose threshold is
`2^{4-(ℓ₂-q₂)/2}`, so it needs `q₂ + 8 + 2 C₃ q₂² < ℓ₂`.  Table 1 supplies only `ℓ₂ ≥ C q₂²`
with `40 ≤ C`, and nothing relates Condition 3.9's `C` to Theorem 3.3's absolute constant `C₃`;
at `C = 40` — the value realised by `Hardness.FourToOne.condition39Witness` — the inequality fails
for every `C₃ ≥ 20`.  The same issue arises for Rao's constant in Lemma 4.21.  The link is
therefore an explicit hypothesis `hell₂` of `prob_goodForms_nonempty_cond_ge`, passed on through
`prob_goodForms_nonempty_ge`, `value_game2a_le_pow` and `Game2b`'s `value_game2b_le_pow`;
`bilinB5_threshold_lt` is the one-line derivation showing `hell₂` is exactly what Step 1 uses, and
`Hardness.FourToOne.exists_condition39_ell₂_gt` exhibits, for every bound, a `Condition39 40`
meeting it, so the hypothesis is satisfiable.

## Statement correction: supported Alice-tables in Lemmas 5.15 and 5.16

Both lemmas quantify over an arbitrary `AliceTable`, and over arbitrary tables they are false in
the ambient encoding.  Notation 5.13 of TR26-179 says Alice's entry `F[E, A_in, U]` *is* a
bilinear map `𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂`, but in the ambient encoding an answer is a matrix on all of
`VertexIndex V k = Fin k × V`, and `IsAliceEntry` records only `IsSymm`,
`NAESatisfyingBilin (tripledOf E)` and `bilinRankOn U ≤ 1` — none of which reads a coordinate
outside `E`, since `U ≤ 𝔽₂^{E'} ≤ 𝔽₂^E` on the support of `Game2a` (`support_game2aQuestions`)
and every triple of `tripledOf E` lies in `E`.  So an Alice-table may carry arbitrary entries off
`E × E`, `|E| = 3k` is far smaller than `|Fin k × V| = k|V|`, and:

* Lemma 5.15's right-hand side compares **whole** entries, which such entries make unequal while
  `Vrf` (which sees only `matProj E'`) stays `1`;
* Lemma 5.16's `goodForms` demands `bilinRank (bilinOfMat f) ≤ 2q₂+1` of the **ambient** rank,
  which off-`E` entries of large rank destroy while `Vrf` stays `1`.

The counterexamples are spelled out in the section header above `SupportedAlice`.  Both lemmas
therefore assume `hF : SupportedAlice F` ("every non-`nil` entry satisfies `matProj E f = f`",
the Alice-side analogue of `IsBobEntry`).  This costs nothing:
`value_game2a_le_of_forall_supported_tables` shows that bounding `Vrf` over supported tables
already bounds `val(Game2a)`, because a strategy's table may be built from the projected strategy
`y ↦ matProj E (σ y)` — exactly the normalisation `Hardness.FourToOne.Outer.matProjTable`
performs for `Game1b`.  `value_game2a_le_pow` (Lemma 5.19) is therefore stated as in the paper.

## Main results

* Definition 5.17 and Proposition 5.18 (`pruneTable`, `vrfProb_pruneTable_ge`); the Markov step
  (5.9) of the proof of Lemma 5.19 (`prob_vrfIn_ge`); the passage from Lemma 5.16 to
  Equation (5.10) (`prob_goodForms_nonempty_ge`).
* The Lemma B.5 step of Lemma 5.16 (`bilinRank_le_of_finsetProb_gt`), and Lemma B.5 with the
  codimension measured *inside* `𝔽₂^E` (`bilinRank_le_of_finsetProb_gt_coord`), which is what
  Step 1 needs: the ambient form gives only `rank h_Q ≤ 1 + 2(|ι| - 3k + q₂)`, since `W_Q` has
  codimension `q₂` in `𝔽₂^E` but `|ι| - 3k + q₂` in `𝔽₂^{Fin k × V}`.  The relative form follows
  from `prob_bilinRankOn_le_one_of_two_le` together with `codim_sup_coordSubspace_compl` and
  `bilinRankOn_sup_compl_le`, which replace `W` by `W ⊔ 𝔽₂^{Eᶜ}` — a subspace of *ambient*
  codimension `q₂` on which a form supported on `E` has the same restricted rank.
* **Equation (5.6)** (`finsetProb_le_zoomOut_ge`), from the Gaussian-binomial counts of
  `Hardness.FourToOne.Prelim.BilinearForms`: both windows are `sliceFinset`s, so
  `card_sliceFinset_eq_gauss2` turns the probability into `[n-2q, ℓ-q]/[n-q, ℓ-q]` and
  `gauss2_add_le_two_pow_mul` bounds it below.
* **Step 1 of Lemma 5.16, i.e. Equation (5.7)** (`prob_goodZoomIn_ge`), from Lemma 5.15,
  `two_rpow_four_sub_le`, Theorem 3.3 and the Lemma B.5 / Equation (5.6) pair.
* **Lemma 5.16** (`prob_goodForms_nonempty_cond_ge`), whose Steps 2 and 3 are
  `goodForms_nonempty_of_good_span` (Proposition 5.4 through the
  `(E, A_in, A_mid, U)`-disintegration `midCond_fix_eq_midJoint`) and `prob_iid_span_mem_ge`
  together with Proposition 4.8 through `midCond_fix_in_eq_outer`, with
  `Condition39.four_pow_beta_sqrt_le`, `Condition39.two_pow_ell₂_div_le` and
  `Condition39.four_rpow_neg_le` supplying the numerics; the counting step of Step 3 is
  `prob_finrank_spanOf_eq_ge_quarter` (`ℙ_A[dim span(A) = q₂] ≥ 1/4`).
* **Lemma 5.19** (`value_game2a_le_pow`), from Proposition 5.18, Lemma 5.16 and Lemma 4.25.  Its
  Steps 1 and 2 are `value_game1b_gt_of_prob_goodForms`, via `aliceAns`/`bobAns`, the seed-transfer
  identity `sum_seed_midProb_eq` and the Step-2 estimate `midProb_bobMatch_ge`, resting on
  `game1aQuestions_eq_map_dMid` and `dMid_eq_bind_midTail` (the
  `(E, A_in, A_mid, E')`-disintegration of `𝒟_mid`).  The numeric steps the paper attributes to
  Condition 3.9 are `two_rpow_four_sub_le` (`2^{-2q₂/3} - 2^{-ℓ₂} ≥ 2^{4-q₂}`, Step 1 of
  Lemma 5.16), `bilinB5_threshold_lt` (`2^{4-(ℓ₂-q₂)/2} < 2^{-C₃q₂²}`, same step) and
  `k_rpow_neg_half_lt` (`2^{-2ℓ₂²-q₂/3} · 2^{1-ℓ₂²-q₂/3} > k^{-1/2}`, the last line of
  Lemma 5.19).
* **Appendix D**, and therefore `theorem_3_3`: `lemmaD8At_of_grExpansionAt` (Lemma D.8 from the
  Grassmann expansion, by averaging over the alphabet), `theorem33At_of_lemmaD8` /
  `theorem33_contradiction` (Theorem 3.3 from Lemma D.8, by the nil-out-the-good-zoom-ins
  contradiction plus the Gaussian-binomial estimate `gauss2_zoom_estimate`), and **Lemma D.6**
  (`grassmannExpansion_513`, at the constant `513`), assembled from:

  * `Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global` (in `Grassmann.EKL.RankLeOneOperator`)
    — Lemma D.5 of Ellis–Kindler–Lifshitz (EKL) for the rank-`≤ 1` operator;
  * `Hardness.FourToOne.isRestrictionGlobal_colIndicator_of_TR` (in
    `Hardness.FourToOne.AppendixD.TwoSidedBudget`) — Lemma D.3, from Lemma A.18 of Minzer–Zheng
    (MZ), for Definition D.1's pseudorandomness with `dim Q = q` and `codim W = q`;
  * `grExpansionAt_of_fin` — the transport from the ambient encoding to the `Fin n` matrix model;
  * `avgOn_colIndicator_eq_fullRankProb_mul` and `edgeProb_mul_le_innerAvg` — the two halves of
    the Appendix D sampling identity, resting on `Hardness.FourToOne.AppendixD.ColumnFibration`
    and `Hardness.FourToOne.AppendixD.EdgeSampling`.

## Why Lemma 5.16 is not vacuous

`midCond` is `0` on a null condition, so a *lower* bound on it is a real assertion only when the
condition has positive mass.  Here it does, and the certificate is the hypothesis itself:
`hVrf : Vrf(E, A_in, *, *, *) ≥ 2^{-q₂/3} > 0` forces `ℙ_{𝒟_mid}[E, A_in] ≠ 0`
(`midProb_ne_zero_of_midCond_pos`), which is what lets Proposition 4.8 be conditioned on `A_in` at
all.  The same care is taken one level down: Step 2 needs `ℙ_{𝒥_mid}[A_in, A_mid] ≠ 0`, and it is
applied only at samples `𝒟_mid` charges (`midCond_mono_of_support` plus
`midJoint_probNNReal_ne_zero_of_dMid`), never at an arbitrary `A_mid`.

## The conditional independence behind Step 2 of Lemma 5.19

Step 2 uses the `η`-pruning of Definition 5.17 — which controls `Vrf_{F',G}(E, A_in, U, *, *)` —
*inside* a conditioning on `A_mid`, and the paper does not comment on the exchange.  It is
legitimate, and the reason is `Hardness.FourToOne.Middle.midJoint_apply`: the point mass of `𝒥_mid`
factors as `midWeight(E', A_in, U) · spanCompletions(A_mid, U)`.  `midProb_fix_eq` transports
that factorization to `𝒟_mid` — a `𝒟_mid`-event pinning `(E, A_in, U)`, constraining `A_mid` by
an arbitrary `P` and `(E', U')` by an arbitrary `Φ`, has probability *exactly* a product of a
`P`-factor with a `Φ`-factor — and `midProb_inter_mid_ge` is the corollary Step 2 uses.

## Relation to `UniqueGames.DKKMS.mainHypothesis`

`UniqueGames.DKKMS.mainHypothesis` (stated in
`UniqueGames.DKKMS.AgreementTest.MainHypothesisStatement`, proved in
`UniqueGames.DKKMS.AgreementTest.Hypothesis`) is the Grassmann decoding theorem of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), and it is *weaker* than the Theorem 3.3 that Lemma 5.16
uses, in three separate ways:

1. it produces **one** zoom-in `Q`, whereas Theorem 3.3 produces a collection `𝒬` of density at
   least `2^{-q-ℓ²}` inside `Gr(𝔽₂^n, q)` — and Step 3 of Lemma 5.16 ("abundance of good `A`'s")
   is exactly an argument about that density, so a single `Q` is unusable there;
2. its alphabet is linear functionals (`LocalFun W`), whereas Theorem 3.3 is the *constant*
   decoding theorem over an arbitrary finite alphabet `Σ` — here `Σ` is the set of NAE-satisfying
   symmetric bilinear forms on `𝔽₂^E ⊗ 𝔽₂^E` (footnote 1 of the paper);
3. its parameters `r, q, C` are existentially quantified as a function of `δ`, and its
   conclusion only holds for `ℓ ≥ ℓ₀(δ)` and `n ≥ n₀(δ, ℓ)`, whereas Lemma 5.16 needs the
   *explicit* shape `δ = 2^{4-q₂}`, `dim Q = q₂`, `codim W = q₂`, agreement `2^{-C q₂²}`.

So `theorem_3_3` below is proved from Appendix D rather than from `mainHypothesis`; the agreement
test it assumes (the equality test, `F[L₁] = F[L₂] ≠ nil`) is also a different functional from
`UniqueGames.DKKMS.agr`.
-/

namespace Hardness.FourToOne

open scoped BigOperators Classical
open Games FourToOne.Outer
open Probability Hardness.FourToOne.Middle

noncomputable section

/-! ## Uniform probabilities on a `Finset`

The Grassmann-side probabilities of Section 5.3 are all uniform probabilities over explicit
finite sets of ambient submodules.  `finsetProb` is that ratio, with the convention (as in
`Hardness.FourToOne.unifProb`) that an empty ground set gives `0`. -/

section FinsetProb

variable {α : Type*}

/-- The uniform probability of `P` over the finite set `s`, with the convention that it is `0`
when `s` is empty. -/
def finsetProb (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ) / (s.card : ℝ)

/-- `finsetProb` as a ratio of cardinalities, stated **instance-polymorphically** so that `rw`
unifies the `DecidablePred` argument with whatever instance the goal happens to carry.  A
`rfl`-proved unfolding does not serve here, because under `open scoped Classical` the definition's
own instance never matches the goal's syntactically. -/
theorem finsetProb_eq_card_div (s : Finset α) (P : α → Prop) [DecidablePred P] :
    finsetProb s P = ((s.filter P).card : ℝ) / (s.card : ℝ) := by
  unfold finsetProb
  congr 3
  exact Finset.filter_congr_decidable s P _

theorem finsetProb_nonneg (s : Finset α) (P : α → Prop) : 0 ≤ finsetProb s P := by
  unfold finsetProb; positivity

theorem finsetProb_le_one (s : Finset α) (P : α → Prop) : finsetProb s P ≤ 1 := by
  classical
  unfold finsetProb
  rcases Finset.eq_empty_or_nonempty s with rfl | hs
  · simp
  · have hc : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hs
    rw [div_le_one hc]
    exact_mod_cast Finset.card_filter_le s P

/-- `Probability.FDist.prob` does not depend on which `Decidable` instance is used: `Decidable` is a
subsingleton.  It relates the `Classical.propDecidable` instances that a lemma
with a *quantified* predicate produces and the real instances (`instDecidableAnd`, `Nat.decLe`, …)
that re-elaborating a *concrete* predicate produces. -/
theorem prob_dec_irrel {α : Type*} [Fintype α] (μ : Probability.FDist α) (E : α → Prop)
    (i₁ i₂ : DecidablePred E) :
    @Probability.FDist.prob α _ μ E i₁ = @Probability.FDist.prob α _ μ E i₂ := by
  have h : i₁ = i₂ := Subsingleton.elim _ _
  rw [h]

/-- Two predicates that agree on `s` have the same uniform probability. -/
theorem finsetProb_congr (s : Finset α) (P Q : α → Prop) (h : ∀ a ∈ s, P a ↔ Q a) :
    finsetProb s P = finsetProb s Q := by
  classical
  unfold finsetProb
  rw [Finset.filter_congr h]

/-- Monotonicity of the uniform probability on a fixed ground set. -/
theorem finsetProb_mono (s : Finset α) (P Q : α → Prop) (h : ∀ a ∈ s, P a → Q a) :
    finsetProb s P ≤ finsetProb s Q := by
  classical
  unfold finsetProb
  refine div_le_div_of_nonneg_right ?_ ?_ |>.trans_eq rfl
  · exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, h a ha.1 ha.2⟩)
  · exact Nat.cast_nonneg _

/-- The chain rule for uniform probabilities, in the inequality form Step 1 of Lemma 5.16 needs:
`ℙ_s[P] ≥ ℙ_{s ∩ R}[P] · ℙ_s[R]`.  Equation (5.6) of TR26-179 is used exactly like this, with
`R U = (U ⊆ W_Q)`. -/
theorem finsetProb_filter_mul_le (s : Finset α) (R P : α → Prop) :
    finsetProb (s.filter R) P * finsetProb s R ≤ finsetProb s P := by
  classical
  unfold finsetProb
  have hsub : (((s.filter R).filter P).card : ℝ) ≤ ((s.filter P).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  rcases Nat.eq_zero_or_pos (s.filter R).card with ha | ha
  · have hz : ((s.filter R).filter P).card = 0 :=
      Nat.le_zero.1 (ha ▸ Finset.card_le_card (Finset.filter_subset _ _))
    rw [ha, hz]
    simp only [Nat.cast_zero, div_zero, zero_div, mul_zero, zero_mul]
    positivity
  · have hane : ((s.filter R).card : ℝ) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]; omega
    have hb : 0 < s.card :=
      Finset.card_pos.2 ((Finset.card_pos.1 ha).mono (Finset.filter_subset _ _))
    have hbpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hb
    rw [div_mul_div_comm, mul_comm (((s.filter R).filter P).card : ℝ) _,
      mul_div_mul_left _ _ hane]
    exact div_le_div_of_nonneg_right hsub hbpos.le

end FinsetProb

/-! ## `Gr(𝔽₂^S, ℓ)`, its edges and its zoom windows, in the ambient encoding -/

section GrAmbient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 3.1 of TR26-179**, ambient encoding: `Gr(𝔽₂^S, ℓ)`, the `ℓ`-dimensional subspaces
of the coordinate subspace `𝔽₂^S`, as a `Finset` of ambient submodules. -/
def grAmbient (S : Finset ι) (ell : ℕ) : Finset (Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun U => U ≤ coordSubspace S ∧ Module.finrank (ZMod 2) U = ell

/-- **Section 3.1 of TR26-179**, ambient encoding: the ordered edges of the Grassmann graph
`Gr(𝔽₂^S, ℓ)`, i.e. the ordered pairs of `ℓ`-dimensional subspaces of `𝔽₂^S` meeting in dimension
`ℓ - 1`.  Sampling uniformly from this set is the paper's `𝒢(𝔽₂^S, ℓ)`. -/
def grEdgeAmbient (S : Finset ι) (ell : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  (grAmbient S ell ×ˢ grAmbient S ell).filter fun p =>
    Module.finrank (ZMod 2) ↥(p.1 ⊓ p.2) = ell - 1

/-- **Section 3.2.2 of TR26-179**, ambient encoding: the zoom window
`{U ∈ Gr(V, ℓ) | Q ⊆ U ⊆ W}`.  Conditioning a uniform `U ∈ Gr(V, ℓ)` on `Q ⊆ U ⊆ W` is
`finsetProb (zoomAmbient ℓ Q W)`. -/
def zoomAmbient (ell : ℕ) (Q W : Submodule (ZMod 2) (F2Vec ι)) :
    Finset (Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun U => Q ≤ U ∧ U ≤ W ∧ Module.finrank (ZMod 2) U = ell

/-- **Lemma B.5 of TR26-179, contrapositive form.**  If a bilinear form has rank at most one on
more than a `2^{4-(ℓ-dim Q)/2}` fraction of the zoom window `{U | Q ⊆ U ⊆ W, dim U = ℓ}`, then its
rank is at most `1 + 2 codim W`.

This is the step "By Lemma B.5, we must have `rank(h_Q) ≤ 2q₂ + 1`" of Step 1 of the proof of
Lemma 5.16 (there `codim W_Q = q₂`). -/
theorem bilinRank_le_of_finsetProb_gt (ell : ℕ) (Q W : Submodule (ZMod 2) (F2Vec ι))
    (hQW : Q ≤ W) (hq : Module.finrank (ZMod 2) Q + 2 ≤ ell)
    (hℓ : ell ≤ Module.finrank (ZMod 2) W)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (h : (2 : ℝ) ^ ((4 : ℝ) - ((ell : ℝ) - (Module.finrank (ZMod 2) Q : ℝ)) / 2)
        < finsetProb (zoomAmbient ell Q W) (fun U => bilinRankOn U f ≤ 1)) :
    bilinRank f ≤ 1 + 2 * codim W := by
  classical
  by_contra hcon
  rw [Nat.not_le] at hcon
  have hf : 2 + 2 * codim W ≤ bilinRank f := by omega
  have hB5 := prob_bilinRankOn_le_one W Q hQW ell hq hℓ f hf
  have hle : finsetProb (zoomAmbient ell Q W) (fun U => bilinRankOn U f ≤ 1)
      ≤ (2 : ℝ) ^ ((4 : ℝ) - ((ell : ℝ) - (Module.finrank (ZMod 2) Q : ℝ)) / 2) := by
    refine le_trans (le_of_eq ?_) hB5
    unfold finsetProb zoomAmbient
    simp only [Finset.filter_filter, and_assoc]
    convert rfl using 4 <;> (ext U; simp)
  linarith

/-- A subspace of `𝔽₂^S` meets `𝔽₂^{Sᶜ}` trivially. -/
theorem inf_coordSubspace_compl_eq_bot {S : Finset ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hWS : W ≤ coordSubspace S) : W ⊓ coordSubspace Sᶜ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨h1, h2⟩ := hx
  have hS := mem_coordSubspace_iff.1 (hWS h1)
  have hSc := mem_coordSubspace_iff.1 h2
  refine (Submodule.mem_bot _).2 (funext fun i => ?_)
  by_cases hi : i ∈ S
  · exact hSc i (by simp [hi])
  · exact hS i hi

/-- Adjoining `𝔽₂^{Sᶜ}` to a subspace of `𝔽₂^S` raises the dimension by `|Sᶜ|`. -/
theorem finrank_sup_coordSubspace_compl {S : Finset ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hWS : W ≤ coordSubspace S) :
    Module.finrank (ZMod 2) ↥(W ⊔ coordSubspace Sᶜ)
      = Module.finrank (ZMod 2) W + (Fintype.card ι - S.card) := by
  have hinf := inf_coordSubspace_compl_eq_bot hWS
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (coordSubspace (Sᶜ : Finset ι))
  rw [hinf] at h
  have hbot : Module.finrank (ZMod 2) ↥(⊥ : Submodule (ZMod 2) (F2Vec ι)) = 0 := finrank_bot _ _
  rw [hbot, finrank_coordSubspace] at h
  have hc : (Sᶜ : Finset ι).card = Fintype.card ι - S.card := Finset.card_compl S
  omega

/-- `W ⊔ 𝔽₂^{Sᶜ}` has *ambient* codimension equal to the codimension of `W` inside `𝔽₂^S`.  This
lets the ambient form of Lemma B.5 give the paper's bound, in which the codimension is measured
inside `𝔽₂^S`. -/
theorem codim_sup_coordSubspace_compl {S : Finset ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hWS : W ≤ coordSubspace S) (hle : Module.finrank (ZMod 2) W ≤ S.card) :
    codim (W ⊔ coordSubspace Sᶜ) = S.card - Module.finrank (ZMod 2) W := by
  have hdim : Module.finrank (ZMod 2) (F2Vec ι) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card _
  have hS : S.card ≤ Fintype.card ι := by
    simpa using Finset.card_le_univ S
  rw [codim, finrank_sup_coordSubspace_compl hWS, hdim]
  omega

/-- A form supported on `S` sees `W ⊔ 𝔽₂^{Sᶜ}` exactly as it sees `W`: the coordinate projection
`coordProj S` maps the former onto the latter and preserves all values of the form. -/
theorem bilinRankOn_sup_compl_le {S : Finset ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hWS : W ≤ coordSubspace S) (X : ι → ι → ZMod 2) (hX : matProj S X = X) :
    bilinRankOn (W ⊔ coordSubspace Sᶜ) (bilinOfMat X) ≤ bilinRankOn W (bilinOfMat X) := by
  classical
  have hmem : ∀ x ∈ W ⊔ coordSubspace (Sᶜ : Finset ι), coordProj S x ∈ W := by
    have hmaple : Submodule.map (coordProj S) (W ⊔ coordSubspace (Sᶜ : Finset ι)) ≤ W := by
      rw [Submodule.map_sup]
      refine sup_le ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        rwa [coordProj_eq_self_iff.2 (hWS hw)]
      · rintro _ ⟨z, hz, rfl⟩
        have hz0 : coordProj S z = 0 := by
          funext i
          by_cases hi : i ∈ S
          · have := (mem_coordSubspace_iff.1 hz) i (by simp [hi])
            simpa [hi] using this
          · simp [hi]
        rw [hz0]
        exact W.zero_mem
    intro x hx
    exact hmaple ⟨x, hx, rfl⟩
  have hres : ∀ a b : F2Vec ι,
      bilinOfMat X a b = bilinOfMat X (coordProj S a) (coordProj S b) := by
    intro a b
    conv_lhs => rw [← hX]
    rw [bilinOfMat_matProj]
    rfl
  exact bilinRankOn_le_of_hom (bilinOfMat X) ((coordProj S).restrict hmem) fun x y => hres _ _

/-- **Lemma B.5 of TR26-179, in the shape Step 1 of Lemma 5.16 uses.**  For a form `f`
supported on `𝔽₂^S` and a zoom-out `W ⊆ 𝔽₂^S` of codimension `w` *inside `𝔽₂^S`*, if `f` has rank
at most one on more than a `2^{4-(ℓ-dim Q)/2}` fraction of the window `{U | Q ⊆ U ⊆ W}`, then
`rank f ≤ 1 + 2w`.

`bilinRank_le_of_finsetProb_gt` just above does **not** give this: it measures `codim W` in the
*ambient* `𝔽₂^ι`, whereas Step 1 of Lemma 5.16 has `W_Q ∈ Gr(𝔽₂^E, 3k - q₂)`, of codimension `q₂`
inside `𝔽₂^E` but of codimension `|ι| - 3k + q₂` in the ambient space
(`VertexIndex V k = Fin k × V`, so `|ι| = k·|V|` while `|E| = 3k`); the ambient form yields only
`rank h_Q ≤ 1 + 2(|ι| - 3k + q₂)`, which is vacuous.

Two ingredients close the gap.  `prob_bilinRankOn_le_one_of_two_le` (in
`Hardness.FourToOne.Prelim.BilinearForms`) is Lemma B.5 with the hypothesis
`2 ≤ rank(f|_{W ⊗ W})` in place of `2 + 2 codim W ≤ rank f` — the only use its proof makes of the
latter.  And for a form supported on `S`, the subspace `W ⊔ 𝔽₂^{Sᶜ}` has *ambient* codimension
`w` (`codim_sup_coordSubspace_compl`) and the same restricted rank as `W`
(`bilinRankOn_sup_compl_le`), so the ambient rank-drop inequality `bilinRank_le_bilinRankOn_add`
gives `rank f ≤ rank(f|_{W ⊗ W}) + 2w`. -/
theorem bilinRank_le_of_finsetProb_gt_coord (S : Finset ι) (ell w : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec ι)) (hQW : Q ≤ W) (hWS : W ≤ coordSubspace S)
    (hq : Module.finrank (ZMod 2) Q + 2 ≤ ell)
    (hℓ : ell ≤ Module.finrank (ZMod 2) W)
    (hcodim : Module.finrank (ZMod 2) W + w = S.card)
    (X : ι → ι → ZMod 2) (hX : matProj S X = X)
    (h : (2 : ℝ) ^ ((4 : ℝ) - ((ell : ℝ) - (Module.finrank (ZMod 2) Q : ℝ)) / 2)
        < finsetProb (zoomAmbient ell Q W) (fun U => bilinRankOn U (bilinOfMat X) ≤ 1)) :
    bilinRank (bilinOfMat X) ≤ 1 + 2 * w := by
  classical
  by_contra hcon
  rw [Nat.not_le] at hcon
  have hWle : Module.finrank (ZMod 2) W ≤ S.card := by omega
  have hcod : codim (W ⊔ coordSubspace (Sᶜ : Finset ι)) = w := by
    rw [codim_sup_coordSubspace_compl hWS hWle]; omega
  have hdrop : bilinRank (bilinOfMat X)
      ≤ bilinRankOn (W ⊔ coordSubspace (Sᶜ : Finset ι)) (bilinOfMat X)
        + 2 * codim (W ⊔ coordSubspace (Sᶜ : Finset ι)) :=
    bilinRank_le_bilinRankOn_add _ _
  have htr := bilinRankOn_sup_compl_le hWS X hX
  -- so `f` already has rank at least two on `W`, and Lemma B.5 applies in its relative form
  have h2 : 2 ≤ bilinRankOn W (bilinOfMat X) := by omega
  have hB5 := prob_bilinRankOn_le_one_of_two_le W Q hQW ell hq hℓ (bilinOfMat X) h2
  have hle : finsetProb (zoomAmbient ell Q W) (fun U => bilinRankOn U (bilinOfMat X) ≤ 1)
      ≤ (2 : ℝ) ^ ((4 : ℝ) - ((ell : ℝ) - (Module.finrank (ZMod 2) Q : ℝ)) / 2) := by
    refine le_trans (le_of_eq ?_) hB5
    unfold finsetProb zoomAmbient
    simp only [Finset.filter_filter, and_assoc]
    convert rfl using 4 <;> (ext U; simp)
  linarith

open Grassmann.NonExpanding in
/-- **A Gaussian-binomial ratio bound.**  Enlarging the ambient dimension by `j` multiplies
`[·, i]` by at most `2^{i·j + i}`.  This is the reverse direction of
`Hardness.FourToOne.two_pow_mul_gauss2_le_add`, and it is what Equation (5.6) needs: a *lower*
bound on the fraction of the `ℓ`-spaces through `Q` that fall inside a codimension-`j` zoom-out.

Both Gaussian coefficients are bracketed by `2^{p(t-p)} ≤ [t p] ≤ 2^{p(t-p)+p}`
(`Grassmann.NonExpanding.two_pow_le_gauss2` and `Grassmann.NonExpanding.gauss2_le_two_pow_tight`);
the exponents then match because `(a + j) - i = (a - i) + j` when `i ≤ a`, so the only loss is the
factor `2^i` in the upper bracket. -/
theorem gauss2_add_le_two_pow_mul (a i j : ℕ) (hia : i ≤ a) :
    gauss2 (a + j) i ≤ 2 ^ (i * j + i) * gauss2 a i := by
  have hexp : i * (a + j - i) + i = i * j + i + i * (a - i) := by
    rw [show a + j - i = (a - i) + j from by omega]; ring
  calc gauss2 (a + j) i ≤ 2 ^ (i * (a + j - i) + i) := gauss2_le_two_pow_tight (a + j) i
    _ = 2 ^ (i * j + i) * 2 ^ (i * (a - i)) := by rw [hexp, pow_add]
    _ ≤ 2 ^ (i * j + i) * gauss2 a i := Nat.mul_le_mul_left _ (two_pow_le_gauss2 hia)

open Grassmann.NonExpanding in
/-- **Equation (5.6) of TR26-179**: a uniform `U ∈ Gr(𝔽₂^S, ℓ)` containing a fixed `Q` of
dimension `q` lies inside a fixed zoom-out `W` of codimension `q` inside `𝔽₂^S` with probability
at least `2^{-ℓ(q+1)}`.

Both windows are `sliceFinset`s, so the interval count `card_sliceFinset_eq_gauss2` turns the
probability into the Gaussian-binomial ratio `[n-2q, ℓ-q] / [n-q, ℓ-q]` (`n = |S|`), and
`gauss2_add_le_two_pow_mul` bounds that below by `2^{-(ℓ-q)(q+1)} ≥ 2^{-ℓ(q+1)}`.  The ground set
is nonempty (`gauss2_pos`, using `ℓ + q ≤ |S|`), so the bound does not come from the convention
that `finsetProb` is `0` on an empty ground set. -/
theorem finsetProb_le_zoomOut_ge (S : Finset ι) (ell q : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec ι)) (hQW : Q ≤ W) (hWS : W ≤ coordSubspace S)
    (hQS : Q ≤ coordSubspace S) (hQrk : Module.finrank (ZMod 2) Q = q)
    (hcodim : Module.finrank (ZMod 2) W + q = S.card) (hℓ : q ≤ ell) (hℓS : ell + q ≤ S.card) :
    (2 : ℝ) ^ (-(ell : ℝ) * ((q : ℝ) + 1))
      ≤ finsetProb (Middle.grContaining S ell Q) (fun U => U ≤ W) := by
  classical
  have hSdim : Module.finrank (ZMod 2) (coordSubspace S) = S.card := finrank_coordSubspace S
  -- the ground set and the event, as zoom windows
  have hbig : Middle.grContaining S ell Q = sliceFinset Q (coordSubspace S) ell := by
    ext U
    simp only [Middle.grContaining, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_sliceFinset]
    tauto
  have hsmall : (Middle.grContaining S ell Q).filter (fun U => U ≤ W) = sliceFinset Q W ell := by
    ext U
    simp only [Middle.grContaining, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_sliceFinset]
    exact ⟨fun h => ⟨h.1.2.2, h.2, h.1.2.1⟩,
      fun h => ⟨⟨le_trans h.2.1 hWS, h.2.2, h.1⟩, h.2.1⟩⟩
  -- the two interval counts
  have hcardBig : (Middle.grContaining S ell Q).card = gauss2 (S.card - q) (ell - q) := by
    rw [hbig, card_sliceFinset_eq_gauss2 hQS (by omega : Module.finrank (ZMod 2) Q ≤ ell),
      hSdim, hQrk]
  have hcardSmall : ((Middle.grContaining S ell Q).filter (fun U => U ≤ W)).card
      = gauss2 (S.card - q - q) (ell - q) := by
    rw [hsmall, card_sliceFinset_eq_gauss2 hQW (by omega : Module.finrank (ZMod 2) Q ≤ ell),
      hQrk, show Module.finrank (ZMod 2) W = S.card - q from by omega]
  -- the Gaussian-binomial ratio estimate
  have hratio : gauss2 (S.card - q) (ell - q)
      ≤ 2 ^ ((ell - q) * q + (ell - q)) * gauss2 (S.card - q - q) (ell - q) := by
    have h := gauss2_add_le_two_pow_mul (S.card - q - q) (ell - q) q (by omega)
    rwa [show S.card - q - q + q = S.card - q from by omega] at h
  have hexp : (ell - q) * q + (ell - q) ≤ ell * (q + 1) := by
    have h1 : (ell - q) * q ≤ ell * q := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    calc (ell - q) * q + (ell - q) ≤ ell * q + ell := Nat.add_le_add h1 (Nat.sub_le _ _)
      _ = ell * (q + 1) := by ring
  have hratio' : gauss2 (S.card - q) (ell - q)
      ≤ 2 ^ (ell * (q + 1)) * gauss2 (S.card - q - q) (ell - q) :=
    le_trans hratio (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp))
  have hposBig : 0 < gauss2 (S.card - q) (ell - q) := gauss2_pos (by omega)
  rw [finsetProb_eq_card_div (Middle.grContaining S ell Q) (fun U => U ≤ W), hcardBig,
    hcardSmall]
  have hBigR : (0 : ℝ) < (gauss2 (S.card - q) (ell - q) : ℝ) := by exact_mod_cast hposBig
  have hratioR : (gauss2 (S.card - q) (ell - q) : ℝ)
      ≤ (2 : ℝ) ^ (ell * (q + 1)) * (gauss2 (S.card - q - q) (ell - q) : ℝ) := by
    exact_mod_cast hratio'
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (ell * (q + 1)) := by positivity
  have hcast : (2 : ℝ) ^ (-(ell : ℝ) * ((q : ℝ) + 1)) = ((2 : ℝ) ^ (ell * (q + 1)))⁻¹ := by
    rw [show -(ell : ℝ) * ((q : ℝ) + 1) = -((ell * (q + 1) : ℕ) : ℝ) from by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hcast, le_div_iff₀ hBigR]
  calc ((2 : ℝ) ^ (ell * (q + 1)))⁻¹ * (gauss2 (S.card - q) (ell - q) : ℝ)
      ≤ ((2 : ℝ) ^ (ell * (q + 1)))⁻¹
          * ((2 : ℝ) ^ (ell * (q + 1)) * (gauss2 (S.card - q - q) (ell - q) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hratioR (by positivity)
    _ = (gauss2 (S.card - q - q) (ell - q) : ℝ) := by
        field_simp

/-- The zoom window `{U | Q ⊆ U ⊆ W, dim U = ℓ}` is the part of `{U ∈ Gr(𝔽₂^S, ℓ) | Q ⊆ U}` that
lies inside `W`. -/
theorem zoomAmbient_eq_filter (S : Finset ι) (ell : ℕ) (Q W : Submodule (ZMod 2) (F2Vec ι))
    (hWS : W ≤ coordSubspace S) :
    zoomAmbient ell Q W = (Middle.grContaining S ell Q).filter (fun U => U ≤ W) := by
  classical
  ext U
  simp only [zoomAmbient, Middle.grContaining, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨le_trans h2 hWS, h3, h1⟩, h2⟩
  · rintro ⟨⟨-, h2, h3⟩, h4⟩; exact ⟨h3, h4, h2⟩
end GrAmbient

/-! ## Theorem 3.3: the constant Grassmann decoding theorem

The middle PCP's decoding step.  Note the zoom-out `W`: the zoom-out-free strengthening of a
Grassmann decoding theorem is false (`UniqueGames.KMS.NoZoomOut.not_mainHypothesis_noZoomOut`),
so no statement of this shape may drop it. -/

/-- **Theorem 3.3 of TR26-179, at a named constant `C`** ("constant" Grassmann decoding over an
arbitrary finite alphabet).  For all `n, ℓ, q` with `n - q ≥ ℓ ≥ q + 1`, every partial table
`F[L] ∈ Σ ∪ {nil}` on `Gr(𝔽₂^n, ℓ)` passing the equality test

`ℙ_{(L₁,L₂) ∼ 𝒢(𝔽₂^n, ℓ)}[F[L₁] = F[L₂] ≠ nil] ≥ 2^{4-q}`

admits, for at least a `2^{-q-ℓ²}` fraction of the zoom-ins `Q ∈ Gr(𝔽₂^n, q)`, a value `σ ∈ Σ`
and a zoom-out `W ∈ Gr(𝔽₂^n, n-q)` containing `Q` with

`ℙ_{L ∈ Gr(𝔽₂^n, ℓ)}[F[L] = σ | Q ⊆ L ⊆ W] ≥ 2^{-C q²}`.

Here `𝔽₂^n` is the coordinate subspace `𝔽₂^S` of the ambient encoding, so `n = |S|`.

The constant is *named* rather than left existential because the property is **upward closed**
in `C` (a larger `C` makes the conclusion weaker), so an application that needs the agreement
`2^{-Cq²}` to exceed some threshold — Lemma 5.16 does, see `prob_goodForms_nonempty_cond_ge` —
needs an *upper* bound on `C`, which an `∃ C` statement cannot supply.  The same
phenomenon arises for Rao's constant in Lemma 4.21.

`Theorem33At` is polymorphic in the ambient-index and alphabet universes.
The middle-PCP applications instantiate both at the universe of `V`, using
`Theorem33At.{u, u}` explicitly so the hypothesis applies to `VertexIndex V k`
and `MatAnswer V k`. -/
def Theorem33At (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (σ : Type*) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ),
    q + ell ≤ S.card → q + 1 ≤ ell →
    (2 : ℝ) ^ ((4 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell)
            (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none) →
    (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        ≤ finsetProb (grAmbient S q) (fun Q =>
            ∃ (s : σ) (W : Submodule (ZMod 2) (F2Vec ι)),
              Q ≤ W ∧ W ≤ coordSubspace S ∧
                Module.finrank (ZMod 2) W = S.card - q ∧
                (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
                  ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s))

/-! ## Appendix D of TR26-179: Grassmann expansion, Lemma D.8 and Theorem 3.3

Appendix D derives Theorem 3.3 in three steps:

`[EKL23, Thm 69] (= Lemma D.5) + [MZ26, Lemma A.18] (= Lemma D.3) ⟹ Lemma D.6 ⟹ Lemma D.8 ⟹ 3.3`,

where EKL23 is Ellis–Kindler–Lifshitz's Bonami-type lemma on spaces of linear maps and MZ26 is
Minzer–Zheng, "Near optimal alphabet-soundness tradeoff PCPs".

Lemma D.6 is the **Grassmann expansion theorem**: a `(q, 2^{-Cq²})`-pseudorandom family
`𝓛 ⊆ Gr(𝔽₂ⁿ, ℓ)` has `ℙ_edge[L₁, L₂ ∈ 𝓛] ≤ 2^{-q+2}·ℙ[L ∈ 𝓛]`.  It is stated below as
`GrExpansionAt` in this file's ambient encoding.  `grExpansionFin_513` proves it in the `Fin n`
matrix model at `C = 513`, and `grassmannExpansion_513` transports it to the ambient encoding.

Lemma D.8 (`LemmaD8At`) is the `Σ`-alphabet version of the decoding theorem, obtained from D.6 by
averaging over `σ ∈ Σ`; Theorem 3.3 is obtained from D.8 by the "nil out the good zoom-ins"
contradiction together with two Gaussian-binomial estimates.  Both of those steps are proved here.

The one ingredient the paper uses silently is that the **Grassmann graph is regular**, so that the
first- and second-coordinate marginals of the uniform edge distribution are the uniform vertex
distribution.  That is proved in `Hardness.FourToOne.AppendixD.GrassmannEdge`, and used here
through `finsetProb_grEdgeAmbient_fst` / `_snd`.
-/

section AppendixDAux

variable {α : Type*}

/-- Sub-additivity of `finsetProb`: if `A` implies `B ∨ C` on `s`, its probability is at most the
sum of theirs.  Used twice in the proof of Theorem 3.3, to move from `F` to the nil-ed-out table
`F'` one coordinate at a time. -/
theorem finsetProb_le_add (s : Finset α) (A B C : α → Prop)
    (h : ∀ a ∈ s, A a → B a ∨ C a) :
    finsetProb s A ≤ finsetProb s B + finsetProb s C := by
  classical
  have hcard : (s.filter A).card ≤ (s.filter B).card + (s.filter C).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases h a ha.1 ha.2 with hb | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha.1, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha.1, hc⟩)
  have hcast : ((s.filter A).card : ℝ)
      ≤ ((s.filter B).card : ℝ) + ((s.filter C).card : ℝ) := by exact_mod_cast hcard
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, finsetProb_eq_card_div, ← add_div]
  exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)

/-- A probability that no point of the ground set realises is `0`. -/
theorem finsetProb_eq_zero_of_forall_not (s : Finset α) (P : α → Prop)
    (h : ∀ a ∈ s, ¬ P a) : finsetProb s P = 0 := by
  classical
  rw [finsetProb_eq_card_div]
  have : s.filter P = ∅ := Finset.filter_eq_empty_iff.2 h
  rw [this]
  simp

/-- **The fibres of an `Option`-valued key partition the "not nil" event.**  This is Equations
(D.10) and (D.11) of TR26-179: summing a probability over the alphabet recovers the probability
of the alphabet being used at all. -/
theorem sum_finsetProb_option {σ : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset α) (key : α → Option σ) :
    ∑ t : σ, finsetProb s (fun a => key a = some t) = finsetProb s (fun a => key a ≠ none) := by
  classical
  have hunion : s.filter (fun a => key a ≠ none)
      = Finset.univ.biUnion (fun t : σ => s.filter (fun a => key a = some t)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hne⟩
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hne
      exact ⟨t, ha, ht⟩
    · rintro ⟨t, ha, ht⟩
      exact ⟨ha, by rw [ht]; exact Option.some_ne_none t⟩
  have hdisj : ∀ t₁ ∈ (Finset.univ : Finset σ), ∀ t₂ ∈ (Finset.univ : Finset σ), t₁ ≠ t₂ →
      Disjoint (s.filter (fun a => key a = some t₁)) (s.filter (fun a => key a = some t₂)) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.2 ?_
    intro a h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (Option.some_injective σ (h₁.2 ▸ h₂.2))
  simp only [finsetProb_eq_card_div]
  rw [← Finset.sum_div, hunion, Finset.card_biUnion hdisj]
  norm_cast

end AppendixDAux

section AppendixD

open Grassmann.NonExpanding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Membership in the ambient Grassmann `Finset`s -/

theorem mem_grAmbient {S : Finset ι} {ell : ℕ} {U : Submodule (ZMod 2) (F2Vec ι)} :
    U ∈ grAmbient S ell ↔ U ≤ coordSubspace S ∧ Module.finrank (ZMod 2) U = ell := by
  classical
  rw [grAmbient, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_grEdgeAmbient {S : Finset ι} {ell : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ grEdgeAmbient S ell ↔
      p.1 ∈ grAmbient S ell ∧ p.2 ∈ grAmbient S ell ∧
        Module.finrank (ZMod 2) ↥(p.1 ⊓ p.2) = ell - 1 := by
  classical
  rw [grEdgeAmbient, Finset.mem_filter, Finset.mem_product]
  tauto

theorem mem_zoomAmbient {ell : ℕ} {Q W U : Submodule (ZMod 2) (F2Vec ι)} :
    U ∈ zoomAmbient ell Q W ↔ Q ≤ U ∧ U ≤ W ∧ Module.finrank (ZMod 2) U = ell := by
  classical
  rw [zoomAmbient, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `Gr(𝔽₂^S, ℓ)` is the slice `{U : ⊥ ≤ U ≤ 𝔽₂^S, dim U = ℓ}` (`sliceFinset`), which gives
access to the interval counts of `Hardness.FourToOne.Prelim.BilinearForms`. -/
theorem grAmbient_eq_sliceFinset (S : Finset ι) (ell : ℕ) :
    grAmbient S ell = sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) (coordSubspace S) ell := by
  ext U
  rw [mem_grAmbient, mem_sliceFinset]
  exact ⟨fun h => ⟨bot_le, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

theorem card_grAmbient (S : Finset ι) (ell : ℕ) :
    (grAmbient S ell).card = gauss2 S.card ell := by
  rw [grAmbient_eq_sliceFinset,
    card_sliceFinset_eq_gauss2 (bot_le : (⊥ : Submodule (ZMod 2) (F2Vec ι)) ≤ _) (by simp),
    finrank_coordSubspace]
  simp

/-- The zoom window above a `Q ≤ 𝔽₂^S` is the set of `L ∈ Gr(𝔽₂^S, ℓ)` containing `Q`. -/
theorem grAmbient_filter_le_eq (S : Finset ι) (ell : ℕ) (Q : Submodule (ZMod 2) (F2Vec ι))
    (hQ : Q ≤ coordSubspace S) :
    (grAmbient S ell).filter (fun L => Q ≤ L) = sliceFinset Q (coordSubspace S) ell := by
  classical
  ext L
  rw [Finset.mem_filter, mem_grAmbient, mem_sliceFinset]
  tauto

/-- **The Grassmann graph `𝒢(𝔽₂^S, ℓ)` is regular.**  This is the fact the paper uses silently
when it replaces an edge marginal by the uniform vertex distribution. -/
theorem card_grAmbient_filter_adjacent (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell)
    {L : Submodule (ZMod 2) (F2Vec ι)} (hL : L ∈ grAmbient S ell) :
    ((grAmbient S ell).filter fun L' => Module.finrank (ZMod 2) ↥(L ⊓ L') = ell - 1).card
      = gauss2 ell (ell - 1) * (gauss2 (S.card - (ell - 1)) 1 - 1) := by
  classical
  obtain ⟨hLS, hLd⟩ := mem_grAmbient.1 hL
  rw [grAmbient_eq_sliceFinset, card_sliceFinset_filter_adjacent L ell hell hLS hLd,
    finrank_coordSubspace]

/-- The fibrewise count behind the edge marginal: the edges whose first endpoint satisfies `P`
number `deg` times the vertices satisfying `P`. -/
theorem card_grEdgeAmbient_filter_fst (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell)
    (P : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    ((grEdgeAmbient S ell).filter fun p => P p.1).card
      = (gauss2 ell (ell - 1) * (gauss2 (S.card - (ell - 1)) 1 - 1))
          * ((grAmbient S ell).filter P).card := by
  classical
  have hmaps : ∀ p ∈ (grEdgeAmbient S ell).filter (fun p => P p.1),
      p.1 ∈ (grAmbient S ell).filter P := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_filter.2 ⟨(mem_grEdgeAmbient.1 hp.1).1, hp.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ L ∈ (grAmbient S ell).filter P,
      (((grEdgeAmbient S ell).filter fun p => P p.1).filter fun p => p.1 = L).card
        = gauss2 ell (ell - 1) * (gauss2 (S.card - (ell - 1)) 1 - 1) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLmem, hLP⟩ := hL
    rw [← card_grAmbient_filter_adjacent S ell hell hLmem]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨hpe, -⟩, hp1⟩ := hp
      obtain ⟨-, hp2mem, hinf⟩ := mem_grEdgeAmbient.1 hpe
      refine Finset.mem_filter.2 ⟨hp2mem, ?_⟩
      rw [← hp1]; exact hinf
    · intro p₁ h₁ p₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      have e1 : p₁.1 = p₂.1 := by rw [h₁.2, h₂.2]
      exact Prod.ext e1 heq
    · intro L' hL'
      rw [Finset.mem_filter] at hL'
      refine ⟨(L, L'), ?_, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, hLP⟩, rfl⟩
      exact mem_grEdgeAmbient.2 ⟨hLmem, hL'.1, hL'.2⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The edge set is symmetric, so the second-coordinate count equals the first-coordinate one. -/
theorem card_grEdgeAmbient_filter_snd (S : Finset ι) (ell : ℕ)
    (P : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    ((grEdgeAmbient S ell).filter fun p => P p.2).card
      = ((grEdgeAmbient S ell).filter fun p => P p.1).card := by
  classical
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpe, hP⟩ := hp
    obtain ⟨h1, h2, hinf⟩ := mem_grEdgeAmbient.1 hpe
    exact ⟨mem_grEdgeAmbient.2 ⟨h2, h1, by rw [Prod.fst_swap, Prod.snd_swap, inf_comm]; exact hinf⟩,
      hP⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpe, hP⟩ := hp
    obtain ⟨h1, h2, hinf⟩ := mem_grEdgeAmbient.1 hpe
    refine ⟨p.swap, Finset.mem_filter.2 ⟨mem_grEdgeAmbient.2 ⟨h2, h1, ?_⟩, hP⟩, Prod.swap_swap p⟩
    rw [Prod.fst_swap, Prod.snd_swap, inf_comm]; exact hinf

/-- **The first-coordinate edge marginal is the uniform vertex distribution.** -/
theorem finsetProb_grEdgeAmbient_fst (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell)
    (hlt : ell < S.card) (P : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    finsetProb (grEdgeAmbient S ell) (fun p => P p.1) = finsetProb (grAmbient S ell) P := by
  classical
  have hdegpos : 0 < gauss2 ell (ell - 1) * (gauss2 (S.card - (ell - 1)) 1 - 1) := by
    have h := card_sliceFinset_filter_adjacent_pos (ι := ι) (B := coordSubspace S) ell hell
      (by rw [finrank_coordSubspace]; exact hlt)
    rwa [finrank_coordSubspace] at h
  have htot : (grEdgeAmbient S ell).card
      = (gauss2 ell (ell - 1) * (gauss2 (S.card - (ell - 1)) 1 - 1)) * (grAmbient S ell).card := by
    have h := card_grEdgeAmbient_filter_fst S ell hell (fun _ => True)
    simpa using h
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div,
    card_grEdgeAmbient_filter_fst S ell hell P, htot]
  push_cast
  rw [mul_div_mul_left]
  exact_mod_cast hdegpos.ne'

/-- **The second-coordinate edge marginal is the uniform vertex distribution.** -/
theorem finsetProb_grEdgeAmbient_snd (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell)
    (hlt : ell < S.card) (P : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    finsetProb (grEdgeAmbient S ell) (fun p => P p.2) = finsetProb (grAmbient S ell) P := by
  classical
  rw [← finsetProb_grEdgeAmbient_fst S ell hell hlt P, finsetProb_eq_card_div,
    finsetProb_eq_card_div, card_grEdgeAmbient_filter_snd]

/-! ### The edge set fibred over the `(ℓ+1)`-spaces

Ingredient (b) of Lemma 5.15: "a uniform `U' ∈ Gr(𝔽₂^E, ℓ₂+1)` together with a uniform ordered
pair of distinct `U₁, U₂ ∈ Gr(U', ℓ₂)` is a uniform edge of `Gr(𝔽₂^E, ℓ₂)`".  The structural half
is `Hardness.FourToOne.sliceEdge_eq_biUnion`; here it is transported to the `grAmbient` encoding
and turned into the probability inequality Step 3 uses, with the diagonal — which the pair
distribution contains and the edge distribution does not — accounted for at its exact mass
`1/(2^{ℓ+1}-1)`. -/

/-- The ordered pairs of `ℓ`-dimensional subspaces of a fixed subspace `W`: the sample space of
"two independent uniform elements of `Gr(W, ℓ)`", which is what Step 1 of Lemma 5.15 produces
after conditioning on `U'`.  Note this **includes** the diagonal. -/
def grPairsIn (W : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell ×ˢ
    sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell

theorem mem_grPairsIn {W : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ grPairsIn W ell ↔ p.1 ∈ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell ∧
      p.2 ∈ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell := by
  rw [grPairsIn, Finset.mem_product]

theorem card_sliceFinset_bot {W : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hW : Module.finrank (ZMod 2) W = ell + 1) :
    (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell).card = gauss2 (ell + 1) ell := by
  rw [card_sliceFinset_eq_gauss2 (bot_le : (⊥ : Submodule (ZMod 2) (F2Vec ι)) ≤ W) (by simp), hW]
  simp

theorem card_grPairsIn {W : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hW : Module.finrank (ZMod 2) W = ell + 1) :
    (grPairsIn W ell).card = gauss2 (ell + 1) ell * gauss2 (ell + 1) ell := by
  rw [grPairsIn, Finset.card_product, card_sliceFinset_bot hW]

open scoped Classical in
/-- **The edge set of `Gr(𝔽₂^S, ℓ)` fibred over `Gr(𝔽₂^S, ℓ+1)`.** -/
theorem grEdgeAmbient_eq_biUnion (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell) :
    grEdgeAmbient S ell
      = (grAmbient S (ell + 1)).biUnion
          fun W => (grPairsIn W ell).filter fun p => p.1 ≠ p.2 := by
  classical
  have h := sliceEdge_eq_biUnion (ι := ι) (coordSubspace S) ell hell
  rw [grEdgeAmbient, grAmbient_eq_sliceFinset, grAmbient_eq_sliceFinset]
  simp only [grPairsIn]
  convert h using 2

open scoped Classical in
/-- The fibres of `grEdgeAmbient_eq_biUnion` are pairwise disjoint. -/
theorem grPairsIn_pairwiseDisjoint (S : Finset ι) (ell : ℕ) :
    ∀ W₁ ∈ grAmbient S (ell + 1), ∀ W₂ ∈ grAmbient S (ell + 1), W₁ ≠ W₂ →
      Disjoint ((grPairsIn W₁ ell).filter fun p => p.1 ≠ p.2)
        ((grPairsIn W₂ ell).filter fun p => p.1 ≠ p.2) := by
  classical
  intro W₁ h₁ W₂ h₂ hne
  have hd := sliceEdge_fibre_disjoint (ι := ι) ell (mem_grAmbient.1 h₁).2 (mem_grAmbient.1 h₂).2 hne
  simpa only [grPairsIn] using hd

open scoped Classical in
/-- Counting the edges through the fibration: the `R`-part of the edge set is the disjoint union
of the `R`-parts of the fibres. -/
theorem card_grEdgeAmbient_filter_eq_sum (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell)
    (R : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) → Prop) :
    ((grEdgeAmbient S ell).filter R).card
      = ∑ W ∈ grAmbient S (ell + 1),
          ((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card := by
  classical
  rw [grEdgeAmbient_eq_biUnion S ell hell, Finset.filter_biUnion,
    Finset.card_biUnion (fun W₁ h₁ W₂ h₂ hne =>
      Finset.disjoint_filter_filter (grPairsIn_pairwiseDisjoint S ell W₁ h₁ W₂ h₂ hne))]
  exact Finset.sum_congr rfl fun W _ => by rw [Finset.filter_filter]

open scoped Classical in
/-- The edge set has at most `|Gr(𝔽₂^S, ℓ+1)| · [ℓ+1, ℓ]₂²` elements: each fibre is a set of
ordered pairs inside one `(ℓ+1)`-space. -/
theorem card_grEdgeAmbient_le (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell) :
    (grEdgeAmbient S ell).card
      ≤ (grAmbient S (ell + 1)).card * (gauss2 (ell + 1) ell * gauss2 (ell + 1) ell) := by
  classical
  rw [grEdgeAmbient_eq_biUnion S ell hell]
  refine le_trans (Finset.card_biUnion_le) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ (gauss2 (ell + 1) ell * gauss2 (ell + 1) ell)
    fun W hW => ?_) ?_
  · exact le_trans (Finset.card_filter_le _ _)
      (le_of_eq (card_grPairsIn (mem_grAmbient.1 hW).2))
  · rw [smul_eq_mul]

/-- `[ℓ+1, ℓ]₂ = 2^{ℓ+1} - 1`, as a real number. -/
theorem gauss2_succ_pred_real (ell : ℕ) :
    ((gauss2 (ell + 1) ell : ℕ) : ℝ) = (2 : ℝ) ^ (ell + 1) - 1 := by
  have h := gauss2_pred ell
  have : ((gauss2 (ell + 1) ell : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (ell + 1) := by exact_mod_cast h
  linarith

open Probability
open scoped Classical in
/-- **Ingredient (b) of Lemma 5.15 of TR26-179, in the form Step 3 uses.**

The average over a uniform `W ∈ Gr(𝔽₂^S, ℓ+1)` of the probability that a uniform *ordered pair*
of `ℓ`-spaces of `W` satisfies `R` is at most the probability that a uniform *edge* of
`Gr(𝔽₂^S, ℓ)` satisfies `R`, plus `1/(2^{ℓ+1}-1)` — the mass of the diagonal, which the pair
distribution charges and the edge distribution does not.  This is Equation (5.4)'s
"`(2^{ℓ₂+1}-1)^{-1}`" term. -/
theorem avg_grPairsIn_le (S : Finset ι) (ell : ℕ) (hell : 1 ≤ ell) (hS : ell + 1 ≤ S.card)
    (R : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) → Prop) :
    (∑ W ∈ grAmbient S (ell + 1), finsetProb (grPairsIn W ell) R)
        / ((grAmbient S (ell + 1)).card : ℝ)
      ≤ finsetProb (grEdgeAmbient S ell) R + 1 / ((2 : ℝ) ^ (ell + 1) - 1) := by
  classical
  set n : ℕ := gauss2 (ell + 1) ell with hn
  set m : ℕ := (grAmbient S (ell + 1)).card with hm
  -- the two ground sets are nonempty
  have hnpos : 0 < n := gauss2_pos (by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
    rw [hn, gauss2_succ_pred_real]
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (ell + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (ell + 1) := by
            refine pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hmpos : 0 < m := by
    rw [hm, card_grAmbient]
    exact gauss2_pos hS
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  -- abbreviations for the two edge counts
  set D : ℕ := ((grEdgeAmbient S ell).filter R).card with hD
  set e : ℕ := (grEdgeAmbient S ell).card with he
  have hDe : D ≤ e := by rw [hD, he]; exact Finset.card_filter_le _ _
  have hele : e ≤ m * (n * n) := card_grEdgeAmbient_le S ell hell
  -- the fibrewise bound
  have hfib : ∀ W ∈ grAmbient S (ell + 1),
      finsetProb (grPairsIn W ell) R
        ≤ (((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card : ℝ) / ((n : ℝ) * (n : ℝ))
          + 1 / (n : ℝ) := by
    intro W hW
    have hcard : (grPairsIn W ell).card = n * n := card_grPairsIn (mem_grAmbient.1 hW).2
    have hsplit : ((grPairsIn W ell).filter R).card
        ≤ ((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card + n := by
      have hdec := Finset.card_filter_add_card_filter_not
        (s := (grPairsIn W ell).filter R)
        (p := fun p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) => p.1 ≠ p.2)
      have h1set : ((grPairsIn W ell).filter R).filter (fun p => p.1 ≠ p.2)
          = (grPairsIn W ell).filter (fun p => p.1 ≠ p.2 ∧ R p) := by
        ext p
        simp only [Finset.mem_filter]
        tauto
      have h1 := congrArg Finset.card h1set
      have h2 : (((grPairsIn W ell).filter R).filter fun p => ¬ p.1 ≠ p.2).card
          ≤ (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp
          exact (mem_grPairsIn.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
        · intro p hp q hq hpq
          have hpq' : p.1 = q.1 := hpq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, not_not] at hp hq
          exact Prod.ext hpq' (by rw [← hp.2, hpq', hq.2])
      have h2' : (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell).card = n :=
        (card_sliceFinset_bot (mem_grAmbient.1 hW).2).trans hn.symm
      omega
    rw [finsetProb_eq_card_div, hcard]
    have hcast : (((grPairsIn W ell).filter R).card : ℝ)
        ≤ (((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card : ℝ) + (n : ℝ) := by
      exact_mod_cast hsplit
    have hrw : (((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card : ℝ)
          / ((n : ℝ) * (n : ℝ)) + 1 / (n : ℝ)
        = ((((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card : ℝ) + (n : ℝ))
            / ((n : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hrw]
    push_cast
    gcongr
  -- sum the fibrewise bound
  have hsum : (∑ W ∈ grAmbient S (ell + 1), finsetProb (grPairsIn W ell) R)
      ≤ (D : ℝ) / ((n : ℝ) * (n : ℝ)) + (m : ℝ) / (n : ℝ) := by
    refine le_trans (Finset.sum_le_sum hfib) ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ← hm]
    have hDsum : ((D : ℕ) : ℝ)
        = ∑ W ∈ grAmbient S (ell + 1),
            (((grPairsIn W ell).filter fun p => p.1 ≠ p.2 ∧ R p).card : ℝ) := by
      rw [hD, card_grEdgeAmbient_filter_eq_sum S ell hell R]
      push_cast
      rfl
    rw [hDsum]
    have : (m : ℝ) * (1 / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by ring
    rw [this]
  -- divide by `m` and compare with the edge probability
  have hkey : ((D : ℝ) / ((n : ℝ) * (n : ℝ)) + (m : ℝ) / (n : ℝ)) / (m : ℝ)
      ≤ finsetProb (grEdgeAmbient S ell) R + 1 / ((2 : ℝ) ^ (ell + 1) - 1) := by
    have hnn : ((2 : ℝ) ^ (ell + 1) - 1) = (n : ℝ) := (gauss2_succ_pred_real ell).symm
    rw [hnn]
    have hsplit : ((D : ℝ) / ((n : ℝ) * (n : ℝ)) + (m : ℝ) / (n : ℝ)) / (m : ℝ)
        = (D : ℝ) / ((n : ℝ) * (n : ℝ) * (m : ℝ)) + 1 / (n : ℝ) := by
      field_simp
    rw [hsplit]
    have hDedge : (D : ℝ) / ((n : ℝ) * (n : ℝ) * (m : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) R := by
      rw [finsetProb_eq_card_div, ← hD, ← he]
      rcases Nat.eq_zero_or_pos e with hz | hpos
      · have hDz : D = 0 := by omega
        rw [hDz, hz]
        simp
      · have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hpos
        have hleR : (e : ℝ) ≤ (n : ℝ) * (n : ℝ) * (m : ℝ) := by
          have : (e : ℝ) ≤ ((m * (n * n) : ℕ) : ℝ) := by exact_mod_cast hele
          push_cast at this
          linarith
        refine div_le_div_of_nonneg_left (by positivity) heR hleR
    linarith
  refine le_trans ?_ hkey
  exact div_le_div_of_nonneg_right hsum hmR.le

/-! ### The Gaussian-binomial estimate of Theorem 3.3 -/

/-- **The Gaussian-binomial estimate** behind "`ℙ_L[F[L] ≠ F'[L]] ≤ 2^{-q}`" in the proof of
Theorem 3.2/3.3: `[n q]·[n-q, ℓ-q] ≤ 2^{ℓ²}·[n ℓ]`.

Proof: bracket each factor by `2^{p(t-p)} ≤ [t p] ≤ 2^{p(t-p)+p}` and compare exponents.  With
`n = ℓ + a` and `ℓ = q + b` the required inequality is `q + b ≤ q² + qb + b²`, which holds because
`b ≥ 1` (that is exactly the hypothesis `q + 1 ≤ ℓ`). -/
theorem gauss2_zoom_estimate (n ell q : ℕ) (hn : q + ell ≤ n) (hq : q + 1 ≤ ell) :
    gauss2 n q * gauss2 (n - q) (ell - q) ≤ 2 ^ (ell * ell) * gauss2 n ell := by
  obtain ⟨a, rfl⟩ : ∃ a, n = ell + a := ⟨n - ell, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, ell = q + b := ⟨ell - q, by omega⟩
  have hb : 1 ≤ b := by omega
  have e1 : q + b + a - q = b + a := by omega
  have e2 : q + b - q = b := by omega
  rw [e1, e2]
  have h1 : gauss2 (q + b + a) q ≤ 2 ^ (q * (b + a) + q) := by
    have := gauss2_le_two_pow_tight (q + b + a) q
    have he : q + b + a - q = b + a := by omega
    rwa [he] at this
  have h2 : gauss2 (b + a) b ≤ 2 ^ (b * a + b) := by
    have := gauss2_le_two_pow_tight (b + a) b
    have he : b + a - b = a := by omega
    rwa [he] at this
  have h3 : 2 ^ ((q + b) * a) ≤ gauss2 (q + b + a) (q + b) := by
    have := two_pow_le_gauss2 (t := q + b + a) (p := q + b) (by omega)
    have he : q + b + a - (q + b) = a := by omega
    rwa [he] at this
  have hexp : q * (b + a) + q + (b * a + b) ≤ (q + b) * (q + b) + (q + b) * a := by
    have hqb : q ≤ q * b := by nlinarith
    have hbb : b ≤ b * b := by nlinarith
    nlinarith
  calc gauss2 (q + b + a) q * gauss2 (b + a) b
      ≤ 2 ^ (q * (b + a) + q) * 2 ^ (b * a + b) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (q * (b + a) + q + (b * a + b)) := by rw [← pow_add]
    _ ≤ 2 ^ ((q + b) * (q + b) + (q + b) * a) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ ((q + b) * (q + b)) * 2 ^ ((q + b) * a) := by rw [pow_add]
    _ ≤ 2 ^ ((q + b) * (q + b)) * gauss2 (q + b + a) (q + b) := Nat.mul_le_mul_left _ h3

end AppendixD

/-! ### Lemma D.6: the Grassmann expansion theorem -/

/-- **Lemma D.6 of TR26-179** (the Grassmann expansion theorem), in the ambient encoding of this
file, with its constant named rather than existentially quantified — for the same reason
`Theorem33At` names its own: the property is *upward closed* in `C`, so its applications need
an upper bound on it.

`GrExpansionAt C` says: for `n - q ≥ ℓ ≥ q + 1` (written `q + ℓ ≤ |S|` and `q + 1 ≤ ℓ`), if every
zoom window `{L | Q ⊆ L ⊆ W}` with `dim Q = q` and `codim W = q` carries at most a `2^{-Cq²}`
fraction of `𝓛`, then

`ℙ_{(L₁,L₂) ∼ 𝒢(𝔽₂^S, ℓ)}[L₁, L₂ ∈ 𝓛] ≤ 2^{-q+2}·ℙ_{L ∈ Gr(𝔽₂^S, ℓ)}[L ∈ 𝓛]`.

The hypothesis is satisfiable: `𝓛 = ∅` satisfies it with both sides `0`, and a singleton
`𝓛 = {L₀}` satisfies it for every `C` once `|S|` is large, since a zoom window of an `ℓ`-space
inside a `(|S|-q)`-space has `[|S|-2q, ℓ-q]₂` elements.  The conclusion is non-trivial:
`𝓛 = Gr(𝔽₂^S, ℓ)` makes the left side `1` and the right side `2^{-q+2}`, so it fails for `q ≥ 3`
— consistent, since that `𝓛` violates the hypothesis. -/
def GrExpansionAt (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (𝓛 : Submodule (ZMod 2) (F2Vec ι) → Prop),
    q + ell ≤ S.card → q + 1 ≤ ell →
    (∀ Q W : Submodule (ZMod 2) (F2Vec ι), Q ≤ W → W ≤ coordSubspace S →
        Module.finrank (ZMod 2) Q = q →
        Module.finrank (ZMod 2) W = S.card - q →
        finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)) →
      finsetProb (grEdgeAmbient S ell) (fun p => 𝓛 p.1 ∧ 𝓛 p.2)
        ≤ (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) * finsetProb (grAmbient S ell) 𝓛

/-! #### Lemma D.6 in the `Fin n` matrix model, and the three ingredients

`GrExpansionAt` is stated in the ambient encoding of `Hardness.FourToOne.Prelim.Ambient`, while
both of Appendix D's inputs — Lemma D.5 (`Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global`)
and Lemma D.3 (`Hardness.FourToOne.isRestrictionGlobal_colIndicator_of_TR`) — are stated in the
`Fin n` matrix model.  `GrExpansionFin` is the same statement at `ι = Fin n`, `S = univ`, where
the two inputs apply directly. -/

/-- **Lemma D.6 in the `Fin n` model**: `GrExpansionAt` specialised to `ι = Fin n`, `S = univ`
(so `coordSubspace S = ⊤` and the zoom-out condition `W ≤ coordSubspace S` is vacuous). -/
def GrExpansionFin (C : ℝ) : Prop :=
  ∀ (n ell q : ℕ) (𝓛 : Submodule (ZMod 2) (F2Vec (Fin n)) → Prop),
    q + ell ≤ n → q + 1 ≤ ell →
    (∀ Q W : Submodule (ZMod 2) (F2Vec (Fin n)), Q ≤ W →
        Module.finrank (ZMod 2) Q = q →
        Module.finrank (ZMod 2) W = n - q →
        finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)) →
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (fun p => 𝓛 p.1 ∧ 𝓛 p.2)
        ≤ (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ))
            * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛

/-- A bijection between the two ground sets that matches the two events transports `finsetProb`. -/
theorem finsetProb_bij {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β)
    (P : α → Prop) (Q : β → Prop)
    (hmaps : ∀ a ∈ s, f a ∈ t)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ t, ∃ a ∈ s, f a = b)
    (hPQ : ∀ a ∈ s, P a ↔ Q (f a)) :
    finsetProb s P = finsetProb t Q := by
  classical
  have hcard : s.card = t.card :=
    Finset.card_bij (fun a _ => f a) hmaps
      (fun a₁ h₁ a₂ h₂ hh => hinj a₁ h₁ a₂ h₂ hh)
      (fun b hb => by obtain ⟨a, ha, hab⟩ := hsurj b hb; exact ⟨a, ha, hab⟩)
  have hfilter : (s.filter P).card = (t.filter Q).card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨hmaps a ha.1, (hPQ a ha.1).1 ha.2⟩
    · intro a₁ h₁ a₂ h₂ hh
      exact hinj a₁ (Finset.mem_filter.1 h₁).1 a₂ (Finset.mem_filter.1 h₂).1 hh
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨a, ha, rfl⟩ := hsurj b hb.1
      exact ⟨a, Finset.mem_filter.2 ⟨ha, (hPQ a ha).2 hb.2⟩, rfl⟩
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, hcard, hfilter]

/-- `𝔽₂^{univ} = 𝔽₂^ι`. -/
theorem coordSubspace_univ_eq_top {κ : Type*} [Fintype κ] [DecidableEq κ] :
    coordSubspace (Finset.univ : Finset κ) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  exact mem_coordSubspace_iff.2 fun i hi => absurd (Finset.mem_univ i) hi

/-- **Lemma D.6, the transport step.**  If, in the `Fin |S|` model, every `𝓛` satisfying the
zoom-window hypothesis of `GrExpansionAt` at `(ℓ, q, C)` has `ℙ_edge[L₁, L₂ ∈ 𝓛] ≤ b·ℙ[L ∈ 𝓛]`,
then the same bound holds in the ambient encoding at `(ι, S)`.

The proof fixes a linear isomorphism `𝔽₂^{Fin |S|} ≅ 𝔽₂^S` (`LinearEquiv.ofFinrankEq`; the two
dimensions agree).  Pushing submodules forward along the resulting injection
`g : 𝔽₂^{Fin |S|} → 𝔽₂^ι` is an order isomorphism onto `{U | U ≤ 𝔽₂^S}` preserving `finrank` and
`⊓`, hence carries `grAmbient`, `grEdgeAmbient` and `zoomAmbient` bijectively onto their ambient
counterparts; `finsetProb` is invariant under a bijection of the ground set (`finsetProb_bij`). -/
theorem grExpansion_bound_of_fin.{u} {C b : ℝ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (h : ∀ (𝓛 : Submodule (ZMod 2) (F2Vec (Fin S.card)) → Prop),
      (∀ Q W : Submodule (ZMod 2) (F2Vec (Fin S.card)), Q ≤ W →
        Module.finrank (ZMod 2) Q = q → Module.finrank (ZMod 2) W = S.card - q →
        finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)) →
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin S.card)) ell)
        (fun p => 𝓛 p.1 ∧ 𝓛 p.2) ≤
        b * finsetProb (grAmbient (Finset.univ : Finset (Fin S.card)) ell) 𝓛)
    (𝓛 : Submodule (ZMod 2) (F2Vec ι) → Prop)
    (hzoom : ∀ Q W : Submodule (ZMod 2) (F2Vec ι), Q ≤ W → W ≤ coordSubspace S →
      Module.finrank (ZMod 2) Q = q → Module.finrank (ZMod 2) W = S.card - q →
      finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)) :
    finsetProb (grEdgeAmbient S ell) (fun p => 𝓛 p.1 ∧ 𝓛 p.2) ≤
      b * finsetProb (grAmbient S ell) 𝓛 := by
  classical
  have hfr : Module.finrank (ZMod 2) (F2Vec (Fin S.card))
      = Module.finrank (ZMod 2) (coordSubspace S) := by
    rw [finrank_coordSubspace, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : F2Vec (Fin S.card) ≃ₗ[ZMod 2] (coordSubspace S) :=
    LinearEquiv.ofFinrankEq _ _ hfr
  let g : F2Vec (Fin S.card) →ₗ[ZMod 2] F2Vec ι :=
    (coordSubspace S).subtype.comp (e : F2Vec (Fin S.card) →ₗ[ZMod 2] (coordSubspace S))
  have hginj : Function.Injective g := by
    intro a b hab
    have hval : ((e a : coordSubspace S) : F2Vec ι) = ((e b : coordSubspace S) : F2Vec ι) := hab
    exact e.injective (Subtype.ext hval)
  have hgrange : LinearMap.range g = coordSubspace S := by
    refine le_antisymm ?_ ?_
    · rintro x ⟨v, rfl⟩
      exact (e v).2
    · intro x hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [g]⟩
  set Ψ : Submodule (ZMod 2) (F2Vec (Fin S.card)) → Submodule (ZMod 2) (F2Vec ι) :=
    fun V => Submodule.map g V with hΨdef
  have hΨle : ∀ V, Ψ V ≤ coordSubspace S := by
    intro V
    have hle : Submodule.map g V ≤ LinearMap.range g := by
      rw [← Submodule.map_top]
      exact Submodule.map_mono le_top
    rw [hgrange] at hle
    exact hle
  have hΨrank : ∀ V, Module.finrank (ZMod 2) (Ψ V) = Module.finrank (ZMod 2) V :=
    fun V => ((Submodule.equivMapOfInjective g hginj V).finrank_eq).symm
  have hΨmono : ∀ V₁ V₂, Ψ V₁ ≤ Ψ V₂ ↔ V₁ ≤ V₂ :=
    fun V₁ V₂ => Submodule.map_le_map_iff_of_injective hginj V₁ V₂
  have hΨinj : Function.Injective Ψ := Submodule.map_injective_of_injective hginj
  have hΨsurj : ∀ U : Submodule (ZMod 2) (F2Vec ι), U ≤ coordSubspace S → ∃ V, Ψ V = U := by
    intro U hU
    refine ⟨Submodule.comap g U, ?_⟩
    have hmc : Submodule.map g (Submodule.comap g U) = LinearMap.range g ⊓ U :=
      Submodule.map_comap_eq g U
    rw [hgrange, inf_eq_right.2 hU] at hmc
    exact hmc
  have hΨinf : ∀ V₁ V₂, Ψ (V₁ ⊓ V₂) = Ψ V₁ ⊓ Ψ V₂ :=
    fun V₁ V₂ => Submodule.map_inf g hginj
  -- the pulled-back collection
  set 𝓛' : Submodule (ZMod 2) (F2Vec (Fin S.card)) → Prop := fun V => 𝓛 (Ψ V) with h𝓛'
  -- the zoom hypothesis transports
  have hzoom' : ∀ Q W : Submodule (ZMod 2) (F2Vec (Fin S.card)), Q ≤ W →
      Module.finrank (ZMod 2) Q = q →
      Module.finrank (ZMod 2) W = S.card - q →
      finsetProb (zoomAmbient ell Q W) 𝓛' ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2) := by
    intro Q W hQW hQd hWd
    have hz := hzoom (Ψ Q) (Ψ W) ((hΨmono Q W).2 hQW) (hΨle W)
      (by rw [hΨrank, hQd]) (by rw [hΨrank, hWd])
    refine le_trans (le_of_eq ?_) hz
    refine finsetProb_bij _ _ Ψ _ _ ?_ (fun a _ b _ hh => hΨinj hh) ?_ (fun _ _ => Iff.rfl)
    · intro V hV
      obtain ⟨h1, h2, h3⟩ := mem_zoomAmbient.1 hV
      exact mem_zoomAmbient.2 ⟨(hΨmono _ _).2 h1, (hΨmono _ _).2 h2, by rw [hΨrank, h3]⟩
    · intro U hU
      obtain ⟨h1, h2, h3⟩ := mem_zoomAmbient.1 hU
      obtain ⟨V, rfl⟩ := hΨsurj U (le_trans h2 (hΨle W))
      exact ⟨V, mem_zoomAmbient.2 ⟨(hΨmono _ _).1 h1, (hΨmono _ _).1 h2,
        by rw [← hΨrank, h3]⟩, rfl⟩
  -- the two probabilities of the conclusion transport
  have hV : finsetProb (grAmbient (Finset.univ : Finset (Fin S.card)) ell) 𝓛'
      = finsetProb (grAmbient S ell) 𝓛 := by
    refine finsetProb_bij _ _ Ψ _ _ ?_ (fun a _ b _ hh => hΨinj hh) ?_ (fun _ _ => Iff.rfl)
    · intro V hV
      obtain ⟨_, h2⟩ := mem_grAmbient.1 hV
      exact mem_grAmbient.2 ⟨hΨle V, by rw [hΨrank, h2]⟩
    · intro U hU
      obtain ⟨h1, h2⟩ := mem_grAmbient.1 hU
      obtain ⟨V, rfl⟩ := hΨsurj U h1
      exact ⟨V, mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
        by rw [← hΨrank, h2]⟩, rfl⟩
  have hE : finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin S.card)) ell)
        (fun p => 𝓛' p.1 ∧ 𝓛' p.2)
      = finsetProb (grEdgeAmbient S ell) (fun p => 𝓛 p.1 ∧ 𝓛 p.2) := by
    refine finsetProb_bij _ _ (fun p => (Ψ p.1, Ψ p.2)) _ _ ?_ ?_ ?_ (fun _ _ => Iff.rfl)
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_grEdgeAmbient.1 hp
      obtain ⟨_, h1d⟩ := mem_grAmbient.1 h1
      obtain ⟨_, h2d⟩ := mem_grAmbient.1 h2
      refine mem_grEdgeAmbient.2 ⟨mem_grAmbient.2 ⟨hΨle _, by rw [hΨrank, h1d]⟩,
        mem_grAmbient.2 ⟨hΨle _, by rw [hΨrank, h2d]⟩, ?_⟩
      rw [← hΨinf, hΨrank, h3]
    · intro p₁ _ p₂ _ hh
      have h1 : Ψ p₁.1 = Ψ p₂.1 := congrArg Prod.fst hh
      have h2 : Ψ p₁.2 = Ψ p₂.2 := congrArg Prod.snd hh
      exact Prod.ext (hΨinj h1) (hΨinj h2)
    · intro pr hpr
      obtain ⟨h1, h2, h3⟩ := mem_grEdgeAmbient.1 hpr
      obtain ⟨h1le, h1d⟩ := mem_grAmbient.1 h1
      obtain ⟨h2le, h2d⟩ := mem_grAmbient.1 h2
      obtain ⟨V₁, hV₁⟩ := hΨsurj pr.1 h1le
      obtain ⟨V₂, hV₂⟩ := hΨsurj pr.2 h2le
      refine ⟨(V₁, V₂), mem_grEdgeAmbient.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
          by rw [← hΨrank, hV₁, h1d]⟩
      · exact mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
          by rw [← hΨrank, hV₂, h2d]⟩
      · rw [← hΨrank, hΨinf, hV₁, hV₂]; exact h3
      · rw [hV₁, hV₂]
  have hmain := h 𝓛' hzoom'
  rw [hV, hE] at hmain
  exact hmain

/-- `GrExpansionFin C` implies `GrExpansionAt C`: Lemma D.6 transported from the `Fin n` model to
the ambient encoding at the same constant. -/
theorem grExpansionAt_of_fin.{u} {C : ℝ} (h : GrExpansionFin C) : GrExpansionAt.{u} C := by
  intro ι _ _ S ell q 𝓛 hn hq hzoom
  exact grExpansion_bound_of_fin S ell q
    (fun 𝓛' hz => h S.card ell q 𝓛' hn hq hz) 𝓛 hzoom

/-! #### Lemma D.6: the Appendix D sampling identity

Write `f = 1[rank X = ℓ ∧ col X ∈ 𝓛]` for the column indicator on `𝔽₂^{n×ℓ}` (Definition D.2's
transfer, `Grassmann.MZ.colIndicator`).  Two facts connect `f` to the Grassmann graph — see the
docstrings of `avgOn_colIndicator_eq_fullRankProb_mul` and `edgeProb_mul_le_innerAvg_of_degree`.
The constant `c` of `exists_sampling_constant` is `ℙ_X[rank X = ℓ]`, which is `fullRankProb`; the
three pieces — positivity, the vertex identity and the edge inequality — are stated separately. -/

/-! ##### The vertex half

`Hardness.FourToOne.AppendixD.ColumnFibration` proves the one fact this needs: `X ↦ col X` has
**constant** fibres of size `|GL_ℓ(𝔽₂)|` over `Gr(𝔽₂^n, ℓ)`, so the column space of a uniform
full-rank `X` is a uniform Grassmann vertex. -/

/-- `Gr(𝔽₂^{Fin n}, ℓ)` in the ambient encoding is `grFin`. -/
theorem grAmbient_univ_eq_grFin (n ell : ℕ) :
    grAmbient (Finset.univ : Finset (Fin n)) ell = grFin n ell := by
  ext L
  rw [mem_grAmbient, mem_grFin, coordSubspace_univ_eq_top]
  exact ⟨fun h => h.2, fun h => ⟨le_top, h⟩⟩

/-- `ℙ_X[rank X = ℓ]` on `𝔽₂^{n×ℓ}`: the column indicator of the *whole* Grassmannian. -/
def fullRankProb (n ell : ℕ) : ℝ :=
  Grassmann.EKL.avgOn Finset.univ
    (Grassmann.MZ.colIndicator ell (Set.univ : Set (Submodule (ZMod 2) (F2Vec (Fin n)))))

/-- `ℙ_X[rank X = ℓ]` as an explicit ratio: `|GL_ℓ(𝔽₂)| · [n ℓ]₂ / 2^{nℓ}`. -/
theorem fullRankProb_eq {n ell : ℕ} :
    fullRankProb n ell
      = (glCard ell : ℝ) * ((grFin n ell).card : ℝ)
          / (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) :=
  avgOn_colIndicator_univ

/-- **Sampling identity, part 1.**  `ℙ_X[rank X = ℓ] > 0` as soon as `ℓ ≤ n`: the column fibre is
nonempty (`glCard_pos`) and so is `Gr(𝔽₂^n, ℓ)` (`card_grFin_pos`). -/
theorem fullRankProb_pos {n ell : ℕ} (hn : ell ≤ n) : 0 < fullRankProb n ell := by
  rw [fullRankProb_eq]
  have hgr : 0 < ((grFin n ell).card : ℝ) := by exact_mod_cast card_grFin_pos hn
  have hgl : 0 < (glCard ell : ℝ) := by exact_mod_cast glCard_pos ell
  have hN : 0 < (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Grassmann.EKL.Bil (ZMod 2) n ell)
  positivity


/-- **Sampling identity, part 2: the vertex identity.**  For a *fixed* `ℓ`-dimensional
`L ⊆ 𝔽₂^n`, the number of `X ∈ 𝔽₂^{n×ℓ}` with `col X = L` is `∏_{k<ℓ}(2^ℓ - 2^k) = |GL_ℓ(𝔽₂)|`
(`Grassmann.MZ.card_spanningTuples`, after identifying `X` with its tuple of columns), the same
for every such `L`.  So conditioned on `rank X = ℓ` the column space is a **uniform** vertex of
`Gr(𝔽₂^n, ℓ)`, and `𝔼[1[rank X = ℓ ∧ col X ∈ 𝓛]] = ℙ_X[rank X = ℓ] · ℙ_L[L ∈ 𝓛]`.

No hypothesis on `𝓛` is needed: both sides only ever see `ℓ`-dimensional members of `𝓛`. -/
theorem avgOn_colIndicator_eq_fullRankProb_mul {n ell : ℕ} (hn : ell ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛)
      = fullRankProb n ell
          * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) (fun L => L ∈ 𝓛) := by
  classical
  rw [avgOn_colIndicator_eq, fullRankProb_eq, finsetProb_eq_card_div, grAmbient_univ_eq_grFin]
  have hB : (0 : ℝ) < ((grFin n ell).card : ℝ) := by exact_mod_cast card_grFin_pos hn
  have hN : (0 : ℝ) < (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Grassmann.EKL.Bil (ZMod 2) n ell)
  field_simp

/-- **Sampling identity, part 3: the edge inequality.**  Appendix D says that, conditioned on
`rank X = ℓ ∧ Y₁ ∉ col X ∧ Y₂ ≠ 0`, the pair `(col X, col(X + Y₁Y₂))` is a *uniformly* random
ordered Grassmann edge.  Only one half of that is needed here:
`Hardness.FourToOne.card_edgeFibre_ge` gives a **lower** bound `|GL_ℓ(𝔽₂)|·2^{ℓ-1}` on the number
of triples realising a given edge, by an explicit injection, so neither the well-definedness of the
map on the conditioning event nor an exact fibre count is required.

Summing that over the edges with both endpoints in `𝓛`
(`Hardness.FourToOne.card_filter_mem_ge_of_card_fibre_ge`) and feeding the result to
`Hardness.FourToOne.le_innerAvg_of_certified` gives the bound
`(a/8)·ℙ_X[rank X = ℓ]·ℙ_edge[L₁, L₂ ∈ 𝓛] ≤ ⟨f, 𝒯f⟩`, for every `a` satisfying the integer
degree comparison `hnum`.  The numeric step needs the Grassmann degree **exactly**,
`[ℓ, ℓ-1]·([n-ℓ+1, 1] - 1) = (2^ℓ-1)(2^{n-ℓ+1}-2)`: the crude bracketing `[ℓ, ℓ-1] ≥ 2^{ℓ-1}` is
not enough, it fails at `n = ℓ+1`.  `edgeProb_mul_le_innerAvg` (`3/8`),
`edgeProb_mul_le_innerAvg_seven_eighths` (`7/8`) and `edgeProb_mul_le_innerAvg_interior_nine`
(`255/256`) are special cases. -/
theorem edgeProb_mul_le_innerAvg_of_degree {n ell : ℕ} (hell : 2 ≤ ell) (hn : ell + 1 ≤ n)
    (a : ℝ) (hnum : a * (2 : ℝ) ^ n ≤ 4 * (((2 ^ ell - 1) * (2 ^ (n - ell + 1) - 2) : ℕ) : ℝ))
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    (a : ℝ) / 8 * fullRankProb n ell
        * finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
            (fun p => p.1 ∈ 𝓛 ∧ p.2 ∈ 𝓛)
      ≤ Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛)
          (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛)) := by
  classical
  have hell1 : 1 ≤ ell := by omega
  have hlt : ell < n := by omega
  -- the edge set, and the triples that realise it
  set E : Finset (Submodule (ZMod 2) (F2Vec (Fin n)) × Submodule (ZMod 2) (F2Vec (Fin n))) :=
    (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell).filter
      (fun p => p.1 ∈ 𝓛 ∧ p.2 ∈ 𝓛) with hE
  set g : Grassmann.EKL.Bil (ZMod 2) n ell × Matrix (Fin n) (Fin 1) (ZMod 2)
      × Matrix (Fin 1) (Fin ell) (ZMod 2) →
      Submodule (ZMod 2) (F2Vec (Fin n)) × Submodule (ZMod 2) (F2Vec (Fin n)) :=
    fun t => (LinearMap.range t.1.mulVecLin,
      LinearMap.range (t.1 + t.2.1 * t.2.2).mulVecLin) with hg
  set S := Finset.univ.filter (fun t => g t ∈ E) with hS
  -- (a) every triple in `S` certifies the product of indicators
  have hcert : ∀ t ∈ S, 1 ≤ Grassmann.MZ.colIndicator ell 𝓛 t.1
      * Grassmann.MZ.colIndicator ell 𝓛 (t.1 + t.2.1 * t.2.2) := by
    intro t ht
    rw [hS, Finset.mem_filter] at ht
    obtain ⟨hmem, h𝓛⟩ := Finset.mem_filter.1 ht.2
    obtain ⟨h1, h2, -⟩ := mem_grEdgeAmbient.1 hmem
    have hd1 := (mem_grAmbient.1 h1).2
    have hd2 := (mem_grAmbient.1 h2).2
    have e1 : Grassmann.MZ.colIndicator ell 𝓛 t.1 = 1 := by
      unfold Grassmann.MZ.colIndicator
      rw [if_pos ⟨by rw [← Matrix.finrank_range_mulVecLin]; exact hd1, h𝓛.1⟩]
    have e2 : Grassmann.MZ.colIndicator ell 𝓛 (t.1 + t.2.1 * t.2.2) = 1 := by
      unfold Grassmann.MZ.colIndicator
      rw [if_pos ⟨by rw [← Matrix.finrank_range_mulVecLin]; exact hd2, h𝓛.2⟩]
    rw [e1, e2, mul_one]
  -- (b) the fibre lower bound, summed over the edges
  have hcard : glCard ell * 2 ^ (ell - 1) * E.card ≤ S.card := by
    rw [hS]
    refine card_filter_mem_ge_of_card_fibre_ge g E _ ?_
    intro p hp
    obtain ⟨hmem, -⟩ := Finset.mem_filter.1 (hE ▸ hp)
    obtain ⟨h1, h2, hinf⟩ := mem_grEdgeAmbient.1 hmem
    have hfil : (Finset.univ.filter fun t => g t = p)
        = Finset.univ.filter fun t : Grassmann.EKL.Bil (ZMod 2) n ell ×
            Matrix (Fin n) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin ell) (ZMod 2) =>
          LinearMap.range t.1.mulVecLin = p.1 ∧
            LinearMap.range (t.1 + t.2.1 * t.2.2).mulVecLin = p.2 := by
      refine Finset.filter_congr fun t _ => ?_
      rw [hg]
      exact Prod.ext_iff
    rw [hfil]
    exact card_edgeFibre_ge hell1 (mem_grAmbient.1 h1).2 (mem_grAmbient.1 h2).2 hinf
  -- (c) the resulting lower bound on `⟨f, 𝒯f⟩`
  have hinner := le_innerAvg_of_certified (Grassmann.MZ.colIndicator ell 𝓛)
    (fun X => by rcases Grassmann.MZ.colIndicator_mem_zero_one ell 𝓛 X with h | h <;> rw [h] <;> norm_num)
    S hcert
  -- (d) the arithmetic
  set N : ℝ := (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) with hN
  have hN₁ : Fintype.card (Matrix (Fin n) (Fin 1) (ZMod 2)) = 2 ^ n := by
    change Fintype.card (Fin n → Fin 1 → ZMod 2) = _
    simp
  have hN₂ : Fintype.card (Matrix (Fin 1) (Fin ell) (ZMod 2)) = 2 ^ ell := by
    change Fintype.card (Fin 1 → Fin ell → ZMod 2) = _
    simp
  rw [hN₁, hN₂] at hinner
  push_cast at hinner
  refine le_trans ?_ hinner
  -- the Grassmann edge count
  set B : ℕ := (grAmbient (Finset.univ : Finset (Fin n)) ell).card with hB
  set deg : ℕ := Grassmann.NonExpanding.gauss2 ell (ell - 1)
      * (Grassmann.NonExpanding.gauss2
          ((Finset.univ : Finset (Fin n)).card - (ell - 1)) 1 - 1) with hdeg
  have htot : (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell).card = deg * B := by
    have h := card_grEdgeAmbient_filter_fst (Finset.univ : Finset (Fin n)) ell hell1
      (fun _ => True)
    simpa [hdeg, hB] using h
  have hcardu : (Finset.univ : Finset (Fin n)).card = n := by simp
  -- the exact degree `deg = (2^ℓ - 1)(2^{n-ℓ+1} - 2)`
  have hdegval : deg = (2 ^ ell - 1) * (2 ^ (n - ell + 1) - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, ell = m + 1 := ⟨ell - 1, by omega⟩
    have h1 : Grassmann.NonExpanding.gauss2 (m + 1) m = 2 ^ (m + 1) - 1 := by
      have := Grassmann.NonExpanding.gauss2_pred m
      omega
    have h2 : Grassmann.NonExpanding.gauss2 (n - m) 1 = 2 ^ (n - m) - 1 := by
      have := Grassmann.NonExpanding.gauss2_one_add_one (n - m)
      omega
    have hnm : n - (m + 1) + 1 = n - m := by omega
    rw [hdeg, hcardu, Nat.add_sub_cancel, h1, h2, hnm]
    congr 1 <;> omega
  have hdegge : a * (2 : ℝ) ^ n ≤ 4 * (deg : ℝ) := by simpa [hdegval] using hnum
  have hBpos : 0 < B := by
    rw [hB, grAmbient_univ_eq_grFin]
    exact card_grFin_pos (by omega)
  have hdegpos : 0 < deg := by
    rw [hdegval]
    apply Nat.mul_pos
    · have hh : 1 < (2 : ℕ) ^ ell := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) hell
        norm_num at this
        omega
      omega
    · have hh : 4 ≤ (2 : ℕ) ^ (n - ell + 1) :=
        (show (4 : ℕ) = 2 ^ 2 by norm_num).trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos (α := Grassmann.EKL.Bil (ZMod 2) n ell)
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
  have hdr : (0 : ℝ) < (deg : ℝ) := by exact_mod_cast hdegpos
  have hEnn : (0 : ℝ) ≤ (E.card : ℝ) := by positivity
  have hDnn : (0 : ℝ) ≤ (glCard ell : ℝ) := by positivity
  rw [fullRankProb_eq, ← grAmbient_univ_eq_grFin, ← hB, ← hN,
    finsetProb_eq_card_div, htot, ← hE]
  push_cast
  -- the left side is one fraction
  have hLHS : (a : ℝ) / 8 * ((glCard ell : ℝ) * (B : ℝ) / N) * ((E.card : ℝ) / ((deg : ℝ) * (B : ℝ)))
      = ((a : ℝ) * (glCard ell : ℝ) * (E.card : ℝ)) / (8 * N * (deg : ℝ)) := by
    field_simp
  rw [hLHS]
  -- the numeric comparison
  have hcore : (a : ℝ) * 2 ^ n * 2 ^ ell ≤ 2 ^ (ell - 1) * 8 * (deg : ℝ) := by
    have h4 : (a : ℝ) * 2 ^ n ≤ 4 * (deg : ℝ) := by exact_mod_cast hdegge
    have hp : (2 : ℝ) ^ ell = 2 * 2 ^ (ell - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hppos : (0 : ℝ) < 2 ^ (ell - 1) := by positivity
    rw [hp]
    nlinarith [h4, hppos]
  have hstep1 : ((a : ℝ) * (glCard ell : ℝ) * (E.card : ℝ)) / (8 * N * (deg : ℝ))
      ≤ ((glCard ell : ℝ) * 2 ^ (ell - 1) * (E.card : ℝ)) / (N * 2 ^ n * 2 ^ ell) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (a : ℝ) * (glCard ell : ℝ) * (E.card : ℝ) * (N * 2 ^ n * 2 ^ ell)
        = ((glCard ell : ℝ) * (E.card : ℝ) * N) * ((a : ℝ) * 2 ^ n * 2 ^ ell) := by ring
      _ ≤ ((glCard ell : ℝ) * (E.card : ℝ) * N) * (2 ^ (ell - 1) * 8 * (deg : ℝ)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (glCard ell : ℝ) * 2 ^ (ell - 1) * (E.card : ℝ) * (8 * N * (deg : ℝ)) := by ring
  refine le_trans hstep1 ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((glCard ell : ℝ) * 2 ^ (ell - 1) * (E.card : ℝ))
      = ((glCard ell * 2 ^ (ell - 1) * E.card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (S.card : ℝ) := by exact_mod_cast hcard

/-- The edge inequality of the Appendix D sampling identity with coefficient `3/8`, for `ℓ ≥ 2`
and `ℓ < n`: `(3/8)·ℙ_X[rank X = ℓ]·ℙ_edge[L₁, L₂ ∈ 𝓛] ≤ ⟨f, 𝒯f⟩`, where `f` is the column
indicator of `𝓛`. -/
theorem edgeProb_mul_le_innerAvg {n ell : ℕ} (hell : 2 ≤ ell) (hn : ell + 1 ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    3 / 8 * fullRankProb n ell
        * finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
            (fun p => p.1 ∈ 𝓛 ∧ p.2 ∈ 𝓛)
      ≤ Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛)
          (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛)) := by
  apply edgeProb_mul_le_innerAvg_of_degree hell hn 3 ?_ 𝓛
  norm_cast
  set deg : ℕ := (2 ^ ell - 1) * (2 ^ (n - ell + 1) - 2) with hdegval
  have hdegge : 3 * 2 ^ n ≤ 4 * deg := by
    have hsplit : (2 : ℕ) ^ n = 2 ^ ell * 2 ^ (n - ell) := by
      rw [← pow_add]
      congr 1
      omega
    have ha : 3 * 2 ^ ell ≤ 4 * (2 ^ ell - 1) := by
      have h4 : (4 : ℕ) ≤ 2 ^ ell := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
      omega
    have hb : (2 : ℕ) ^ (n - ell) ≤ 2 * (2 ^ (n - ell) - 1) := by
      have h2 : (2 : ℕ) ≤ 2 ^ (n - ell) := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - ell) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hprod := Nat.mul_le_mul ha hb
    have hrw : 4 * deg = 4 * (2 ^ ell - 1) * (2 * (2 ^ (n - ell) - 1)) := by
      rw [hdegval]
      have hh : (2 : ℕ) ^ (n - ell + 1) - 2 = 2 * (2 ^ (n - ell) - 1) := by
        rw [pow_succ]
        have : (1 : ℕ) ≤ 2 ^ (n - ell) := Nat.one_le_two_pow
        omega
      rw [hh]
      ring
    rw [hrw, hsplit]
    calc 3 * (2 ^ ell * 2 ^ (n - ell)) = 3 * 2 ^ ell * 2 ^ (n - ell) := by ring
      _ ≤ 4 * (2 ^ ell - 1) * (2 * (2 ^ (n - ell) - 1)) := hprod
  exact hdegge

/-- The edge inequality of the Appendix D sampling identity with coefficient `7/8`, for `ℓ ≥ 4`
and `n - ℓ ≥ 4`. -/
theorem edgeProb_mul_le_innerAvg_seven_eighths {n ell : ℕ}
    (hell : 4 ≤ ell) (hn : ell + 4 ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    7 / 8 * fullRankProb n ell *
        finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
          (fun p => p.1 ∈ 𝓛 ∧ p.2 ∈ 𝓛) ≤
      Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛)
        (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛)) := by
  apply edgeProb_mul_le_innerAvg_of_degree (by omega) (by omega) 7 ?_ 𝓛
  norm_cast
  have ha : (16 : ℕ) ≤ 2 ^ ell :=
    (show (16 : ℕ) = 2 ^ 4 by norm_num).trans_le
      (Nat.pow_le_pow_right (by norm_num) hell)
  have hb : (16 : ℕ) ≤ 2 ^ (n - ell) :=
    (show (16 : ℕ) = 2 ^ 4 by norm_num).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ha' : 15 * 2 ^ ell ≤ 16 * (2 ^ ell - 1) := by omega
  have hb' : 15 * 2 ^ (n - ell) ≤ 16 * (2 ^ (n - ell) - 1) := by omega
  have hp := Nat.mul_le_mul ha' hb'
  have hs : (2 : ℕ) ^ n = 2 ^ ell * 2 ^ (n - ell) := by
    rw [← pow_add]
    congr 1
    omega
  have ht : (2 : ℕ) ^ (n - ell + 1) - 2 = 2 * (2 ^ (n - ell) - 1) := by
    rw [pow_succ]
    omega
  rw [hs, ht]
  nlinarith only [hp, Nat.zero_le (2 ^ ell * 2 ^ (n - ell))]

/-- The edge inequality of the Appendix D sampling identity with coefficient `255/256`, for
`ℓ ≥ 9` and `n - ℓ ≥ 9`. -/

theorem edgeProb_mul_le_innerAvg_interior_nine {n ell : ℕ}
    (hell : 9 ≤ ell) (hn : ell+9 ≤ n)
    (L : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    (255/256 : ℝ)*fullRankProb n ell*
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
        (fun p => p.1∈L ∧ p.2∈L) ≤
      Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell L)
        (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell L)) := by
  have ha : (512 : ℕ) ≤ 2^ell :=
    (show (512 : ℕ)=2^9 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hell)
  have hb : (512 : ℕ) ≤ 2^(n-ell) :=
    (show (512 : ℕ)=2^9 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ha' : 511*2^ell ≤ 512*(2^ell-1) := by omega
  have hb' : 511*2^(n-ell) ≤ 512*(2^(n-ell)-1) := by omega
  have hp := Nat.mul_le_mul ha' hb'
  have hs : (2 : ℕ)^n=2^ell*2^(n-ell) := by rw [← pow_add]; congr 1; omega
  have ht : (2 : ℕ)^(n-ell+1)-2=2*(2^(n-ell)-1) := by rw [pow_succ]; omega
  have hnum : 255*2^n ≤ 128*((2^ell-1)*(2^(n-ell+1)-2)) := by
    rw [hs,ht]
    nlinarith only [hp,Nat.zero_le (2^ell*2^(n-ell))]
  have hreal : (255 : ℝ)*2^n ≤ 128*(((2^ell-1)*(2^(n-ell+1)-2) : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have h := edgeProb_mul_le_innerAvg_of_degree (n := n) (ell := ell) (by omega) (by omega)
    (255/32) (by nlinarith only [hreal]) L
  norm_num at h ⊢
  exact h

/-- **The Appendix D sampling identity**, assembled from its three parts: with
`c = ℙ_X[rank X = ℓ] > 0`, the vertex identity and the edge inequality with coefficient `3/8`. -/
theorem exists_sampling_constant {n ell : ℕ} (hell : 2 ≤ ell) (hn : ell + 1 ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    ∃ c : ℝ, 0 < c ∧
      Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛)
          = c * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) (fun L => L ∈ 𝓛) ∧
      3 / 8 * c * finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
            (fun p => p.1 ∈ 𝓛 ∧ p.2 ∈ 𝓛)
        ≤ Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛)
            (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛)) :=
  ⟨fullRankProb n ell, fullRankProb_pos (by omega),
    avgOn_colIndicator_eq_fullRankProb_mul (by omega) 𝓛,
    edgeProb_mul_le_innerAvg hell hn 𝓛⟩

/-- The ambient zoom window **is** Minzer–Zheng's Grassmann interval: both are
`{U | Q ≤ U ≤ W, dim U = ℓ}`. -/
theorem zoomAmbient_eq_grInterval {n : ℕ} (ell : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin n))) :
    zoomAmbient ell Q W = Grassmann.MZ.grInterval ell Q W := by
  classical
  ext U
  rw [zoomAmbient, Grassmann.MZ.grInterval]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- `Grassmann.EKL.avgOn` of a `{0,1}` indicator is `finsetProb`. -/
theorem avgOn_indicator_eq_finsetProb {α : Type*} (s : Finset α) (P : α → Prop) :
    Grassmann.EKL.avgOn s (fun a => if P a then (1 : ℝ) else 0) = finsetProb s P := by
  classical
  rw [Grassmann.EKL.avgOn, finsetProb_eq_card_div]
  congr 1
  rw [← Finset.sum_filter]
  simp

/-- The zoom-window density exponent required by `grExpansionFin_spectral`: `60` at `q = 1` and
`153` for `q ≥ 2`.  The two values match the globalness the two spectral estimates need:
`Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global_one_cubic` (globalness `2^{-59}`, at `q = 1`)
and `Grassmann.EKL.innerAvg_rankOnePerturb_le_split_of_global` (globalness `2^{-152q²}`). -/
def spectralDensityBound (q : ℕ) : ℝ := if q = 1 then 60 else 153

theorem spectralDensityBound_le (q : ℕ) : spectralDensityBound q ≤ 153 := by
  unfold spectralDensityBound
  split <;> norm_num

/-- Lemma D.6 in the `Fin n` model at `q = 1`, with the weighted degree-one moment estimate
`Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global_one_binary`: if every zoom window with
`dim Q = 1` and `codim W = 1` has density at most `2^{-10}`, then
`ℙ[L₁, L₂ ∈ 𝓛] ≤ (20/51)·ℙ[L ∈ 𝓛]` over the edges, for `ℓ ≥ 9` and `n - ℓ ≥ 9`. -/
theorem grExpansionFin_weighted_one {n ell : ℕ}
    (hell : 9 ≤ ell) (hn : ell+9 ≤ n)
    (L : Submodule (ZMod 2) (F2Vec (Fin n)) → Prop)
    (hzoom : ∀ Q W : Submodule (ZMod 2) (F2Vec (Fin n)), Q ≤ W →
      Module.finrank (ZMod 2) Q=1 → Module.finrank (ZMod 2) W=n-1 →
      finsetProb (zoomAmbient ell Q W) L ≤ (2 : ℝ)^(-(10 : ℝ))) :
    finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
      (fun p => L p.1 ∧ L p.2) ≤
      (20/51 : ℝ)*finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) L := by
  classical
  set ε : ℝ := (2 : ℝ)^(-(10 : ℝ)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  set L' : Set (Submodule (ZMod 2) (F2Vec (Fin n))) :=
    {U | L U ∧ Module.finrank (ZMod 2) U=ell} with hL'
  have hdim : ∀ U ∈ L', Module.finrank (ZMod 2) U=ell := fun U hU => hU.2
  have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell 1 ε L' := by
    intro Q W hQd hWd hQW
    have hz := hzoom Q W hQW hQd (Nat.eq_sub_of_add_eq hWd)
    rw [Grassmann.MZ.zoomMeasure,← zoomAmbient_eq_grInterval,avgOn_indicator_eq_finsetProb]
    refine le_trans (le_of_eq ?_) hz
    refine finsetProb_congr _ _ _ fun U hU => ?_
    rw [zoomAmbient,Finset.mem_filter] at hU
    simp only [hL',Set.mem_setOf_eq,hU.2.2.2,and_true]
  have hglobal : Grassmann.EKL.IsRestrictionGlobal 1 ((2 : ℝ)^(-(9 : ℝ)))
      (Grassmann.MZ.colIndicator ell L') := by
    have h2 := isRestrictionGlobal_colIndicator_of_TR hεpos.le
      (show 1 ≤ ell by omega) (show ell+1 ≤ n by omega) L' hdim hTR
    have he : 2*ε=(2 : ℝ)^(-(9 : ℝ)) := by
      calc
        _ = (2 : ℝ)^(1 : ℝ)*(2 : ℝ)^(-(10 : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ)^((1 : ℝ)-(10 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = _ := by norm_num
    exact fun i j hij U V X Y hne => (h2 i j hij U V X Y hne).trans_eq he
  have hspec := Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global_one_binary
    (Grassmann.MZ.colIndicator ell L') (Grassmann.MZ.colIndicator_mem_zero_one ell L') hglobal
  let c := fullRankProb n ell
  have hcpos : 0 < c := fullRankProb_pos (by omega)
  have hvert := avgOn_colIndicator_eq_fullRankProb_mul (n := n) (ell := ell) (by omega) L'
  have hedge := edgeProb_mul_le_innerAvg_interior_nine hell hn L'
  have hVeq : finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) (fun U => U∈L')=
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) L := by
    refine finsetProb_congr _ _ _ fun U hU => ?_
    rw [grAmbient,Finset.mem_filter] at hU
    simp only [hL',Set.mem_setOf_eq,hU.2.2,and_true]
  have hEeq : finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
      (fun p => p.1∈L' ∧ p.2∈L')=
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (fun p => L p.1 ∧ L p.2) := by
    refine finsetProb_congr _ _ _ fun p hp => ?_
    obtain ⟨h1,h2,_⟩ := mem_grEdgeAmbient.1 hp
    rw [grAmbient,Finset.mem_filter] at h1 h2
    simp only [hL',Set.mem_setOf_eq,h1.2.2,h2.2.2,and_true]
  rw [hVeq] at hvert
  rw [hEeq] at hedge
  have hchain : (255/256 : ℝ)*c*
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (fun p => L p.1 ∧ L p.2) ≤
      (25/64 : ℝ)*(c*finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) L) :=
    hedge.trans (hspec.trans_eq (by rw [hvert]))
  apply (mul_le_mul_iff_right₀ hcpos).mp
  nlinarith only [hchain]

/-- Lemma D.6 in the `Fin n` model in spectral form: for `q ≥ 1`, `ℓ ≥ 4` and `n - ℓ ≥ 4`,
zoom-window density at most `2^{-A q²}` with `A ≥ spectralDensityBound q` gives the edge bound
`(8/7)((q+1) 2^{-8q²} + 2^{-(q+1)})·ℙ[L ∈ 𝓛]`. -/
theorem grExpansionFin_spectral {A : ℝ} {n ell q : ℕ} (hA : spectralDensityBound q ≤ A)
    (hn : q + ell ≤ n) (hq : q + 1 ≤ ell) (hqpos : 0 < q)
    (hell4 : 4 ≤ ell) (hn4 : ell + 4 ≤ n)
    (𝓛 : Submodule (ZMod 2) (F2Vec (Fin n)) → Prop)
    (hzoom : ∀ Q W : Submodule (ZMod 2) (F2Vec (Fin n)), Q ≤ W →
      Module.finrank (ZMod 2) Q = q → Module.finrank (ZMod 2) W = n - q →
      finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ) ^ (-A * (q : ℝ) ^ 2)) :
    finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
      (fun p => 𝓛 p.1 ∧ 𝓛 p.2) ≤
    (8 / 7 : ℝ) * ((q + 1 : ℝ) * (2 : ℝ) ^ (-(8 * q ^ 2 : ℤ)) + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) *
      finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛 := by
  classical
  have hqle : q ≤ ell := by omega
  have hnq : ell + q ≤ n := by omega
  set ε : ℝ := (2 : ℝ) ^ (-A * (q : ℝ) ^ 2) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  set 𝓛' : Set (Submodule (ZMod 2) (F2Vec (Fin n))) :=
    {L | 𝓛 L ∧ Module.finrank (ZMod 2) L = ell} with h𝓛'
  have hdim : ∀ L ∈ 𝓛', Module.finrank (ZMod 2) L = ell := fun L hL => hL.2
  -- Lemma D.3: two-sided pseudorandomness of `𝓛'`
  have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell q ε 𝓛' := by
    intro Q W hQd hWd hQW
    have hz := hzoom Q W hQW hQd (Nat.eq_sub_of_add_eq hWd)
    rw [Grassmann.MZ.zoomMeasure, ← zoomAmbient_eq_grInterval, avgOn_indicator_eq_finsetProb]
    refine le_trans (le_of_eq ?_) hz
    refine finsetProb_congr _ _ _ fun U hU => ?_
    rw [zoomAmbient, Finset.mem_filter] at hU
    simp only [h𝓛', Set.mem_setOf_eq, hU.2.2.2, and_true]
  let B : ℤ := if q = 1 then 59 else 152*(q : ℤ)^2
  have hbudget : (B : ℝ)+1 ≤ A*(q : ℝ)^2 := by
    by_cases hqone : q = 1
    · subst q
      norm_num [B, spectralDensityBound] at hA ⊢
      exact hA
    · have hA' : (153 : ℝ) ≤ A := by simpa [spectralDensityBound, hqone] using hA
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
      have hsq : (1 : ℝ) ≤ (q : ℝ)^2 := by nlinarith
      simp only [B, if_neg hqone]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hA' (sq_nonneg (q : ℝ)), hsq]
  have hglobal : Grassmann.EKL.IsRestrictionGlobal q ((2 : ℝ)^(-B))
      (Grassmann.MZ.colIndicator ell 𝓛') := by
    have h2 := isRestrictionGlobal_colIndicator_of_TR hεpos.le hqle hnq 𝓛' hdim hTR
    have hcmp : 2*ε ≤ (2 : ℝ)^(-B) := by
      have hz : (2 : ℝ)^(-B) = (2 : ℝ)^(((-B : ℤ) : ℝ)) :=
        (Real.rpow_intCast 2 _).symm
      have hl : 2*ε = (2 : ℝ)^(1-A*(q : ℝ)^2) := by
        rw [hε, show (1 : ℝ)-A*(q : ℝ)^2 = 1+(-A*(q : ℝ)^2) by ring,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [hz, hl]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [hbudget]
    exact fun i j hij U V X Y hne => (h2 i j hij U V X Y hne).trans hcmp
  -- Lemma D.5, with the low spectral levels and the tail bounded separately.
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  have hD5 : Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛')
      (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛')) ≤
      ((q + 1 : ℝ) * (2 : ℝ) ^ (-(8 * q ^ 2 : ℤ)) + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) *
        Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛') := by
    by_cases hqone : q = 1
    · subst q
      have hg : Grassmann.EKL.IsRestrictionGlobal 1 ((2 : ℝ)^(-(59 : ℤ)))
          (Grassmann.MZ.colIndicator ell 𝓛') := by simpa [B] using hglobal
      have h := Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global_one_cubic
        (K := ZMod 2) (n := n) (m := ell) (Grassmann.MZ.colIndicator ell 𝓛')
        (Grassmann.MZ.colIndicator_mem_zero_one ell 𝓛') (by rwa [hcard2])
      rw [hcard2] at h
      norm_num at h ⊢
      exact h
    · have hg : Grassmann.EKL.IsRestrictionGlobal q ((2 : ℝ)^(-(152*(q : ℤ)^2)))
          (Grassmann.MZ.colIndicator ell 𝓛') := by simpa [B, hqone] using hglobal
      have h := Grassmann.EKL.innerAvg_rankOnePerturb_le_split_of_global
        (K := ZMod 2) (n := n) (m := ell) (r := q) (Grassmann.MZ.colIndicator ell 𝓛')
        (Grassmann.MZ.colIndicator_mem_zero_one ell 𝓛') (by rwa [hcard2])
      rwa [hcard2] at h
  let c := fullRankProb n ell
  have hcpos : 0 < c := fullRankProb_pos (by omega)
  have hvert := avgOn_colIndicator_eq_fullRankProb_mul (n := n) (ell := ell) (by omega) 𝓛'
  have hedge := edgeProb_mul_le_innerAvg_seven_eighths hell4 hn4 𝓛'
  -- the two `finsetProb`s of the conclusion see `𝓛` and `𝓛'` alike
  have hVeq : finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) (fun L => L ∈ 𝓛')
      = finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛 := by
    refine finsetProb_congr _ _ _ fun U hU => ?_
    rw [grAmbient, Finset.mem_filter] at hU
    simp only [h𝓛', Set.mem_setOf_eq, hU.2.2, and_true]
  have hEeq : finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
        (fun p => p.1 ∈ 𝓛' ∧ p.2 ∈ 𝓛')
      = finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
        (fun p => 𝓛 p.1 ∧ 𝓛 p.2) := by
    refine finsetProb_congr _ _ _ fun p hp => ?_
    obtain ⟨h1, h2, _⟩ := mem_grEdgeAmbient.1 hp
    rw [grAmbient, Finset.mem_filter] at h1 h2
    simp only [h𝓛', Set.mem_setOf_eq, h1.2.2, h2.2.2, and_true]
  rw [hVeq] at hvert
  rw [hEeq] at hedge
  have hchain : 7 / 8 * c *
      finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
        (fun p => 𝓛 p.1 ∧ 𝓛 p.2) ≤
      ((q + 1 : ℝ) * (2 : ℝ) ^ (-(8 * q ^ 2 : ℤ)) + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) *
        (c * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛) := by
    calc
      _ ≤ Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛')
          (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛')) := hedge
      _ ≤ _ := hD5.trans_eq (by rw [hvert])
  apply (mul_le_mul_iff_right₀ hcpos).mp
  nlinarith only [hchain]

/-- **Lemma D.6 in the `Fin n` model** at `C = 513`, from Lemma D.5
(`Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global`), Lemma D.3 for two-sided pseudorandomness
(`isRestrictionGlobal_colIndicator_of_TR`) and the sampling identity `exists_sampling_constant`.
The constant is `513`: Lemma D.5 needs `2^{-512 q²}`-restriction-globalness, Lemma D.3
(`Grassmann.MZ.lemmaA18`) loses a factor `2`, and `2·2^{-513 q²} ≤ 2^{-512 q²}` because `q ≥ 1`.
The case `q = 0` follows from the regularity of the Grassmann graph. -/
theorem grExpansionFin_513 : GrExpansionFin 513 := by
  classical
  intro n ell q 𝓛 hn hq hzoom
  have hell1 : 1 ≤ ell := by omega
  have hvnn := finsetProb_nonneg (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛
  have hcardu : (Finset.univ : Finset (Fin n)).card = n := by simp
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · -- `q = 0`: the conclusion is `ℙ_edge ≤ 4·ℙ_vertex`, which is the Grassmann graph's
    -- regularity (the edge marginal is the vertex law), and is vacuous when there are no edges.
    subst hq0
    have hfour : (2 : ℝ) ^ ((2 : ℝ) - ((0 : ℕ) : ℝ)) = 4 := by norm_num
    rw [hfour]
    rcases lt_or_eq_of_le (show ell ≤ n by omega) with hlt | heq
    · have hmarg := finsetProb_grEdgeAmbient_fst (Finset.univ : Finset (Fin n)) ell hell1
        (by rw [hcardu]; exact hlt) 𝓛
      calc finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
              (fun p => 𝓛 p.1 ∧ 𝓛 p.2)
          ≤ finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (fun p => 𝓛 p.1) :=
            finsetProb_mono _ _ _ (fun p _ h => h.1)
        _ = finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛 := hmarg
        _ ≤ 4 * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛 := by linarith
    · -- `ℓ = n`: the only `ℓ`-space is `⊤`, so no two of them meet in dimension `ℓ - 1`.
      have hempty : grEdgeAmbient (Finset.univ : Finset (Fin n)) ell = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        rw [grEdgeAmbient, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨h1, h2⟩, hinf⟩ := hp
        rw [grAmbient, Finset.mem_filter] at h1 h2
        have hdimS : Module.finrank (ZMod 2) (coordSubspace (Finset.univ : Finset (Fin n)))
            = ell := by rw [finrank_coordSubspace, hcardu, heq]
        have he1 : p.1 = coordSubspace (Finset.univ : Finset (Fin n)) :=
          Submodule.eq_of_le_of_finrank_eq h1.2.1 (by rw [h1.2.2, hdimS])
        have he2 : p.2 = coordSubspace (Finset.univ : Finset (Fin n)) :=
          Submodule.eq_of_le_of_finrank_eq h2.2.1 (by rw [h2.2.2, hdimS])
        rw [he1, he2, inf_idem, hdimS] at hinf
        omega
      have hzero : finsetProb (∅ : Finset (Submodule (ZMod 2) (F2Vec (Fin n))
            × Submodule (ZMod 2) (F2Vec (Fin n)))) (fun p => 𝓛 p.1 ∧ 𝓛 p.2) = 0 := by
        simp [finsetProb]
      rw [hempty, hzero]
      linarith
  · -- `q ≥ 1`
    have hqle : q ≤ ell := by omega
    have hnq : ell + q ≤ n := by omega
    have hell2 : 2 ≤ ell := by omega
    have hn1 : ell + 1 ≤ n := by omega
    set ε : ℝ := (2 : ℝ) ^ (-(513 : ℝ) * (q : ℝ) ^ 2) with hε
    have hεpos : 0 < ε := by rw [hε]; positivity
    set 𝓛' : Set (Submodule (ZMod 2) (F2Vec (Fin n))) :=
      {L | 𝓛 L ∧ Module.finrank (ZMod 2) L = ell} with h𝓛'
    have hdim : ∀ L ∈ 𝓛', Module.finrank (ZMod 2) L = ell := fun L hL => hL.2
    -- Lemma D.3: two-sided pseudorandomness of `𝓛'`
    have hTR : Grassmann.MZ.IsPseudorandomFamilyTR n ell q ε 𝓛' := by
      intro Q W hQd hWd hQW
      have hz := hzoom Q W hQW hQd (Nat.eq_sub_of_add_eq hWd)
      rw [Grassmann.MZ.zoomMeasure, ← zoomAmbient_eq_grInterval, avgOn_indicator_eq_finsetProb]
      refine le_trans (le_of_eq ?_) hz
      refine finsetProb_congr _ _ _ fun U hU => ?_
      rw [zoomAmbient, Finset.mem_filter] at hU
      simp only [h𝓛', Set.mem_setOf_eq, hU.2.2.2, and_true]
    have hglobal : Grassmann.EKL.IsRestrictionGlobal q ((2 : ℝ) ^ (-(512 * (q : ℤ) ^ 2)))
        (Grassmann.MZ.colIndicator ell 𝓛') := by
      have h2 := isRestrictionGlobal_colIndicator_of_TR hεpos.le hqle hnq 𝓛' hdim hTR
      have hcmp : 2 * ε ≤ (2 : ℝ) ^ (-(512 * (q : ℤ) ^ 2)) := by
        have hz : (2 : ℝ) ^ (-(512 * (q : ℤ) ^ 2))
            = (2 : ℝ) ^ ((-(512 * (q : ℤ) ^ 2) : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
        have hl : 2 * ε = (2 : ℝ) ^ (1 + -(513 : ℝ) * (q : ℝ) ^ 2) := by
          rw [hε, Real.rpow_add (by norm_num), Real.rpow_one]
        rw [hz, hl]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
        have hqq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        push_cast
        nlinarith
      exact fun i j hij U V X Y hne => (h2 i j hij U V X Y hne).trans hcmp
    -- Lemma D.5 for the rank-`≤ 1` operator
    have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
    have hD5 : Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛')
          (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛'))
        ≤ (2 : ℝ) ^ (-(q : ℤ)) * Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛') := by
      have h := Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global (K := ZMod 2) (n := n) (m := ell)
        (r := q) hqpos (Grassmann.MZ.colIndicator ell 𝓛')
        (Grassmann.MZ.colIndicator_mem_zero_one ell 𝓛') (by rwa [hcard2])
      rwa [hcard2] at h
    -- the sampling identity
    obtain ⟨c, hcpos, hvert, hedge⟩ := exists_sampling_constant hell2 hn1 𝓛'
    -- the two `finsetProb`s of the conclusion see `𝓛` and `𝓛'` alike
    have hVeq : finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) (fun L => L ∈ 𝓛')
        = finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛 := by
      refine finsetProb_congr _ _ _ fun U hU => ?_
      rw [grAmbient, Finset.mem_filter] at hU
      simp only [h𝓛', Set.mem_setOf_eq, hU.2.2, and_true]
    have hEeq : finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
          (fun p => p.1 ∈ 𝓛' ∧ p.2 ∈ 𝓛')
        = finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
          (fun p => 𝓛 p.1 ∧ 𝓛 p.2) := by
      refine finsetProb_congr _ _ _ fun p hp => ?_
      obtain ⟨h1, h2, _⟩ := mem_grEdgeAmbient.1 hp
      rw [grAmbient, Finset.mem_filter] at h1 h2
      simp only [h𝓛', Set.mem_setOf_eq, h1.2.2, h2.2.2, and_true]
    rw [hVeq] at hvert
    rw [hEeq] at hedge
    have hchain : 3 / 8 * c * finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
          (fun p => 𝓛 p.1 ∧ 𝓛 p.2)
        ≤ (2 : ℝ) ^ (-(q : ℤ)) *
            (c * finsetProb (grAmbient (Finset.univ : Finset (Fin n)) ell) 𝓛) := by
      calc 3 / 8 * c * finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
              (fun p => 𝓛 p.1 ∧ 𝓛 p.2)
          ≤ Grassmann.EKL.innerAvg (Grassmann.MZ.colIndicator ell 𝓛')
              (Grassmann.EKL.rankOnePerturb (Grassmann.MZ.colIndicator ell 𝓛')) := hedge
        _ ≤ (2 : ℝ) ^ (-(q : ℤ)) * Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛') := hD5
        _ = _ := by rw [hvert]
    have hpow : (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) = 4 * (2 : ℝ) ^ (-(q : ℤ)) := by
      rw [show ((2 : ℝ) - (q : ℝ)) = 2 + ((-(q : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_add (by norm_num), Real.rpow_intCast]
      norm_num
    rw [hpow]
    have hppos : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ)) := by positivity
    nlinarith [finsetProb_nonneg (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell)
      (fun p => 𝓛 p.1 ∧ 𝓛 p.2)]

/-- **Lemma D.6 of TR26-179** at the constant `C = 513`.

The paper's proof takes `𝓛` to be `(q, 2^{-(C+2)q²})`-pseudorandom, transfers pseudorandomness to
the indicator `f(X) = 1[rank X = ℓ ∧ col X ∈ 𝓛]` on `𝔽₂^{n×ℓ}` by **Lemma D.3** (Lemma A.18 of
Minzer–Zheng, `Grassmann.MZ.lemmaA18`), and then applies **Lemma D.5** to `⟨f, 𝒯 f⟩`, using that
conditioned on `rank X = ℓ ∧ Y₁ ∉ col X ∧ Y₂ ≠ 0` the pair `(col X, col(X + Y₁Y₂))` is a uniformly
random Grassmann edge.

The formal proof differs from the paper's at three points.

1. Lemma D.5 (`Grassmann.EKL.innerAvg_rankOnePerturb_le_of_global`).  `Grassmann.EKL.theorem69`,
   the small-set expansion theorem (Theorem 69) of Ellis–Kindler–Lifshitz, concerns the operator
   averaging over `B` of rank **exactly** one, while `𝒯` averages over rank `≤ 1`; so
   `𝒯 = (1-p)T + pI` and substituting gives `(1-p)2^{-q+1} + p`, which exceeds the target.
   Lemma D.5 is therefore proved from the *spectral* form `⟨f, 𝒯f⟩ = ∑_d 2^{-d}‖f^{=d}‖²`
   (`Grassmann.EKL.innerAvg_rankOnePerturb_fourier_by_rank`), splitting at `d = q`: a geometric
   tail `≤ 2^{-(q+1)}‖f‖²` and `q+1` low levels `≤ 2^{-(q+1)}‖f‖²` by
   `Grassmann.EKL.levelD_inequality`, for a total of `2^{-q}`.  This is a factor `2` better than
   the paper's `2^{-q+1}`, and the proof needs it: it absorbs the factor `8/3` lost in the sampling
   step below.
2. Lemma D.3 (`Hardness.FourToOne.isPseudorandomFamily_of_TR`, in
   `Hardness.FourToOne.AppendixD.TwoSidedBudget`).  `Grassmann.MZ.lemmaA18` is proved for
   Minzer–Zheng's condition on all pairs with `dim Q + codim W ≤ r`, while Definition D.1 fixes
   `dim Q = q` *and* `codim W = q`.  The two-sided form implies the sum form at every `r ≤ q` by an
   averaging argument over the flags `Q ≤ Q' ≤ W' ≤ W`, with no loss in `ε`.
3. Both inputs are stated in the `Fin n` matrix model; this statement is in the ambient encoding
   `Gr(𝔽₂^S, ℓ) ⊆ Submodule (ZMod 2) (F2Vec ι)`.  `grExpansionAt_of_fin` transports it (along any
   linear isomorphism `𝔽₂^{Fin |S|} ≅ 𝔽₂^S`), and the `col X` sampling identity is
   `avgOn_colIndicator_eq_fullRankProb_mul` (vertices) together with `edgeProb_mul_le_innerAvg`
   (edges).

**The constant is explicit.**  `grExpansionFin_513` is proved at a *number*, and every step from
here to Theorem 3.2 passes `C` on without constraining it, so `513` is the constant of Theorem 3.2
as well.  An application of Theorem 3.2 must discharge a side condition like
`exp(-q₀³) ≤ 2^{-C q₀²}`, which needs an **upper** bound on `C` — and `C` is absolute, fixed
before Condition 3.9 picks `q₀`, so an `∃ C` statement cannot supply one at any later point.  See
`Hardness.FourToOne.exp_neg_cube_le_two_rpow_513`. -/
theorem grassmannExpansion_513.{u} : GrExpansionAt.{u} 513 :=
  grExpansionAt_of_fin grExpansionFin_513

/-- **Lemma D.6 of TR26-179**, existentially quantified over its absolute constant; the
existential form of `grassmannExpansion_513`. -/
theorem grassmannExpansion.{u} : ∃ C : ℝ, 0 < C ∧ GrExpansionAt.{u} C :=
  ⟨513, by norm_num, grassmannExpansion_513.{u}⟩

/-! ### Lemma D.8: the `Σ`-alphabet decoding theorem -/

/-- **Lemma D.8 of TR26-179**, in the ambient encoding: a table `F[L] ∈ Σ ∪ {nil}` passing the
equality test on a `2^{-q+3}` fraction of Grassmann edges has *some* zoom-in `Q` of dimension `q`,
zoom-out `W` of codimension `q` and value `σ ∈ Σ` on which it agrees with density `2^{-Cq²}`.

Non-vacuity: the hypothesis is unsatisfiable for `q ≤ 2` and for `Σ = ∅` (there `2^{3-q} > 1`
resp. the probability is `0`), which is harmless — Theorem 3.3 only uses it at `q ≥ 4`.  For
`q ≥ 3` it is satisfiable: a table induced by a global `σ` passes the test with probability `1`. -/
def LemmaD8At (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (σ : Type*) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ),
    q + ell ≤ S.card → q + 1 ≤ ell →
    (2 : ℝ) ^ ((3 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell)
            (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none) →
    ∃ (s : σ) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧
        Module.finrank (ZMod 2) Q = q ∧
        Module.finrank (ZMod 2) W = S.card - q ∧
        (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
          ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s)

/-- **Lemma D.8 follows from Lemma D.6 by averaging over the alphabet.**

If no `σ` had a dense zoom window, every `𝓛_σ = {L | F[L] = σ}` would be
`(q, 2^{-Cq²})`-pseudorandom, so Lemma D.6 would give
`ℙ_edge[L₁,L₂ ∈ 𝓛_σ] ≤ 2^{-q+2}·ℙ_L[L ∈ 𝓛_σ]` for each `σ`.  Summing over `σ` (Equations (D.10)
and (D.11): the `𝓛_σ` partition `{L | F[L] ≠ nil}` on vertices, and the events
`L₁, L₂ ∈ 𝓛_σ` partition the equality-test event on edges) gives
`2^{-q+3} ≤ 2^{-q+2}·ℙ_L[F[L] ≠ nil] ≤ 2^{-q+2}`, which is false. -/
theorem lemmaD8At_of_grExpansionAt.{u, v} {C : ℝ} (hexp : GrExpansionAt.{u} C) :
    LemmaD8At.{u, v} C := by
  intro ι _ _ S ell q σ _ _ F hn hq hagr
  classical
  by_contra hcon
  have hps : ∀ s : σ, ∀ Q W : Submodule (ZMod 2) (F2Vec ι), Q ≤ W → W ≤ coordSubspace S →
      Module.finrank (ZMod 2) Q = q → Module.finrank (ZMod 2) W = S.card - q →
      finsetProb (zoomAmbient ell Q W) (fun U => F U = some s)
        ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2) := by
    intro s Q W h1 h2 h3 h4
    by_contra hgt
    exact hcon ⟨s, Q, W, h1, h2, h3, h4, le_of_lt (not_le.1 hgt)⟩
  have hedge : ∀ s : σ,
      finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = some s ∧ F p.2 = some s)
        ≤ (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ))
            * finsetProb (grAmbient S ell) (fun U => F U = some s) := by
    intro s
    exact hexp (ι := ι) S ell q (fun U => F U = some s) hn hq (hps s)
  set key : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) → Option σ :=
    fun p => if F p.1 = F p.2 then F p.1 else none with hkey
  have hsum1 : ∑ s : σ,
      finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = some s ∧ F p.2 = some s)
        = finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none) := by
    have h := sum_finsetProb_option (grEdgeAmbient S ell) key
    have hL : ∀ s : σ,
        finsetProb (grEdgeAmbient S ell) (fun p => key p = some s)
          = finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = some s ∧ F p.2 = some s) := by
      intro s
      refine finsetProb_congr _ _ _ (fun p _ => ?_)
      rw [hkey]
      by_cases hpe : F p.1 = F p.2
      · simp only [hpe, if_pos rfl]
        constructor
        · intro h1; exact ⟨h1, h1⟩
        · intro h1; exact h1.2
      · simp only [if_neg hpe]
        constructor
        · intro h1; exact absurd h1 (by simp)
        · rintro ⟨h1, h2⟩; exact absurd (h1.trans h2.symm) hpe
    have hR : finsetProb (grEdgeAmbient S ell) (fun p => key p ≠ none)
        = finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none) := by
      refine finsetProb_congr _ _ _ (fun p _ => ?_)
      rw [hkey]
      by_cases hpe : F p.1 = F p.2
      · simp [hpe]
      · simp [hpe]
    rw [← hR, ← h]
    exact Finset.sum_congr rfl (fun s _ => (hL s).symm)
  have hsum2 : ∑ s : σ, finsetProb (grAmbient S ell) (fun U => F U = some s)
      = finsetProb (grAmbient S ell) (fun U => F U ≠ none) :=
    sum_finsetProb_option (grAmbient S ell) F
  have hchain : (2 : ℝ) ^ ((3 : ℝ) - (q : ℝ)) ≤ (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) := by
    calc (2 : ℝ) ^ ((3 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none) := hagr
      _ = ∑ s : σ,
            finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = some s ∧ F p.2 = some s) :=
          hsum1.symm
      _ ≤ ∑ s : σ, (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ))
            * finsetProb (grAmbient S ell) (fun U => F U = some s) :=
          Finset.sum_le_sum (fun s _ => hedge s)
      _ = (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ))
            * finsetProb (grAmbient S ell) (fun U => F U ≠ none) := by
          rw [← Finset.mul_sum, hsum2]
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) * 1 := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          exact mul_le_mul_of_nonneg_left (finsetProb_le_one _ _) hpos.le
      _ = (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) := mul_one _
  have hstrict : (2 : ℝ) ^ ((2 : ℝ) - (q : ℝ)) < (2 : ℝ) ^ ((3 : ℝ) - (q : ℝ)) := by
    apply Real.rpow_lt_rpow_left_iff (by norm_num) |>.2
    linarith
  linarith

/-! ### Theorem 3.3 from Lemma D.8 -/

/-- `2^{a-q} = 2^a · 2^{-q}` for natural `a`, `q`; the shape all of Appendix D's estimates take. -/
theorem two_rpow_natSub (a q : ℕ) :
    (2 : ℝ) ^ ((a : ℝ) - (q : ℝ)) = (2 : ℝ) ^ a * (2 : ℝ) ^ (-(q : ℝ)) := by
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]

/-- `2^{-q}` is the inverse of the natural power, for `q : ℕ`. -/
theorem two_rpow_neg_natCast (q : ℕ) :
    (2 : ℝ) ^ (-(q : ℝ)) = ((2 : ℝ) ^ q)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- **The contradiction at the heart of Theorem 3.3** (the paper's proof of Theorem 3.2 from
Theorem D.7, run with Lemma D.8 in place of D.7).

`𝒬` is a set of `q`-dimensional zoom-ins of `𝔽₂^S`, too small to cover a `2^{-q-ℓ²}` fraction
(`h𝒬card`) but closed under "carries a dense zoom window for `F`" (`h𝒬mem`).  Nil-ing `F` out on
every `L` above a member of `𝒬` changes `F` on at most a `2^{-q}` fraction of vertices, hence — by
regularity of the Grassmann graph — on at most a `2·2^{-q}` fraction of edges, so the nil-ed table
still passes the equality test with probability `2^{-q+4} - 2·2^{-q} ≥ 2^{-q+3}`.  Lemma D.8 then
produces a zoom-in that must lie in `𝒬` and on which the nil-ed table is identically `nil`, whose
agreement is therefore `0` and not `η`.

The statement is at a cutoff `r ≤ q`: Lemma D.8 is applied at threshold `2^{3-r}` and the
hypothesis is agreement `2^{4-r}`; the paper's case is `r = q`, `η = 2^{-Cq²}`. -/
theorem theorem33_contradiction_of_cutoff.{u, v}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ) (η : ℝ) (hηpos : 0 < η)
    (σ : Type v) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ)
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hrq : r ≤ q) (hr4 : 4 ≤ r)
    (h8 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option σ,
      (2 : ℝ)^(3-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (fun p => T p.1=T p.2 ∧ T p.1≠none) →
      ∃ (s : σ) (Q W : Submodule (ZMod 2) (F2Vec ι)), Q ≤ W ∧ W ≤ coordSubspace S ∧
        Module.finrank (ZMod 2) Q=q ∧ Module.finrank (ZMod 2) W=S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (fun U => T U=some s))
    (hagr : (2 : ℝ) ^ ((4 : ℝ) - (r : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none))
    (𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)))
    (h𝒬sub : ∀ Q ∈ 𝒬, Q ≤ coordSubspace S ∧ Module.finrank (ZMod 2) Q = q)
    (h𝒬card : 𝒬.card * 2 ^ (q + ell * ell) < Grassmann.NonExpanding.gauss2 S.card q)
    (h𝒬mem : ∀ (Q W : Submodule (ZMod 2) (F2Vec ι)) (s : σ),
        Module.finrank (ZMod 2) Q = q → Q ≤ W → W ≤ coordSubspace S →
        Module.finrank (ZMod 2) W = S.card - q →
        η
          ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s) → Q ∈ 𝒬) :
    False := by
  classical
  have hq4 : 4 ≤ q := hr4.trans hrq
  have hell1 : 1 ≤ ell := by omega
  have hlt : ell < S.card := by omega
  obtain ⟨F', hF'⟩ : ∃ F' : Submodule (ZMod 2) (F2Vec ι) → Option σ,
      F' = fun L => if ∃ Q ∈ 𝒬, Q ≤ L then none else F L := ⟨_, rfl⟩
  have hF'eq : ∀ L, F' L = if ∃ Q ∈ 𝒬, Q ≤ L then none else F L := by intro L; rw [hF']
  -- Step 1: the vertices on which `F` and `F'` differ are a `2^{-q}` fraction.
  have hcard : ((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card
      ≤ 𝒬.card * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) := by
    have hsub : (grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
        ⊆ 𝒬.biUnion (fun Q => (grAmbient S ell).filter (fun L => Q ≤ L)) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      obtain ⟨hLmem, Q, hQ, hQL⟩ := hL
      exact Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_filter.2 ⟨hLmem, hQL⟩⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_biUnion_le) ?_)
    have hone : ∀ Q ∈ 𝒬, ((grAmbient S ell).filter (fun L => Q ≤ L)).card
        = Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) := by
      intro Q hQ
      obtain ⟨hQS, hQd⟩ := h𝒬sub Q hQ
      rw [grAmbient_filter_le_eq S ell Q hQS,
        card_sliceFinset_eq_gauss2 hQS (by rw [hQd]; omega),
        finrank_coordSubspace, hQd]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul]
  have hkey : 2 ^ q * ((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card
      ≤ Grassmann.NonExpanding.gauss2 S.card ell := by
    have hgauss := gauss2_zoom_estimate S.card ell q hn hq
    have h1 : 𝒬.card * 2 ^ (q + ell * ell)
          * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q)
        ≤ Grassmann.NonExpanding.gauss2 S.card q
          * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) :=
      Nat.mul_le_mul_right _ (le_of_lt h𝒬card)
    have h3 : (2 ^ q * (𝒬.card * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q)))
          * 2 ^ (ell * ell)
        ≤ Grassmann.NonExpanding.gauss2 S.card ell * 2 ^ (ell * ell) := by
      have e : (2 ^ q * (𝒬.card * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q)))
            * 2 ^ (ell * ell)
          = 𝒬.card * 2 ^ (q + ell * ell)
            * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) := by
        rw [pow_add]; ring
      rw [e, mul_comm (Grassmann.NonExpanding.gauss2 S.card ell)]
      exact le_trans h1 hgauss
    have h4 : 2 ^ q * (𝒬.card * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q))
        ≤ Grassmann.NonExpanding.gauss2 S.card ell :=
      Nat.le_of_mul_le_mul_right h3 (by positivity)
    exact le_trans (Nat.mul_le_mul_left _ hcard) h4
  have hgrpos : 0 < Grassmann.NonExpanding.gauss2 S.card ell :=
    Grassmann.NonExpanding.gauss2_pos (by omega)
  have hbad : finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
      ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
    rw [finsetProb_eq_card_div, card_grAmbient S ell, two_rpow_neg_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hgrpos)]
    have hkeyR : ((2 : ℝ) ^ q)
        * (((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card : ℝ)
        ≤ ((Grassmann.NonExpanding.gauss2 S.card ell : ℕ) : ℝ) := by exact_mod_cast hkey
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  -- Step 2: the nil-ed table still passes the equality test.
  have hmarg1 : finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1)
      = finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L) :=
    finsetProb_grEdgeAmbient_fst S ell hell1 hlt (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
  have hmarg2 : finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2)
      = finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L) :=
    finsetProb_grEdgeAmbient_snd S ell hell1 hlt (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
  have hstep : finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none)
      ≤ finsetProb (grEdgeAmbient S ell) (fun p => F' p.1 = F' p.2 ∧ F' p.1 ≠ none)
        + finsetProb (grEdgeAmbient S ell)
            (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2)) := by
    refine finsetProb_le_add (grEdgeAmbient S ell)
      (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none)
      (fun p => F' p.1 = F' p.2 ∧ F' p.1 ≠ none)
      (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2)) (fun p _ hp => ?_)
    by_cases h1 : ∃ Q ∈ 𝒬, Q ≤ p.1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ Q ∈ 𝒬, Q ≤ p.2
    · exact Or.inr (Or.inr h2)
    have e1 : F' p.1 = F p.1 := by rw [hF'eq, ite_eq_right h1]
    have e2 : F' p.2 = F p.2 := by rw [hF'eq, ite_eq_right h2]
    exact Or.inl ⟨by rw [e1, e2]; exact hp.1, by rw [e1]; exact hp.2⟩
  have hor : finsetProb (grEdgeAmbient S ell)
        (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2))
      ≤ finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1)
        + finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2) :=
    finsetProb_le_add (grEdgeAmbient S ell)
      (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2))
      (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2) (fun _ _ hp => hp)
  have hagr' : (2 : ℝ) ^ ((3 : ℝ) - (r : ℝ))
      ≤ finsetProb (grEdgeAmbient S ell) (fun p => F' p.1 = F' p.2 ∧ F' p.1 ≠ none) := by
    have e4 : (2 : ℝ)^(4-(r : ℝ)) = 16*(2 : ℝ)^(-(r : ℝ)) := by
      have := two_rpow_natSub 4 r
      norm_num at this ⊢
      rw [this]
    have e3 : (2 : ℝ)^(3-(r : ℝ)) = 8*(2 : ℝ)^(-(r : ℝ)) := by
      have := two_rpow_natSub 3 r
      norm_num at this ⊢
      rw [this]
    have ht : 0 < (2 : ℝ)^(-(r : ℝ)) := by positivity
    have hqr : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hh : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
        linarith)
    rw [e3]
    rw [e4] at hagr
    rw [hmarg1,hmarg2] at hor
    linarith
  -- Step 3: Lemma D.8 on the nil-ed table produces a zoom-in that is already in `𝒬`.
  obtain ⟨s, Q, W, hQW, hWS, hQd, hWd, hdense⟩ := h8 F' hagr'
  have hmono : finsetProb (zoomAmbient ell Q W) (fun U => F' U = some s)
      ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s) := by
    refine finsetProb_mono _ _ _ (fun U _ hU => ?_)
    rw [hF'eq] at hU
    split_ifs at hU with hc
    exact hU
  have hQmem : Q ∈ 𝒬 := h𝒬mem Q W s hQd hQW hWS hWd (le_trans hdense hmono)
  -- Step 4: but `F'` is `nil` on every `L` of that zoom window.
  have hzero : finsetProb (zoomAmbient ell Q W) (fun U => F' U = some s) = 0 := by
    refine finsetProb_eq_zero_of_forall_not _ _ (fun U hU hUs => ?_)
    obtain ⟨hQU, -, -⟩ := mem_zoomAmbient.1 hU
    rw [hF'eq] at hUs
    split_ifs at hUs with hc
    exact hc ⟨Q, hQmem, hQU⟩
  rw [hzero] at hdense
  exact absurd hdense (not_le.2 hηpos)


/-- **Theorem 3.3 at a cutoff `r ≤ q`, from a decoding hypothesis.**  Let `q + ℓ ≤ |S|`,
`q + 1 ≤ ℓ` and `η > 0`.  If every table that passes the equality test with probability at least
`2^{3-r}` has a zoom-in `Q` of dimension `q`, a zoom-out `W` of codimension `q` and a value `s`
with agreement at least `η` on the zoom window (`h8`), and `F` passes the test with probability at
least `2^{4-r}`, then at least a `2^{-q-ℓ²}` fraction of the `q`-dimensional
zoom-ins `Q` of `𝔽₂^S` have such a `W` and `s` for `F` itself.  The proof applies
`theorem33_contradiction_of_cutoff` to the set of such `Q`. -/
theorem theorem33_of_decoding.{u,v}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ)
    (η : ℝ) (hηpos : 0 < η) (hrq : r ≤ q)
    (σ : Type v) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ)
    (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (h8 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option σ,
      (2 : ℝ)^(3-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (fun p => T p.1=T p.2 ∧ T p.1≠none) →
      ∃ (s : σ) (Q W : Submodule (ZMod 2) (F2Vec ι)), Q ≤ W ∧ W ≤ coordSubspace S ∧
        Module.finrank (ZMod 2) Q=q ∧ Module.finrank (ZMod 2) W=S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (fun U => T U=some s))
    (hagr : (2 : ℝ)^(4-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (fun p => F p.1=F p.2 ∧ F p.1≠none)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)^2) ≤ finsetProb (grAmbient S q) (fun Q =>
      ∃ (s : σ) (W : Submodule (ZMod 2) (F2Vec ι)), Q ≤ W ∧ W ≤ coordSubspace S ∧
        Module.finrank (ZMod 2) W=S.card-q ∧ η ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U=some s)) := by
  classical
  -- `hagr` forces `r ≥ 4`, since a probability is at most `1`
  have hr4 : 4 ≤ r := by
    by_contra hlt
    push Not at hlt
    have hqR : (r : ℝ) < 4 := by exact_mod_cast hlt
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) - (r : ℝ)) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).2 (by linarith)
    rw [Real.rpow_zero] at h0
    have h2 := finsetProb_le_one (grEdgeAmbient S ell)
      (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none)
    linarith
  by_contra hcon
  rw [not_le] at hcon
  set 𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)) :=
    (grAmbient S q).filter (fun Q =>
      ∃ (s : σ) (W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧
          Module.finrank (ZMod 2) W = S.card - q ∧
          η
            ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s)) with h𝒬
  refine theorem33_contradiction_of_cutoff S ell q r η hηpos σ F hn hq hrq hr4 h8 hagr 𝒬 ?_ ?_ ?_
  · intro Q hQ
    rw [h𝒬, Finset.mem_filter] at hQ
    exact mem_grAmbient.1 hQ.1
  · -- the counting form of `hcon`
    have hgq : 0 < Grassmann.NonExpanding.gauss2 S.card q :=
      Grassmann.NonExpanding.gauss2_pos (by omega)
    have hprob : finsetProb (grAmbient S q) (fun Q =>
        ∃ (s : σ) (W : Submodule (ZMod 2) (F2Vec ι)),
          Q ≤ W ∧ W ≤ coordSubspace S ∧
            Module.finrank (ZMod 2) W = S.card - q ∧
            η
              ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s))
        = (𝒬.card : ℝ) / (Grassmann.NonExpanding.gauss2 S.card q : ℝ) := by
      rw [finsetProb_eq_card_div, card_grAmbient S q, h𝒬]
    rw [hprob] at hcon
    have hexp : (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        = ((2 : ℝ) ^ (q + ell * ell))⁻¹ := by
      have e : -(q : ℝ) - (ell : ℝ) ^ 2 = -(((q + ell * ell : ℕ) : ℝ)) := by
        push_cast; ring
      rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hexp] at hcon
    have hgqR : (0 : ℝ) < (Grassmann.NonExpanding.gauss2 S.card q : ℝ) := by exact_mod_cast hgq
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q + ell * ell) := by positivity
    rw [div_lt_iff₀ hgqR, inv_mul_eq_div, lt_div_iff₀ h2pos] at hcon
    have : ((𝒬.card * 2 ^ (q + ell * ell) : ℕ) : ℝ)
        < ((Grassmann.NonExpanding.gauss2 S.card q : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro Q W s hQd hQW hWS hWd hdense
    rw [h𝒬, Finset.mem_filter]
    exact ⟨mem_grAmbient.2 ⟨le_trans hQW hWS, hQd⟩, ⟨s, W, hQW, hWS, hWd, hdense⟩⟩



/-- `theorem33_contradiction_of_cutoff` at cutoff `r = q` and `η = 2^{-Cq²}`, with the decoding
step supplied by `LemmaD8At C`. -/
theorem theorem33_contradiction.{u, v} {C : ℝ} (h8 : LemmaD8At.{u, v} C)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (σ : Type v) [Fintype σ] [DecidableEq σ]
    (F : Submodule (ZMod 2) (F2Vec ι) → Option σ)
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hq4 : 4 ≤ q)
    (hagr : (2 : ℝ) ^ ((4 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell) (fun p => F p.1 = F p.2 ∧ F p.1 ≠ none))
    (𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)))
    (h𝒬sub : ∀ Q ∈ 𝒬, Q ≤ coordSubspace S ∧ Module.finrank (ZMod 2) Q = q)
    (h𝒬card : 𝒬.card * 2 ^ (q + ell * ell) < Grassmann.NonExpanding.gauss2 S.card q)
    (h𝒬mem : ∀ (Q W : Submodule (ZMod 2) (F2Vec ι)) (s : σ),
        Module.finrank (ZMod 2) Q = q → Q ≤ W → W ≤ coordSubspace S →
        Module.finrank (ZMod 2) W = S.card - q →
        (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
          ≤ finsetProb (zoomAmbient ell Q W) (fun U => F U = some s) → Q ∈ 𝒬) :
    False := by
  exact theorem33_contradiction_of_cutoff S ell q q
    ((2 : ℝ)^(-C*(q : ℝ)^2)) (by positivity) σ F hn hq le_rfl hq4
    (fun T hT => h8 S ell q σ T hn hq hT) hagr 𝒬 h𝒬sub h𝒬card h𝒬mem

/-- **Theorem 3.3 follows from Lemma D.8.**  The paper says only "in an entirely analogous way to
how Theorem D.7 is used to prove Theorem 3.2"; the analogous argument is `theorem33_contradiction`
above, run on `𝒬 = {Q ∈ Gr(𝔽₂^S, q) | Q already has a dense zoom window}`. -/
theorem theorem33At_of_lemmaD8.{u, v} {C : ℝ} (h8 : LemmaD8At.{u, v} C) :
    Theorem33At.{u, v} C := by
  intro ι _ _ S ell q σ _ _ F hn hq hagr
  exact theorem33_of_decoding S ell q q ((2 : ℝ)^(-C*(q : ℝ)^2))
    (by positivity) le_rfl σ F hn hq
    (fun T hT => h8 S ell q σ T hn hq hT) hagr

/-- **Theorem 3.3 of TR26-179**: there is an absolute constant `C > 0` for which `Theorem33At C`
holds.

The proof follows Appendix D: the Grassmann expansion theorem (Lemma D.6, `grassmannExpansion`,
resting on estimates of Ellis–Kindler–Lifshitz and Minzer–Zheng) gives Lemma D.8
(`lemmaD8At_of_grExpansionAt`), which gives Theorem 3.3 (`theorem33At_of_lemmaD8`).

`theorem_3_3` is universe-polymorphic in both `ι` and `Σ`, so it supplies
`Theorem33At.{u, u} C` for the middle PCP's `ι = VertexIndex V k`, `σ = MatAnswer V k`. -/
theorem theorem_3_3.{u, v} : ∃ C : ℝ, 0 < C ∧ Theorem33At.{u, v} C := by
  obtain ⟨C, hC, hexp⟩ := grassmannExpansion.{u}
  exact ⟨C, hC, theorem33At_of_lemmaD8 (lemmaD8At_of_grExpansionAt.{u, v} hexp)⟩

/-- The universe instantiation Lemma 5.16 needs: the middle PCP has `ι = VertexIndex V k` and
`σ = MatAnswer V k`, both in `V`'s universe, so it uses `Theorem33At.{u, u}`, which
`theorem_3_3` supplies because it is polymorphic in both universes (see `Theorem33At`). -/
theorem theorem_3_3_same_universe.{u} : ∃ C : ℝ, 0 < C ∧ Theorem33At.{u, u} C :=
  theorem_3_3.{u, u}

namespace Middle

/-! ## Notations 5.11-5.12: conditional expectations under `𝒟_mid` -/

section MidCond

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- **Notation 5.12 of TR26-179**: the conditional probability `ℙ[Tgt | Ev]` under `𝒟_mid`.

The paper writes this by putting the fixed components in their slots and `*` in the marginalised
ones; every such symbol of Section 5.3 is an instance of `midCond` for a suitable event `Ev` of
the six components.  A null condition gives `0`: the paper only defines the symbol for tuples of
nonzero probability, so this only makes the definition total. -/
def midCond (Tgt Ev : MidSample H k q₁ q₂ → Prop) : ℝ :=
  if h : (dMid H k ℓ₂ q₁ q₂ β hβ).probNNReal Ev = 0 then 0
  else ((dMid H k ℓ₂ q₁ q₂ β hβ).cond Ev h).prob Tgt

/-- **Notation 5.11 of TR26-179**: the probability of an event under `𝒟_mid`.

`Probability.FDist.prob` takes a `DecidablePred` instance, and a concretely written event and an
event passed through a lemma can carry instances that are propositionally but not definitionally
equal.  Stating every probability of this file through `midProb`, whose event argument is a
variable, keeps a single instance throughout. -/
def midProb (Ev : MidSample H k q₁ q₂ → Prop) : ℝ := (dMid H k ℓ₂ q₁ q₂ β hβ).prob Ev

variable {H k ℓ₂ q₁ q₂ β hβ}

theorem midProb_nonneg (Ev : MidSample H k q₁ q₂ → Prop) :
    0 ≤ midProb H k ℓ₂ q₁ q₂ β hβ Ev := Probability.FDist.prob_nonneg _ _

theorem midProb_le_one (Ev : MidSample H k q₁ q₂ → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev ≤ 1 := Probability.FDist.prob_le_one _ _

theorem midProb_congr {Ev Ev' : MidSample H k q₁ q₂ → Prop} (h : ∀ w, Ev w ↔ Ev' w) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev = midProb H k ℓ₂ q₁ q₂ β hβ Ev' :=
  Probability.FDist.prob_congr _ h

theorem midProb_mono {Ev Ev' : MidSample H k q₁ q₂ → Prop} (h : ∀ w, Ev w → Ev' w) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev ≤ midProb H k ℓ₂ q₁ q₂ β hβ Ev' :=
  Probability.FDist.prob_mono _ h

theorem midProb_eq_zero {Ev : MidSample H k q₁ q₂ → Prop} (h : ∀ w, ¬ Ev w) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev = 0 :=
  FourToOne.Middle.prob_eq_zero_of_forall_not _ _ h

/-- `Vrf_{F,G}` is the `𝒟_mid`-probability of the verifier event (Notation 5.14). -/
theorem vrfProb_eq_midProb (F : AliceTable H k q₁) (G : BobTable V k q₁) :
    vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) F G = midProb H k ℓ₂ q₁ q₂ β hβ (Vrf F G) := rfl

theorem midCond_nonneg (Tgt Ev : MidSample H k q₁ q₂ → Prop) :
    0 ≤ midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev := by
  unfold midCond
  split
  · exact le_refl 0
  · exact Probability.FDist.prob_nonneg _ _

theorem midCond_le_one (Tgt Ev : MidSample H k q₁ q₂ → Prop) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev ≤ 1 := by
  unfold midCond
  split
  · norm_num
  · exact Probability.FDist.prob_le_one _ _

/-- The denominator-free form: `ℙ[Tgt | Ev] · ℙ[Ev] = ℙ[Ev ∧ Tgt]`, valid also when `ℙ[Ev] = 0`. -/
theorem midCond_mul_prob (Tgt Ev : MidSample H k q₁ q₂ → Prop) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev * midProb H k ℓ₂ q₁ q₂ β hβ Ev
      = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w) := by
  classical
  have hle : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ Ev := midProb_mono fun w hw => hw.1
  have hge : 0 ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w) := midProb_nonneg _
  unfold midCond
  split
  · rename_i h
    have hz : midProb H k ℓ₂ q₁ q₂ β hβ Ev = 0 := by
      unfold midProb; simp [Probability.FDist.prob, h]
    rw [zero_mul]
    linarith
  · rename_i h
    have hpos : 0 < midProb H k ℓ₂ q₁ q₂ β hβ Ev := by
      have hc := (NNReal.coe_pos (r := (dMid H k ℓ₂ q₁ q₂ β hβ).probNNReal Ev)).2
        (pos_iff_ne_zero.2 h)
      unfold midProb
      simpa [Probability.FDist.prob] using hc
    have hcp : ((dMid H k ℓ₂ q₁ q₂ β hβ).cond Ev h).prob Tgt
        = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w)
          / midProb H k ℓ₂ q₁ q₂ β hβ Ev := by
      rw [Probability.FDist.cond_prob_eq]
      unfold midProb
      congr 1
      exact prob_dec_irrel _ _ _ _
    rw [hcp]
    exact div_mul_cancel₀ _ (ne_of_gt hpos)

/-- A conditional probability only depends on the target through its restriction to the
condition. -/
theorem midCond_congr (Tgt Tgt' Ev : MidSample H k q₁ q₂ → Prop)
    (h : ∀ w, Ev w → (Tgt w ↔ Tgt' w)) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev = midCond H k ℓ₂ q₁ q₂ β hβ Tgt' Ev := by
  classical
  unfold midCond
  split
  · rfl
  · rename_i hz
    rw [Probability.FDist.cond_prob_eq, Probability.FDist.cond_prob_eq]
    have hnum : (dMid H k ℓ₂ q₁ q₂ β hβ).prob (fun w => Ev w ∧ Tgt w)
        = (dMid H k ℓ₂ q₁ q₂ β hβ).prob (fun w => Ev w ∧ Tgt' w) :=
      Probability.FDist.prob_congr _ fun w => and_congr_right (h w)
    rw [hnum]

/-- A lower bound on a conditional probability, cleared of its denominator. -/
theorem prob_inter_ge_of_midCond_ge {Tgt Ev : MidSample H k q₁ q₂ → Prop} {c : ℝ}
    (h : c ≤ midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev) :
    c * midProb H k ℓ₂ q₁ q₂ β hβ Ev
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w) := by
  rw [← midCond_mul_prob Tgt Ev]
  exact mul_le_mul_of_nonneg_right h (midProb_nonneg _)

end MidCond

/-! ## Notation 5.14: the conditional verifier probabilities of Section 5.3 -/

section VrfCond

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- **Notation 5.14 of TR26-179**: `Vrf_{F,G}(E, A_in, *, *, *)`, the conditional expectation of
the verifier indicator given the tripled set `E` and the advice `A_in`. -/
def vrfIn (F : AliceTable H k q₁) (G : BobTable V k q₁) (E : EdgeChoice H k)
    (A_in : Fin q₁ → F2Vec (VertexIndex V k)) : ℝ :=
  midCond H k ℓ₂ q₁ q₂ β hβ (Vrf F G) (fun w => w.1 = E ∧ w.2.1 = A_in)

/-- **Notation 5.14 of TR26-179**: `Vrf_{F,G}(E, A_in, U, *, *)`, the conditional expectation of
the verifier indicator given Alice's whole question. -/
def vrfQ (F : AliceTable H k q₁) (G : BobTable V k q₁) (y : AliceQ2a H k q₁) : ℝ :=
  midCond H k ℓ₂ q₁ q₂ β hβ (Vrf F G) (fun w => aliceQ w = y)

variable {H k ℓ₂ q₁ q₂ β hβ}

theorem vrfQ_nonneg (F : AliceTable H k q₁) (G : BobTable V k q₁) (y : AliceQ2a H k q₁) :
    0 ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y := midCond_nonneg _ _

theorem vrfIn_nonneg (F : AliceTable H k q₁) (G : BobTable V k q₁) (E : EdgeChoice H k)
    (A_in : Fin q₁ → F2Vec (VertexIndex V k)) : 0 ≤ vrfIn H k ℓ₂ q₁ q₂ β hβ F G E A_in :=
  midCond_nonneg _ _

theorem vrfIn_le_one (F : AliceTable H k q₁) (G : BobTable V k q₁) (E : EdgeChoice H k)
    (A_in : Fin q₁ → F2Vec (VertexIndex V k)) : vrfIn H k ℓ₂ q₁ q₂ β hβ F G E A_in ≤ 1 :=
  midCond_le_one _ _

end VrfCond
/-! ## Alice-tables supported on `𝔽₂^E`

**Lemmas 5.15 and 5.16 are false in the ambient encoding without the condition of this
section.**  Notation 5.13 of
TR26-179 says Alice's entry `F[E, A_in, U]` *is* a bilinear map `𝔽₂^E ⊗ 𝔽₂^E → 𝔽₂`.  In the
ambient encoding an answer is a matrix on all of `VertexIndex V k` (`MatAnswer`), and
`Hardness.FourToOne.Middle.IsAliceEntry` constrains it only through `IsSymm`,
`NAESatisfyingBilin (tripledOf E)` and `bilinRankOn U ≤ 1` — and none of those three reads a
coordinate outside `E`, because on the support of `Game2a` one has `U ≤ 𝔽₂^{E'} ≤ 𝔽₂^E`
(`support_game2aQuestions` below) and every triple of `tripledOf E` lies in `E`.

So an `AliceTable` may carry arbitrary entries off `E × E`, and both §5.3 lemmas fail:

* *Lemma 5.15.*  Take `H` two-colourable, `f₀ = colorMat k χ`, and let `F[E, A_in, U] = f₀ + g_U`
  where `g_U` is symmetric, supported on `(ι \ E) × (ι \ E)` and varies with `U`; let
  `G[E', A_in, U'] = matProj E' f₀`.  Every entry is a legal `IsAliceEntry`/`IsBobEntry`, and
  `Vrf_{F,G} = 1` because `E' ⊆ E`, so the left-hand side is `1 - 2^{-ℓ₂}`; but
  `F[E,A_in,U₁] = F[E,A_in,U₂]` fails whenever `g_{U₁} ≠ g_{U₂}`.
* *Lemma 5.16.*  Same `F` with a single `g` of rank `> 2q₂+1`: `Vrf = 1 ≥ 2^{-q₂/3}`, yet
  `goodForms` — which asks for `bilinRank (bilinOfMat f) ≤ 2q₂+1` — is empty at every `A`, so the
  conclusion reads `4^{-ℓ₂²} ≤ 0`.

The paper's Step 2 of Lemma 5.15 is where this shows up: it produces unit vectors `x, y` with
`(F[E,A_in,U₁] - F[E,A_in,U₂])(x ⊗ y) = 1` and then needs `supp(x) ∪ supp(y) ⊆ E'` for some
`E' ⊆ E` — impossible when the difference lives off `E`.  Proposition 5.5
(`prob_subset_cond_midJoint_ge`) has the hypothesis `S ⊆ E.carrier`.

Adding the condition costs nothing: `value_game2a_le_of_forall_supported_tables` shows that
bounding `Vrf` over the *supported* tables already bounds `val(Game2a)`, because the table of a
strategy may be built from the projected strategy `y ↦ matProj E (σ y)` — the same normalisation
`Hardness.FourToOne.Outer.matProjTable` performs for `Game1b`. -/

section Supported

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- An Alice-table is **supported** when every non-`nil` entry is a form on
`𝔽₂^E ⊗ 𝔽₂^E`, i.e. its coefficient matrix vanishes outside `E × E`.  This is the Alice-side
analogue of `IsBobEntry` (Remark 4.6 of TR26-179), which Notation 5.13 asserts for Alice as well
but which `IsAliceEntry` does not record. -/
def SupportedAlice {H : Hypergraph3 V} {k q₁ : ℕ} (F : AliceTable H k q₁) : Prop :=
  ∀ y f, F.entry y = some f → matProj (tripledOf y.1).carrier f = f

/-- Restricting a form to `𝔽₂^S` does not change it on a subspace of `𝔽₂^S`. -/
theorem restrict_restrictBilin_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (U : Submodule (ZMod 2) (F2Vec ι)) (hU : U ≤ coordSubspace S)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    (restrictBilin S f).restrict U = f.restrict U := by
  ext x y
  show f (coordProj S (x : F2Vec ι)) (coordProj S (y : F2Vec ι)) = f (x : F2Vec ι) (y : F2Vec ι)
  rw [coordProj_eq_self_iff.2 (hU x.2), coordProj_eq_self_iff.2 (hU y.2)]

/-- `bilinRankOn U` does not see the coordinates outside `S` when `U ≤ 𝔽₂^S`. -/
theorem bilinRankOn_matProj_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (U : Submodule (ZMod 2) (F2Vec ι)) (hU : U ≤ coordSubspace S) (X : ι → ι → ZMod 2) :
    bilinRankOn U (bilinOfMat (matProj S X)) = bilinRankOn U (bilinOfMat X) := by
  rw [bilinOfMat_matProj, bilinRankOn, bilinRankOn, restrict_restrictBilin_of_le S U hU]

/-- Restricting an answer to `𝔽₂^E ⊗ 𝔽₂^E` preserves Definition 5.7's constraint on Alice's
answer, provided `U ≤ 𝔽₂^E` (which holds on the support of `Game2a`). -/
theorem isAliceEntry_matProj {H : Hypergraph3 V} {k q₁ : ℕ} (y : AliceQ2a H k q₁)
    (hU : y.2.2 ≤ coordSubspace (tripledOf y.1).carrier) {f : MatAnswer V k}
    (hf : IsAliceEntry y f) :
    IsAliceEntry y (matProj (tripledOf y.1).carrier f) := by
  obtain ⟨hsymm, hnae, hrank⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · rw [bilinOfMat_matProj]; exact isSymm_restrictBilin _ hsymm
  · intro i
    have hmem : ∀ j : Fin 3, (tripledOf y.1).vert i j ∈ (tripledOf y.1).carrier :=
      fun j => Tripled.mem_carrier i j
    have hco : coeffMat (bilinOfMat (matProj (tripledOf y.1).carrier f))
        = matProj (tripledOf y.1).carrier f := coeffMat_bilinOfMat _
    have hco' : coeffMat (bilinOfMat f) = f := coeffMat_bilinOfMat _
    have h := hnae i
    rw [hco'] at h
    rw [hco]
    simpa [naeMat, matProj, hmem 0, hmem 1, hmem 2] using h
  · rw [bilinRankOn_matProj_of_le _ _ hU]; exact hrank

/-- **The two support facts of Definition 5.7 of TR26-179**: on the support of the question
distribution of `Game2a`, Bob's thinned set `E'` is a subset of Alice's tripled set `E`
(Definition 4.4) and Alice's subspace `U` lies inside `𝔽₂^{E'}` (Remark 5.2).

This is the Alice-side analogue of
`Hardness.FourToOne.Outer.fst_subset_carrier_of_game1aQuestions`; the proof unfolds the
`q₂`-free presentation `game2aQuestions_eq_bind_midMarginal` of the question distribution
(Remark 5.8). -/
theorem support_game2aQuestions {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
    [Nonempty (EdgeChoice H k)] (hq : q₂ ≤ ℓ₂)
    {z : BobQ2a V k q₁ × AliceQ2a H k q₁}
    (hz : (game2aQuestions H k ℓ₂ q₁ q₂ β hβ).p z ≠ 0) :
    z.1.1 ⊆ (tripledOf z.2.1).carrier ∧ z.2.2.2 ≤ coordSubspace z.1.1 := by
  classical
  rw [game2aQuestions_eq_bind_midMarginal H k ℓ₂ q₁ q₂ β hβ hq, Probability.FDist.bind_apply] at hz
  obtain ⟨E, -, hE⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨-, hE2⟩ := mul_ne_zero_iff.1 hE
  rw [Probability.FDist.bind_apply] at hE2
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE2
  obtain ⟨hw1, hw2⟩ := mul_ne_zero_iff.1 hw
  -- read `z` off the kernel of Step 2 of Definition 5.7
  rw [game2aKernel, FDist.map_apply, Probability.FDist.probNNReal] at hw2
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw2
  by_cases hzeq : ((w.1, w.2.1, w.2.2 ⊔ Submodule.span (ZMod 2) {x}), (E, w.2.1, w.2.2)) = z
  swap
  · simp [hzeq] at hx
  -- identify the three components of `z`
  have hz1 : z.1.1 = w.1 := by rw [← hzeq]
  have hz2 : z.2.1 = E := by rw [← hzeq]
  have hz3 : z.2.2.2 = w.2.2 := by rw [← hzeq]
  rw [hz1, hz2, hz3]
  -- unfold `midMarginal` (Remark 5.3)
  rw [midMarginal, Probability.FDist.bind_apply] at hw1
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw1
  obtain ⟨hS1, hS2⟩ := mul_ne_zero_iff.1 hS
  rw [FDist.map_apply, Probability.FDist.probNNReal] at hS2
  obtain ⟨A, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS2
  by_cases hAeq : (S, A.1, spanOf A.2) = w
  swap
  · simp [hAeq] at hA
  have hAp : ((Probability.FDist.iid (uniformCoord S) q₁).prod (Probability.FDist.iid (uniformCoord S) ℓ₂)).p A ≠ 0 := by
    simpa [hAeq] using hA
  have hw1' : w.1 = S := by rw [← hAeq]
  have hw2' : w.2.2 = spanOf A.2 := by rw [← hAeq]
  rw [hw1', hw2']
  constructor
  · -- `E' = S` is a thinning of `E`
    rw [thin, FDist.map_apply, Probability.FDist.probNNReal] at hS1
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS1
    by_cases hSc : thinSet (tripledOf E) c = S
    · rw [← hSc]; exact thinSet_subset_carrier _ c
    · simp [hSc] at hc
  · -- `U = span(A')` with every `A' t` supported on `S`
    rw [FDist.prod_apply] at hAp
    have hA2 : (Probability.FDist.iid (uniformCoord S) ℓ₂).p A.2 ≠ 0 := (mul_ne_zero_iff.1 hAp).2
    rw [iid_uniformCoord_apply] at hA2
    by_cases hsupp : ∀ t, SupportedIn S (A.2 t)
    · refine Submodule.span_le.2 ?_
      rintro v ⟨t, rfl⟩
      exact supportedIn_iff.1 (hsupp t)
    · simp [hsupp] at hA2

/-- **`value_game2a_le_of_forall_tables`, restricted to supported tables.**  A bound
on `Vrf_{F,G}` valid for every *supported* Alice-table `F` and every Bob-table `G` already bounds
`val(Game2a[H, k, ℓ₂, q₁, q₂, β])`.

The reason is the normalisation of `Hardness.FourToOne.Outer.matProjTable`: given a strategy `σ`,
build Alice's table from the projected strategy `y ↦ matProj E (σ.2 y)`.  On the support of the
question distribution the projection changes neither the acceptance predicate
(`isAliceEntry_matProj`, using `U ≤ 𝔽₂^{E'} ≤ 𝔽₂^E`) nor Bob's view of the answer
(`matProj E' ∘ matProj E = matProj E'`, using `E' ⊆ E`). -/
theorem value_game2a_le_of_forall_supported_tables {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ}
    {β : NNReal} {hβ : β ≤ 1} [Nonempty (EdgeChoice H k)] {c : ℝ} (hq : q₂ ≤ ℓ₂)
    (h : ∀ (F : AliceTable H k q₁) (G : BobTable V k q₁), SupportedAlice F →
      vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) F G ≤ c) :
    (game2a H k ℓ₂ q₁ q₂ β hβ).value ≤ c := by
  classical
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  set s : AliceQ2a H k q₁ → MatAnswer V k :=
    fun y => matProj (tripledOf y.1).carrier (σ.2 y) with hs
  set F : AliceTable H k q₁ := aliceTableOf s with hF
  set G : BobTable V k q₁ := bobTableOf σ.1 with hG
  have hsup : SupportedAlice F := by
    intro y f hf
    by_cases hy : IsAliceEntry y (s y)
    · have : f = s y := by
        have : F.entry y = some (s y) := by
          show (if IsAliceEntry y (s y) then some (s y) else none) = _
          simp only [hy, ite_true]
        rw [this] at hf
        exact (Option.some_injective _ hf).symm
      rw [this, hs]
      exact matProj_matProj _ _
    · exfalso
      have : F.entry y = none := by
        show (if IsAliceEntry y (s y) then some (s y) else none) = _
        simp only [hy, ite_false]
      rw [this] at hf
      exact absurd hf (by simp)
  refine le_trans ?_ (h F G hsup)
  unfold Game.winProb vrfProb
  show (game2aQuestions H k ℓ₂ q₁ q₂ β hβ).prob _ ≤ _
  rw [game2aQuestions_eq_map_dMid, Probability.FDist.prob_map_preimage]
  refine FDist.prob_mono_of_support _ (fun w hw hacc => ?_)
  obtain ⟨hsymm, hnae, hrank, hres⟩ := hacc
  -- the two support facts at `(bobQ w, aliceQ w)`
  have hzp : (game2aQuestions H k ℓ₂ q₁ q₂ β hβ).p (bobQ w, aliceQ w) ≠ 0 := by
    rw [game2aQuestions_eq_map_dMid]
    exact FDist.map_point_ne_zero_of_point_ne_zero _ _ hw
  obtain ⟨hEsub, hUle⟩ := support_game2aQuestions (hβ := hβ) hq hzp
  have hUle' : (aliceQ w).2.2 ≤ coordSubspace (tripledOf (aliceQ w).1).carrier :=
    le_trans hUle (coordSubspace_mono hEsub)
  have hAlice : IsAliceEntry (aliceQ w) (s (aliceQ w)) :=
    isAliceEntry_matProj (aliceQ w) hUle' ⟨hsymm, hnae, hrank⟩
  refine ⟨s (aliceQ w), σ.1 (bobQ w), ?_, ?_, ?_⟩
  · show (if IsAliceEntry (aliceQ w) (s (aliceQ w)) then _ else _) = _
    simp only [hAlice, ite_true]
  · have hBob : IsBobEntry (bobQ w) (σ.1 (bobQ w)) := by
      show matProj (bobQ w).1 (σ.1 (bobQ w)) = σ.1 (bobQ w)
      rw [hres, matProj_matProj]
    show (if IsBobEntry (bobQ w) (σ.1 (bobQ w)) then _ else _) = _
    simp only [hBob, ite_true]
  · have hEsub' : w.2.2.2.2.1 ⊆ (tripledOf w.1).carrier := hEsub
    show matProj w.2.2.2.2.1 (matProj (tripledOf w.1).carrier (σ.2 (aliceQ w))) = _
    rw [matProj_matProj_of_subset hEsub']
    exact hres.symm
end Supported

/-! ### Numeric consequences of Condition 3.9 used by Lemma 5.19 -/

section Numerics

/-- Condition 3.9 gives `q₂ ≥ C ℓ₁² ≥ 40`, in particular the `q₂ ≥ 24` used in the proof of
Lemma 5.19 of TR26-179. -/
theorem Condition39.twentyFour_le_q₂ {C : ℝ} (P : Condition39 C) : (24 : ℝ) ≤ (P.q₂ : ℝ) := by
  have hl : (1 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast P.ell₁_pos
  have hC : (40 : ℝ) ≤ C := P.hC
  have h1 : (40 : ℝ) ≤ C * (P.ell₁ : ℝ) ^ 2 := by nlinarith
  linarith [P.q₂_ge]

/-- The numeric step "`2^{-q₂/4} - 2^{1-q₂/3} ≥ 2^{1-q₂/3}`, where we used `q₂ ≥ 24`" of the proof
of Lemma 5.19 of TR26-179. -/
theorem two_mul_rpow_le {C : ℝ} (P : Condition39 C) :
    2 * (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3) ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 4) := by
  have h24 := Condition39.twentyFour_le_q₂ P
  have hexp : (2 : ℝ) - (P.q₂ : ℝ) / 3 ≤ -(P.q₂ : ℝ) / 4 := by linarith
  have hrw : 2 * (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3) = (2 : ℝ) ^ (2 - (P.q₂ : ℝ) / 3) := by
    rw [show (2 : ℝ) - (P.q₂ : ℝ) / 3 = 1 + (1 - (P.q₂ : ℝ) / 3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hrw]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- **The entry condition of Step 1 of the proof of Lemma 5.16 of TR26-179**:
`2^{-2q₂/3} - 2^{-ℓ₂} ≥ 2^{4-q₂}`, so that Lemma 5.15's conclusion clears Theorem 3.3's
equality-test hypothesis.  "Where we used Condition 3.9 in the last transition": here that is
`q₂ ≥ 24` and `q₂ ≤ ℓ₂`. -/
theorem two_rpow_four_sub_le {C : ℝ} (P : Condition39 C) :
    (2 : ℝ) ^ ((4 : ℝ) - (P.q₂ : ℝ))
      ≤ (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 3) - (2 : ℝ) ^ (-(P.ell₂ : ℝ)) := by
  have h24 := Condition39.twentyFour_le_q₂ P
  have hq2ell := P.q₂_le_ell₂
  have h1 : (2 : ℝ) ^ ((5 : ℝ) - (P.q₂ : ℝ)) ≤ (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(P.ell₂ : ℝ)) ≤ (2 : ℝ) ^ ((4 : ℝ) - (P.q₂ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ ((5 : ℝ) - (P.q₂ : ℝ)) = 2 * (2 : ℝ) ^ ((4 : ℝ) - (P.q₂ : ℝ)) := by
    rw [show (5 : ℝ) - (P.q₂ : ℝ) = 1 + ((4 : ℝ) - (P.q₂ : ℝ)) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-- **The Lemma B.5 threshold of Step 1 of the proof of Lemma 5.16 of TR26-179**: Theorem 3.3's
agreement `2^{-C₃ q₂²}` exceeds the threshold `2^{4-(ℓ₂-q₂)/2}` of
`bilinRank_le_of_finsetProb_gt`, which is what forces `rank h_Q ≤ 2q₂ + 1`.

This is exactly the content of the `hell₂` hypothesis of `prob_goodForms_nonempty_cond_ge`, and
the reason for that hypothesis: Table 1's `ℓ₂ ≥ C q₂²` with `40 ≤ C` does not imply
`q₂ + 8 + 2 C₃ q₂² < ℓ₂` for an unrelated `C₃`. -/
theorem bilinB5_threshold_lt {C C₃ : ℝ} (P : Condition39 C)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ)) :
    (2 : ℝ) ^ ((4 : ℝ) - ((P.ell₂ : ℝ) - (P.q₂ : ℝ)) / 2)
      < (2 : ℝ) ^ (-C₃ * (P.q₂ : ℝ) ^ 2) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Condition 3.9 gives `ℓ₂ ≥ C q₂² ≥ 40 · 24² = 23040`, in particular `ℓ₂ ≥ 1000`. -/
theorem Condition39.thousand_le_ell₂ {C : ℝ} (P : Condition39 C) : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := by
  have h24 := Condition39.twentyFour_le_q₂ P
  have hC : (40 : ℝ) ≤ C := P.hC
  have h : C * (P.q₂ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := P.ell₂_ge
  nlinarith [sq_nonneg ((P.q₂ : ℝ) - 24)]

/-- Table 1's `k ≥ ε^{-C} exp(exp ℓ₂)` with `ε < 1 ≤ ε^{-C}` gives the `ε`-free form. -/
theorem Condition39.exp_exp_le_k {C : ℝ} (P : Condition39 C) :
    Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := by
  have hε : (1 : ℝ) ≤ P.ε ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos P.ε_pos P.ε_lt_one.le
      (neg_nonpos.2 P.C_pos.le)
  have hexp : (0 : ℝ) < Real.exp (Real.exp (P.ell₂ : ℝ)) := Real.exp_pos _
  have h := P.k_ge
  nlinarith

/-- `8x² < exp x` for `x ≥ 1000`, via `exp x = exp(x/3)³ ≥ (1 + x/3)³ ≥ x³/27`.

This is the growth estimate behind the final numeric transition of Lemma 5.19 of TR26-179. -/
theorem eight_sq_lt_exp {x : ℝ} (hx : (1000 : ℝ) ≤ x) : 8 * x ^ 2 < Real.exp x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h1 : x / 3 + 1 ≤ Real.exp (x / 3) := Real.add_one_le_exp _
  have h0 : (0 : ℝ) ≤ x / 3 + 1 := by linarith
  have hcube : (x / 3 + 1) ^ 3 ≤ Real.exp (x / 3) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have hsplit : Real.exp (x / 3) ^ 3 = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← hsplit]
  nlinarith [sq_nonneg x, hx0]

/-- The pure-real core of the final numeric transition of Lemma 5.19 of TR26-179:
`4^{-ℓ²} · 2^{-q/3} · 2^{1-ℓ²-q/3} = 2^{1-3ℓ²-2q/3} > k^{-1/2}` whenever `k ≥ exp(exp ℓ)`,
`q ≤ ℓ` and `ℓ ≥ 1000`. -/
theorem rpow_neg_half_lt_aux {ell q kk : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ ell) (hell : 1000 ≤ ell)
    (hk : Real.exp (Real.exp ell) ≤ kk) :
    kk ^ (-(1 : ℝ) / 2)
      < (4 : ℝ) ^ (-(ell ^ 2)) * (2 : ℝ) ^ (-q / 3) * (2 : ℝ) ^ (1 - ell ^ 2 - q / 3) := by
  have hkpos : (0 : ℝ) < kk := lt_of_lt_of_le (Real.exp_pos _) hk
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num); linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [Real.rpow_def_of_pos hkpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hlog4,
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  have hlogk : Real.exp ell ≤ Real.log kk := by
    have := Real.log_le_log (Real.exp_pos _) hk
    rwa [Real.log_exp] at this
  have hbig := eight_sq_lt_exp hell
  nlinarith [sq_nonneg ell, mul_le_mul_of_nonneg_right hlog2le
    (by nlinarith : (0 : ℝ) ≤ 3 * ell ^ 2 + 2 * q / 3 - 1)]

/-- `2^{-ℓ²} · 2^{1-q/3} = 2^{1-ℓ²-q/3}`: the last regrouping of the proof of Lemma 5.19. -/
theorem two_rpow_merge (x y : ℝ) :
    (2 : ℝ) ^ (-(x ^ 2)) * (2 : ℝ) ^ (1 - y / 3) = (2 : ℝ) ^ (1 - x ^ 2 - y / 3) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- **The final numeric transition of the proof of Lemma 5.19 of TR26-179**:
`2^{-2ℓ₂²-q₂/3} · 2^{1-ℓ₂²-q₂/3} > k^{-1/2}`, the product of Equation (5.10)'s bound with the
per-tuple bound of Step 2.  "Where we used Condition 3.9 in the last transition": here that is
`ℓ₂ ≥ C q₂² ≥ 23040` together with `k ≥ ε^{-C} exp(exp ℓ₂) ≥ exp(exp ℓ₂)`. -/
theorem k_rpow_neg_half_lt {C : ℝ} (P : Condition39 C) :
    (P.k : ℝ) ^ (-(1 : ℝ) / 2)
      < (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
        * (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2 - (P.q₂ : ℝ) / 3) :=
  rpow_neg_half_lt_aux (Nat.cast_nonneg _) P.q₂_le_ell₂ (Condition39.thousand_le_ell₂ P)
    (Condition39.exp_exp_le_k P)

/-! ### The error terms of Propositions 5.4 and 4.8, under Condition 3.9

Steps 2 and 3 of the proof of Lemma 5.16 replace a `𝒟_mid`-conditional by a uniform distribution,
paying the total-variation errors of Propositions 5.4 and 4.8:
`4^{q₁+ℓ₂} β √(|E|/3) + 2^{ℓ₂}/2^{|E|}` with `|E| = 3k` and `β = k^{-3/4}`.  Both terms are below
`2^{-2ℓ₂²-1}`, which is what leaves the `2^{1-ℓ₂²} - error ≥ 2^{-ℓ₂²}` of Step 2 and the
`¼·2^{-q₂-ℓ₂²} - error ≥ 4^{-ℓ₂²}` of Step 3 with room to spare.

The explicit range `q₁ ≤ 6ℓ₁·4^{ℓ₁}` covers Table 1's advice and the larger critical advice
needed by Game2c; the remaining estimates use `k ≥ exp(exp ℓ₂)` and `ℓ₂ ≥ 1000`. -/

/-- **The allowed advice is negligible against `ℓ₂`**: `q₁ ≤ 6ℓ₁·4^{ℓ₁} ≤ 2^{8ℓ₁}` while
`ℓ₂ ≥ C q₂² ≥ q₂ ≥ C ℓ₁² ≥ 40 ℓ₁² ≥ 8ℓ₁`, so `q₁ ≤ 2^{ℓ₂}`.

In §5.3 this is what lets `k^{1/4}` absorb the factor `4^{q₁}` in the error terms of
Propositions 5.4 and 4.8. -/
theorem Condition39.q₁_le_two_pow_ell₂ {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) : q₁ ≤ 2 ^ P.ell₂ := by
  have hℓ₁ : 1 ≤ P.ell₁ := P.ell₁_pos
  have h40 : (40 : ℝ) * (P.ell₁ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) := by
    have h1 : (40 : ℝ) * (P.ell₁ : ℝ) ^ 2 ≤ C * (P.ell₁ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right P.hC (by positivity)
    have h2 := P.q₂_ge
    have h3 := P.q₂_le_ell₂
    linarith
  have h40' : 40 * P.ell₁ ^ 2 ≤ P.ell₂ := by exact_mod_cast h40
  have h8 : 8 * P.ell₁ ≤ P.ell₂ := by nlinarith
  calc q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁ := hq₁
    _ ≤ 2 ^ (6 * P.ell₁) * 2 ^ (2 * P.ell₁) := by
        rw [show (2 : ℕ) ^ (2 * P.ell₁) = 4 ^ P.ell₁ by rw [pow_mul]; norm_num]
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2 ^ (8 * P.ell₁) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ P.ell₂ := Nat.pow_le_pow_right (by norm_num) h8

/-- The pure-real core of the error estimate: for `ℓ ≥ 1000` and `0 ≤ Q ≤ 2^ℓ`,
`4 log 2 · (2Q + 2ℓ + 2ℓ² + 1) ≤ exp ℓ`.

The polynomial part is absorbed by the cube bound `(ℓ/3+1)³ ≤ exp ℓ` (as in `eight_sq_lt_exp`),
and the exponential part by `exp(ℓ(1 - log 2)) ≥ 1 + 300 ≥ 12`. -/
theorem four_log_two_mul_le_exp {ell Q : ℝ} (hell : 1000 ≤ ell) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ Real.exp (ell * Real.log 2)) :
    4 * Real.log 2 * (2 * Q + 2 * ell + 2 * ell ^ 2 + 1) ≤ Real.exp ell := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hpoly : 23 * ell ^ 2 ≤ Real.exp ell := by
    have h1 : ell / 3 + 1 ≤ Real.exp (ell / 3) := Real.add_one_le_exp _
    have h0 : (0 : ℝ) ≤ ell / 3 + 1 := by linarith
    have hcube : (ell / 3 + 1) ^ 3 ≤ Real.exp (ell / 3) ^ 3 := pow_le_pow_left₀ h0 h1 3
    have hsplit : Real.exp (ell / 3) ^ 3 = Real.exp ell := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hsplit]
    nlinarith [sq_nonneg ell]
  have hexpsplit : Real.exp ell
      = Real.exp (ell * Real.log 2) * Real.exp (ell * (1 - Real.log 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hgap : (12 : ℝ) ≤ Real.exp (ell * (1 - Real.log 2)) := by
    have h1 : (1 : ℝ) + ell * (1 - Real.log 2) ≤ Real.exp (ell * (1 - Real.log 2)) := by
      have := Real.add_one_le_exp (ell * (1 - Real.log 2))
      linarith
    nlinarith
  have hQexp : 12 * Q ≤ Real.exp ell := by
    calc 12 * Q ≤ 12 * Real.exp (ell * Real.log 2) := by linarith
      _ ≤ Real.exp (ell * (1 - Real.log 2)) * Real.exp (ell * Real.log 2) := by
          have hpos : (0 : ℝ) < Real.exp (ell * Real.log 2) := Real.exp_pos _
          nlinarith
      _ = Real.exp ell := by rw [hexpsplit]; ring
  nlinarith [hpoly, hQexp, Real.exp_pos ell]

/-- **The Proposition 5.4 error term under Condition 3.9**: `4^{q₁+ℓ₂} · β · √k ≤ 2^{-2ℓ₂²-1}`.

With `β = k^{-3/4}` the left-hand side is `2^{2(q₁+ℓ₂)} k^{-1/4}`, so the claim is
`log 2 · (2q₁ + 2ℓ₂ + 2ℓ₂² + 1) ≤ ¼ log k`, and `log k ≥ exp ℓ₂` by Table 1's
`k ≥ ε^{-C} exp(exp ℓ₂)`.  `four_log_two_mul_le_exp` is that inequality. -/
theorem Condition39.four_pow_beta_sqrt_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (q₁ + P.ell₂) * P.β * Real.sqrt (P.k : ℝ)
      ≤ (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) := by
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hkpos : (0 : ℝ) < (P.k : ℝ) := by linarith
  have hlogk : Real.exp (P.ell₂ : ℝ) ≤ Real.log (P.k : ℝ) := by
    have h := Condition39.exp_exp_le_k P
    have h2 := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at h2
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  have hQ : (q₁ : ℝ) ≤ Real.exp ((P.ell₂ : ℝ) * Real.log 2) := by
    have h1 : (q₁ : ℝ) ≤ ((2 ^ P.ell₂ : ℕ) : ℝ) := by
      exact_mod_cast Condition39.q₁_le_two_pow_ell₂ P hq₁
    have h2 : ((2 ^ P.ell₂ : ℕ) : ℝ) = Real.exp ((P.ell₂ : ℝ) * Real.log 2) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) P.ell₂,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      exact congrArg Real.exp (mul_comm _ _)
    rwa [h2] at h1
  have hkey := four_log_two_mul_le_exp hell (Nat.cast_nonneg q₁) hQ
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, P.β_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (2 : ℝ) (2 * (q₁ + P.ell₂)), mul_assoc, ← Real.rpow_add hkpos,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_def_of_pos hkpos,
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith [hkey, hlogk, hell]

/-- **The admissibility hypothesis of Propositions 4.8 and 5.4 under Condition 3.9**:
`4^{q₁+ℓ₂} β ≤ 1`, the side condition under which their formal versions apply. -/
theorem Condition39.four_pow_beta_le_one {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (q₁ + P.ell₂) * P.β ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hs : (1 : ℝ) ≤ Real.sqrt (P.k : ℝ) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hk1
  have hApos : 0 ≤ (4 : ℝ) ^ (q₁ + P.ell₂) * P.β := by
    have := P.β_pos; positivity
  have hmain := Condition39.four_pow_beta_sqrt_le P hq₁
  have hsmall : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) ≤ 1 := by
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg ((P.ell₂:ℝ))])
  nlinarith [hApos, hs, hmain, hsmall]

/-- **The Proposition 5.4 fibre error under Condition 3.9**: `2^{ℓ₂}/2^{3k} ≤ 2^{-2ℓ₂²-1}`,
since `3k ≥ k ≥ exp(exp ℓ₂) > 8ℓ₂² ≥ ℓ₂ + 2ℓ₂² + 1`. -/
theorem Condition39.two_pow_ell₂_div_le {C : ℝ} (P : Condition39 C) :
    (2 : ℝ) ^ P.ell₂ / (2 : ℝ) ^ (3 * P.k) ≤ (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) := by
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  have hk : Real.exp (Real.exp (P.ell₂ : ℝ)) ≤ (P.k : ℝ) := Condition39.exp_exp_le_k P
  have h8 : 8 * (P.ell₂ : ℝ) ^ 2 < Real.exp (P.ell₂ : ℝ) := eight_sq_lt_exp hell
  have hexple : Real.exp (P.ell₂ : ℝ) ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have := Real.add_one_le_exp (P.ell₂ : ℝ)
    linarith
  have hkbig : 8 * (P.ell₂ : ℝ) ^ 2 ≤ (P.k : ℝ) := by linarith
  rw [← Real.rpow_natCast (2:ℝ) P.ell₂, ← Real.rpow_natCast (2:ℝ) (3 * P.k),
    ← Real.rpow_sub (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  nlinarith [hkbig, hell]

/-- **The final numeric transition of Step 3 of Lemma 5.16**:
`4^{-ℓ₂²} + 2^{-2ℓ₂²-1} ≤ ¼ · 2^{-q₂-ℓ₂²}`.

In exponents this is `1 - 2ℓ₂² ≤ -2 - q₂ - ℓ₂²`, i.e. `ℓ₂² ≥ q₂ + 3`, which Table 1's
`ℓ₂ ≥ 1000 ≥ q₂` supplies with enormous room. -/
theorem Condition39.four_rpow_neg_le {C : ℝ} (P : Condition39 C) :
    (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) + (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1)
      ≤ (1 : ℝ) / 4 * (2 : ℝ) ^ (-(P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2) := by
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  have hq : (P.q₂ : ℝ) ≤ (P.ell₂ : ℝ) := P.q₂_le_ell₂
  have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [Real.rpow_natCast]
  have h4 : (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) = (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) := by
    rw [← h2sq, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hhalf : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1)
      = (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) * (1 / 2) := by
    rw [show (-2 * (P.ell₂ : ℝ) ^ 2 - 1) = (-2 * (P.ell₂ : ℝ) ^ 2) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 1,
      Real.rpow_one]
    norm_num
  have hquarter : (1 : ℝ) / 4 * (2 : ℝ) ^ (-(P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2)
      = (2 : ℝ) ^ (-2 - (P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2) := by
    rw [show (-2 - (P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2)
        = (-2 : ℝ) + (-(P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 2, h2sq]
    norm_num
  have hmono : (2 : ℝ) ^ (1 - 2 * (P.ell₂ : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ (-2 - (P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hdouble : (2 : ℝ) ^ (1 - 2 * (P.ell₂ : ℝ) ^ 2)
      = 2 * (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) := by
    rw [show (1 - 2 * (P.ell₂ : ℝ) ^ 2) = (1 : ℝ) + (-2 * (P.ell₂ : ℝ) ^ 2) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  rw [h4, hhalf, hquarter]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) := by positivity
  linarith [hmono, hdouble]

/-- **The numeric step (c) of Lemma 5.15 of TR26-179**: under Condition 3.9 the three error terms
of Equation (5.4) sum to at most `2^{-ℓ₂}`.

The three are the Proposition 5.5 thinning error `4^{q₁+2ℓ₂+4} β √k` (stated generously: the
paper's is `4^{q₁+ℓ₂+2} β`), the Proposition 5.4 fibre error `2^{ℓ₂+1}/2^{3k}`, and the
diagonal term `1/(2^{ℓ₂+1}-1)` that `avg_grPairsIn_le` pays.  The diagonal term alone is up to
two thirds of `2^{-ℓ₂}` (it is `≥ 2^{-ℓ₂-1}`), which is why the other two have to be
`2^{-2ℓ₂²}`-small and not merely polynomially small. -/
theorem Condition39.lemma515_error_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
        + (2 : ℝ) ^ (P.ell₂ + 1) / (2 : ℝ) ^ (3 * P.k)
        + 1 / ((2 : ℝ) ^ (P.ell₂ + 1) - 1)
      ≤ (2 : ℝ) ^ (-(P.ell₂ : ℝ)) := by
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  set x : ℝ := (2 : ℝ) ^ ((P.ell₂ : ℝ)) with hxdef
  set y : ℝ := (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) with hydef
  have hypos : (0 : ℝ) < y := by rw [hydef]; positivity
  have hxpow : (2 : ℝ) ^ P.ell₂ = x := by rw [hxdef, Real.rpow_natCast]
  have hx2 : (2 : ℝ) ≤ x := by
    have h : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((P.ell₂ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [Real.rpow_one] at h
  have hxpos : (0 : ℝ) < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hxsucc : (2 : ℝ) ^ (P.ell₂ + 1) = 2 * x := by rw [pow_succ, hxpow]; ring
  have hxinv : (2 : ℝ) ^ (-(P.ell₂ : ℝ)) = 1 / x := by
    rw [hxdef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  -- the Proposition 5.5 term
  have h4 : (4 : ℝ) ^ P.ell₂ = x ^ 2 := by
    rw [← hxpow, ← pow_mul, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, Nat.mul_comm]
  have hA : (4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
      ≤ 256 * x ^ 2 * y := by
    have hsplit : (4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4)
        = (4 : ℝ) ^ (q₁ + P.ell₂) * (256 * x ^ 2) := by
      have h1 : (4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4)
          = (4 : ℝ) ^ (q₁ + P.ell₂) * (4 : ℝ) ^ (P.ell₂ + 4) := by
        rw [← pow_add]; congr 1; omega
      have h2 : (4 : ℝ) ^ (P.ell₂ + 4) = 256 * x ^ 2 := by
        rw [pow_add, h4]; norm_num; ring
      rw [h1, h2]
    have hbase := Condition39.four_pow_beta_sqrt_le P hq₁
    calc (4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
        = (256 * x ^ 2) * ((4 : ℝ) ^ (q₁ + P.ell₂) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)) := by
          rw [hsplit]; ring
      _ ≤ (256 * x ^ 2) * y := by
          exact mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = 256 * x ^ 2 * y := by ring
  -- the Proposition 5.4 fibre term
  have hB : (2 : ℝ) ^ (P.ell₂ + 1) / (2 : ℝ) ^ (3 * P.k) ≤ 2 * y := by
    have h := Condition39.two_pow_ell₂_div_le P
    have hrw : (2 : ℝ) ^ (P.ell₂ + 1) / (2 : ℝ) ^ (3 * P.k)
        = 2 * ((2 : ℝ) ^ P.ell₂ / (2 : ℝ) ^ (3 * P.k)) := by rw [pow_succ]; ring
    rw [hrw]
    linarith
  -- the diagonal term
  have hC : 1 / ((2 : ℝ) ^ (P.ell₂ + 1) - 1) ≤ (2 / 3) * (1 / x) := by
    rw [hxsucc]
    have hle : 3 * x / 2 ≤ 2 * x - 1 := by linarith
    have hpos : (0 : ℝ) < 3 * x / 2 := by linarith
    have h := div_le_div_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1) hpos hle
    have heq : (1 : ℝ) / (3 * x / 2) = (2 / 3) * (1 / x) := by field_simp
    rwa [heq] at h
  -- the two small terms together
  have hx3 : x ^ 3 = (2 : ℝ) ^ (3 * (P.ell₂ : ℝ)) := by
    have h1 : x ^ (3 : ℕ) = x ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast x 3).symm
    rw [h1, hxdef, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hxy : x ^ 3 * y = (2 : ℝ) ^ (3 * (P.ell₂ : ℝ) - 2 * (P.ell₂ : ℝ) ^ 2 - 1) := by
    rw [hx3, hydef, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hy3 : 774 * (x ^ 3 * y) ≤ 1 := by
    have hsmall : (2 : ℝ) ^ (3 * (P.ell₂ : ℝ) - 2 * (P.ell₂ : ℝ) ^ 2 - 1)
        ≤ (2 : ℝ) ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h774 : (774 : ℝ) * (2 : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hxy]
    linarith
  have hxx : x ≤ x ^ 3 := by nlinarith
  have hmul : x * y ≤ x ^ 3 * y := mul_le_mul_of_nonneg_right hxx hypos.le
  have hfin : 256 * x ^ 2 * y + 2 * y ≤ (1 / 3) * (1 / x) := by
    have h3x : (0 : ℝ) < 3 * x := by linarith
    have key : (256 * x ^ 2 * y + 2 * y) * (3 * x) ≤ 1 := by nlinarith [hy3, hmul]
    have heq : (1 : ℝ) / 3 * (1 / x) = 1 / (3 * x) := by field_simp
    rw [heq]
    calc 256 * x ^ 2 * y + 2 * y = ((256 * x ^ 2 * y + 2 * y) * (3 * x)) / (3 * x) := by
          field_simp
      _ ≤ 1 / (3 * x) := div_le_div_of_nonneg_right key h3x.le
  rw [hxinv]
  linarith

/-- Table 1's `k ≥ ε^{-C} exp(exp ℓ₂)` dwarfs `ℓ₂`: `exp(exp x) ≥ exp x + 1 ≥ x + 2`. -/
theorem Condition39.ell₂_le_k {C : ℝ} (P : Condition39 C) : (P.ell₂ : ℝ) ≤ (P.k : ℝ) := by
  have h := Condition39.exp_exp_le_k P
  have h1 : (P.ell₂ : ℝ) + 1 ≤ Real.exp (P.ell₂ : ℝ) := Real.add_one_le_exp _
  have h2 : Real.exp (P.ell₂ : ℝ) + 1 ≤ Real.exp (Real.exp (P.ell₂ : ℝ)) := Real.add_one_le_exp _
  linarith

end Numerics

/-- `Probability.FDist.prob_congr` with the two `Decidable` instances as *explicit* arguments.

The instance-implicit form is unusable inside this file: with `open scoped Classical` a goal whose
event came from `midProb` carries `Classical.propDecidable`, while `apply`/`refine`/`exact`
re-synthesize `instDecidableAnd` for a visibly conjunctive event and then fail the defeq check on
two goals that print identically.  Explicit instances are unified from the goal instead. -/
theorem prob_congr' {α : Type*} [Fintype α] (μ : FDist α) (E F : α → Prop)
    (iE : DecidablePred E) (iF : DecidablePred F) (h : ∀ a, E a ↔ F a) :
    @Probability.FDist.prob α _ μ E iE = @Probability.FDist.prob α _ μ F iF := by
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E a
  · rw [if_pos hE, if_pos ((h a).1 hE)]
  · rw [if_neg hE, if_neg (fun hf => hE ((h a).2 hf))]

/-- `Probability.FDist.prob_mono` with the two `Decidable` instances explicit; see `prob_congr'`. -/
theorem prob_mono' {α : Type*} [Fintype α] (μ : FDist α) (E F : α → Prop)
    (iE : DecidablePred E) (iF : DecidablePred F) (h : ∀ a, E a → F a) :
    @Probability.FDist.prob α _ μ E iE ≤ @Probability.FDist.prob α _ μ F iF := by
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  refine NNReal.coe_le_coe.2 (Finset.sum_le_sum fun a _ => ?_)
  by_cases hE : E a
  · rw [if_pos hE, if_pos (h a hE)]
  · rw [if_neg hE]; split <;> simp

/-- `prob_eq_zero_of_forall_not` with the `Decidable` instance explicit; see `prob_congr'`. -/
theorem prob_eq_zero' {α : Type*} [Fintype α] (μ : FDist α) (E : α → Prop)
    (iE : DecidablePred E) (h : ∀ a, ¬ E a) : @Probability.FDist.prob α _ μ E iE = 0 := by
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [Finset.sum_eq_zero fun a _ => if_neg (h a)]
  simp

/-- A constant event has probability `0` or `1`. -/
theorem prob_const {α : Type*} [Fintype α] (μ : FDist α) (c : Prop) [Decidable c] :
    μ.prob (fun _ => c) = if c then 1 else 0 := by
  classical
  by_cases h : c
  · rw [if_pos h, Probability.FDist.prob_congr _ (fun _ => iff_of_true h trivial)]
    exact FDist.prob_true μ
  · rw [if_neg h]
    exact FourToOne.Middle.prob_eq_zero_of_forall_not _ _ (fun _ => h)

/-- `prob_const` with the `Decidable` instance explicit and the constancy as a hypothesis; see
`prob_congr'`. -/
theorem prob_const' {α : Type*} [Fintype α] (μ : FDist α) (E : α → Prop) (iE : DecidablePred E)
    (c : Prop) [Decidable c] (h : ∀ a, E a ↔ c) :
    @Probability.FDist.prob α _ μ E iE = if c then 1 else 0 := by
  classical
  by_cases hc : c
  · rw [if_pos hc, prob_congr' μ E (fun _ => True) iE (fun _ => instDecidableTrue)
      fun a => iff_of_true ((h a).2 hc) trivial]
    exact FDist.prob_true μ
  · rw [if_neg hc]
    exact prob_eq_zero' μ E iE fun a ha => hc ((h a).1 ha)

/-- A null event has probability zero whichever `Decidable` instance either side carries. -/
theorem prob_eq_zero_of_probNNReal_eq_zero {α : Type*} [Fintype α] (μ : FDist α) (E : α → Prop)
    (i₁ i₂ : DecidablePred E) (h : @Probability.FDist.probNNReal α _ μ E i₂ = 0) :
    @Probability.FDist.prob α _ μ E i₁ = 0 := by
  unfold Probability.FDist.prob
  rw [Subsingleton.elim i₁ i₂, h]
  simp

/-- `μ.prob E` as a sum of point masses against the indicator of `E`, with the `Decidable`
instance explicit; see `prob_congr'`. -/
theorem prob_eq_sum_mul_ite {α : Type*} [Fintype α] (μ : FDist α) (E : α → Prop)
    (iE : DecidablePred E) :
    @Probability.FDist.prob α _ μ E iE = ∑ a, (μ.p a : ℝ) * (if E a then (1 : ℝ) else 0) := by
  classical
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : E a <;> simp [h]

/-! ## §5.3.1, Lemma 5.15: preparing for Grassmann decoding -/

section Lemma515

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Generic inputs to Steps 1-3 of Lemma 5.15

Four facts with no Grassmann content: Jensen for the square (the Cauchy-Schwarz step of Step 3),
the law of total probability for `midCond`, the total-variation transfer of an expectation, and
the fact that the uniform law on ordered pairs of a `Finset` is the square of the uniform law. -/

section Lemma515Generic

/-- **Jensen's inequality for the square**, in weighted form: a convex combination of reals has
square at most the corresponding combination of squares.  This is the "Cauchy-Schwarz" step of
Step 3 of the proof of Lemma 5.15. -/
theorem sq_sum_le_sum_sq_of_weights {γ : Type*} [Fintype γ] (p v : γ → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hsum : ∑ g, p g = 1) :
    (∑ g, p g * v g) ^ 2 ≤ ∑ g, p g * v g ^ 2 := by
  set m : ℝ := ∑ g, p g * v g with hm
  have hnn : (0 : ℝ) ≤ ∑ g, p g * (v g - m) ^ 2 :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hp g) (sq_nonneg _)
  have hexp : ∑ g, p g * (v g - m) ^ 2
      = ∑ g, (p g * v g ^ 2 - 2 * m * (p g * v g) + m ^ 2 * p g) :=
    Finset.sum_congr rfl fun g _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hm, hsum, mul_one] at hexp
  nlinarith [hnn, hexp]

/-- Moving the expectation of a `[0,1]`-valued function from one distribution to another costs one
total-variation distance.  Step 3 of the proof of Lemma 5.15 uses this to replace the conditional
law of `U'` by the uniform law on `Gr(𝔽₂^E, ℓ₂+1)`. -/
theorem sum_mul_le_sum_mul_add_tv {γ : Type*} [Fintype γ] (μ ν : FDist γ) (f : γ → ℝ)
    (hf0 : ∀ g, 0 ≤ f g) (hf1 : ∀ g, f g ≤ 1) :
    ∑ g, (μ.p g : ℝ) * f g ≤ (∑ g, (ν.p g : ℝ) * f g) + FDist.tv μ ν := by
  have hzero : ∑ g, ((μ.p g : ℝ) - (ν.p g : ℝ)) = 0 := μ.sum_real_sub_eq_zero ν
  have hstep : ∑ g, ((μ.p g : ℝ) - (ν.p g : ℝ)) * f g
      ≤ ∑ g, (|(μ.p g : ℝ) - (ν.p g : ℝ)| + ((μ.p g : ℝ) - (ν.p g : ℝ))) / 2 := by
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases h : (0 : ℝ) ≤ (μ.p g : ℝ) - (ν.p g : ℝ)
    · rw [abs_of_nonneg h]; nlinarith [hf1 g, hf0 g]
    · rw [not_le] at h
      rw [abs_of_neg h]; nlinarith [hf0 g, hf1 g]
  have hleft : ∑ g, ((μ.p g : ℝ) - (ν.p g : ℝ)) * f g
      = (∑ g, (μ.p g : ℝ) * f g) - ∑ g, (ν.p g : ℝ) * f g := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hright : ∑ g, (|(μ.p g : ℝ) - (ν.p g : ℝ)| + ((μ.p g : ℝ) - (ν.p g : ℝ))) / 2
      = FDist.tv μ ν := by
    have h1 : ∑ g, (|(μ.p g : ℝ) - (ν.p g : ℝ)| + ((μ.p g : ℝ) - (ν.p g : ℝ))) / 2
        = ((∑ g, |(μ.p g : ℝ) - (ν.p g : ℝ)|) + ∑ g, ((μ.p g : ℝ) - (ν.p g : ℝ))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h1, hzero, FDist.tv]
    ring
  linarith [hstep, hleft, hright]

/-- The uniform law on ordered pairs drawn from `s` is the product law: an event asking both
coordinates to satisfy `Q` has probability `ℙ_s[Q]²`.  This is Equation (5.1) of TR26-179 once the
posterior law of `U` has been identified. -/
theorem finsetProb_product_and {α : Type*} (s : Finset α) (Q : α → Prop) :
    finsetProb (s ×ˢ s) (fun p => Q p.1 ∧ Q p.2) = finsetProb s Q ^ 2 := by
  classical
  have hfilter : (s ×ˢ s).filter (fun p => Q p.1 ∧ Q p.2) = (s.filter Q) ×ˢ (s.filter Q) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, hfilter, Finset.card_product,
    Finset.card_product]
  push_cast
  ring

/-- `A / N ≤ B / N + c` from `A ≤ B + N c`, valid also at `N = 0`. -/
theorem div_le_div_add_of_le {A B N c : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c)
    (h : A ≤ B + N * c) : A / N ≤ B / N + c := by
  rcases eq_or_lt_of_le hN with hz | hpos
  · rw [← hz, div_zero, div_zero]
    linarith
  · have hne : N ≠ 0 := ne_of_gt hpos
    have hrw : B / N + c = (B + N * c) / N := by field_simp
    rw [hrw]
    exact div_le_div_of_nonneg_right h hN

/-- The uniform probability as an average of indicators. -/
theorem finsetProb_eq_sum_ite {α : Type*} (s : Finset α) (Q : α → Prop) :
    finsetProb s Q = (∑ x ∈ s, if Q x then (1 : ℝ) else 0) / (s.card : ℝ) := by
  classical
  rw [finsetProb_eq_card_div]
  congr 1
  rw [Finset.card_filter]
  push_cast
  rfl

end Lemma515Generic

/-! ### Conditioning `𝒟_mid` along the fibres of an observable

Steps 1 and 3 of the proof of Lemma 5.15 both split a conditional probability along the fibres of
one of the components of the sample (`U'` in Step 3, `E'` in Step 2), so the law of total
probability for `midCond` is used twice.  A null condition gives `0` (Notation 5.12), which is
exactly what makes the two statements below unconditional. -/

section Lemma515Fibre

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- A null condition makes every conditional probability `0`. -/
theorem midCond_eq_zero_of_midProb_eq_zero {Tgt Ev : MidSample H k q₁ q₂ → Prop}
    (h : midProb H k ℓ₂ q₁ q₂ β hβ Ev = 0) : midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev = 0 := by
  classical
  unfold midCond
  split
  · rfl
  · rename_i hne
    exact absurd (by unfold midProb Probability.FDist.prob at h; exact_mod_cast h) hne

/-- A conditional probability is `1` when the target holds throughout a non-null condition. -/
theorem midCond_eq_one_of_forall {Tgt Ev : MidSample H k q₁ q₂ → Prop}
    (h : ∀ w, Ev w → Tgt w) (hpos : midProb H k ℓ₂ q₁ q₂ β hβ Ev ≠ 0) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev = 1 := by
  have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) Tgt Ev
  have hev : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w)
      = midProb H k ℓ₂ q₁ q₂ β hβ Ev :=
    midProb_congr fun w => ⟨fun hw => hw.1, fun hw => ⟨hw, h w hw⟩⟩
  rw [hev] at hmul
  exact mul_right_cancel₀ hpos (by rw [hmul, one_mul])

/-- Splitting the mass of an event along the fibres of an observable. -/
theorem midProb_eq_sum_fibres {γ : Type*} [Fintype γ]
    (Ev : MidSample H k q₁ q₂ → Prop) (key : MidSample H k q₁ q₂ → γ) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev
      = ∑ g : γ, midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ key w = g) := by
  classical
  unfold midProb
  rw [FourToOne.Middle.prob_eq_sum_fibers _ _ key]
  exact Finset.sum_congr rfl fun g _ => prob_dec_irrel _ _ _ _

/-- A fibre of positive conditional weight is itself non-null. -/
theorem midProb_fibre_ne_zero {γ : Type*} [Fintype γ]
    {Ev : MidSample H k q₁ q₂ → Prop} {key : MidSample H k q₁ q₂ → γ} {g : γ}
    (h : midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev ≠ 0) :
    midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ key w = g) ≠ 0 := by
  intro hz
  have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) (fun w => key w = g) Ev
  rw [hz] at hmul
  rcases mul_eq_zero.1 hmul with hc | hp
  · exact h hc
  · exact h (midCond_eq_zero_of_midProb_eq_zero hp)

/-- The fibre weights of a non-null condition sum to one. -/
theorem sum_midCond_fibres_eq_one {γ : Type*} [Fintype γ]
    (Ev : MidSample H k q₁ q₂ → Prop) (key : MidSample H k q₁ q₂ → γ)
    (hpos : midProb H k ℓ₂ q₁ q₂ β hβ Ev ≠ 0) :
    ∑ g : γ, midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev = 1 := by
  have hsum : (∑ g : γ, midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev)
      * midProb H k ℓ₂ q₁ q₂ β hβ Ev = midProb H k ℓ₂ q₁ q₂ β hβ Ev := by
    rw [Finset.sum_mul,
      Finset.sum_congr rfl fun g _ => midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ)
        (fun w => key w = g) Ev,
      ← midProb_eq_sum_fibres Ev key]
  exact mul_right_cancel₀ hpos (by rw [hsum, one_mul])

/-- **The law of total probability for `midCond`.** -/
theorem midCond_eq_sum_fibre_mul {γ : Type*} [Fintype γ]
    (Tgt Ev : MidSample H k q₁ q₂ → Prop) (key : MidSample H k q₁ q₂ → γ) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev
      = ∑ g : γ, midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev
          * midCond H k ℓ₂ q₁ q₂ β hβ Tgt (fun w => Ev w ∧ key w = g) := by
  classical
  by_cases hz : midProb H k ℓ₂ q₁ q₂ β hβ Ev = 0
  · rw [midCond_eq_zero_of_midProb_eq_zero hz]
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    rw [midCond_eq_zero_of_midProb_eq_zero hz, zero_mul]
  · refine mul_right_cancel₀ hz ?_
    rw [midCond_mul_prob, Finset.sum_mul]
    have hterm : ∀ g : γ, (midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev
          * midCond H k ℓ₂ q₁ q₂ β hβ Tgt (fun w => Ev w ∧ key w = g))
          * midProb H k ℓ₂ q₁ q₂ β hβ Ev
        = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Ev w ∧ key w = g) ∧ Tgt w) := by
      intro g
      have h1 := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) (fun w => key w = g) Ev
      have h2 := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) Tgt
        (fun w => Ev w ∧ key w = g)
      calc (midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev
            * midCond H k ℓ₂ q₁ q₂ β hβ Tgt (fun w => Ev w ∧ key w = g))
            * midProb H k ℓ₂ q₁ q₂ β hβ Ev
          = midCond H k ℓ₂ q₁ q₂ β hβ Tgt (fun w => Ev w ∧ key w = g)
              * (midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev
                * midProb H k ℓ₂ q₁ q₂ β hβ Ev) := by ring
        _ = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Ev w ∧ key w = g) ∧ Tgt w) := by
            rw [h1, h2]
    rw [Finset.sum_congr rfl fun g _ => hterm g]
    rw [midProb_eq_sum_fibres (fun w => Ev w ∧ Tgt w) key]
    exact Finset.sum_congr rfl fun g _ =>
      midProb_congr fun w => ⟨fun hw => ⟨⟨hw.1.1, hw.2⟩, hw.1.2⟩,
        fun hw => ⟨⟨hw.1.1, hw.2⟩, hw.1.2⟩⟩

/-- **The Cauchy-Schwarz step**: the square of a conditional probability is at most the fibre
average of the squares. -/
theorem midCond_sq_le_sum_fibre_sq {γ : Type*} [Fintype γ]
    (Tgt Ev : MidSample H k q₁ q₂ → Prop) (key : MidSample H k q₁ q₂ → γ) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev ^ 2
      ≤ ∑ g : γ, midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev
          * midCond H k ℓ₂ q₁ q₂ β hβ Tgt (fun w => Ev w ∧ key w = g) ^ 2 := by
  by_cases hz : midProb H k ℓ₂ q₁ q₂ β hβ Ev = 0
  · rw [midCond_eq_zero_of_midProb_eq_zero hz]
    simpa using Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) =>
      mul_nonneg (midCond_nonneg (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) _ _) (sq_nonneg _)
  · rw [midCond_eq_sum_fibre_mul Tgt Ev key]
    exact sq_sum_le_sum_sq_of_weights _ _
      (fun g => midCond_nonneg (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) _ _)
      (sum_midCond_fibres_eq_one Ev key hz)

/-- **The fibre average of an indicator is a conditional probability**, in the inequality form
Step 2 of the proof of Lemma 5.15 uses. -/
theorem sum_fibre_ite_le_midCond {γ : Type*} [Fintype γ]
    (Ev : MidSample H k q₁ q₂ → Prop) (key : MidSample H k q₁ q₂ → γ) (R : γ → Prop) :
    ∑ g : γ, midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev * (if R g then (1 : ℝ) else 0)
      ≤ midCond H k ℓ₂ q₁ q₂ β hβ (fun w => R (key w)) Ev := by
  classical
  rw [midCond_eq_sum_fibre_mul (fun w => R (key w)) Ev key]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hp : midCond H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) Ev = 0
  · rw [hp, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (midCond_nonneg _ _)
    by_cases hR : R g
    · rw [if_pos hR]
      exact le_of_eq (midCond_eq_one_of_forall
        (fun w hw => by rw [hw.2]; exact hR) (midProb_fibre_ne_zero hp)).symm
    · rw [if_neg hR]
      exact midCond_nonneg _ _

end Lemma515Fibre

/-! ### Two more elementary facts about `midCond` -/

section Lemma515Mono

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- `midCond` is monotone in its target. -/
theorem midCond_mono_target {Tgt Tgt' Ev : MidSample H k q₁ q₂ → Prop}
    (h : ∀ w, Tgt w → Tgt' w) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev ≤ midCond H k ℓ₂ q₁ q₂ β hβ Tgt' Ev := by
  classical
  unfold midCond
  split
  · exact le_refl 0
  · exact Probability.FDist.prob_mono _ h

/-- An impossible target has conditional probability `0`. -/
theorem midCond_eq_zero_of_forall_not {Tgt Ev : MidSample H k q₁ q₂ → Prop}
    (h : ∀ w, ¬ Tgt w) : midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev = 0 := by
  classical
  unfold midCond
  split
  · rfl
  · exact FourToOne.Middle.prob_eq_zero_of_forall_not _ _ h

end Lemma515Mono

/-! ### Counting inputs for the `spanCompletions` posterior

Step 1(a) of the proof of Lemma 5.15 needs the point mass of `(U, U')` at a fixed `(E', A_in)`
to be **constant** over `U ∈ Gr(U', ℓ₂)`.  It factors into two pieces, and each is constant for
its own reason: the law of `U` is the law of the span of `ℓ₂` uniform vectors of `𝔽₂^{E'}`
(Remark 5.3), whose point mass is the completion count of `spanCompletions` — constant on a fixed
dimension by the `GL`-transport of `spanCompletions_eq_of_finrank_eq`; and the conditional law of
`U'` given `U` charges `W` with probability `(2^{dim W} - 2^{dim U})/2^{|E'|}`, which depends on
`U` only through its dimension. -/

section PosteriorAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace of dimension `d` contains exactly `2^d` vectors. -/
theorem card_filter_mem_eq_pow_finrank (U : Submodule (ZMod 2) (F2Vec ι)) :
    (Finset.univ.filter fun x : F2Vec ι => x ∈ U).card = 2 ^ Module.finrank (ZMod 2) ↥U := by
  classical
  have hcard : (Finset.univ.filter fun x : F2Vec ι => x ∈ U).card = Nat.card ↥U := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : Nat.card ↥U = 2 ^ Module.finrank (ZMod 2) ↥U := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥U)
    simpa using h
  rw [hcard, hpow]

/-- The empty tuple spans `⊥`. -/
theorem spanOf_elim0 (A₀ : Fin 0 → F2Vec ι) :
    spanOf A₀ = (⊥ : Submodule (ZMod 2) (F2Vec ι)) := by
  rw [spanOf, Set.range_eq_empty, Submodule.span_empty]

/-- A span of `n` vectors has dimension at most `n`. -/
theorem finrank_spanOf_le {n : ℕ} (A : Fin n → F2Vec ι) :
    Module.finrank (ZMod 2) ↥(spanOf A) ≤ n := by
  have h := finrank_range_le_card (R := ZMod 2) A
  rw [Fintype.card_fin] at h
  exact h

/-- A nonzero completion count forces the target dimension down. -/
theorem finrank_le_of_spanCompletions_ne_zero {n : ℕ} (A₀ : Fin 0 → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) (h : spanCompletions A₀ U₀ n ≠ 0) :
    Module.finrank (ZMod 2) ↥U₀ ≤ n := by
  classical
  obtain ⟨A, hA⟩ := Finset.card_ne_zero.1 h
  have hsp : spanOf A₀ ⊔ spanOf A = U₀ := (Finset.mem_filter.1 hA).2
  rw [spanOf_elim0, bot_sup_eq] at hsp
  rw [← hsp]
  exact finrank_spanOf_le A

/-- **The law of the span of `n` uniform vectors of `𝔽₂^S`.**  This is Remark 5.3's picture of the
law of `U`: its point mass at `U₀` is the completion count, and in particular it depends on `U₀`
only through `dim U₀` (and the constraint `U₀ ⊆ 𝔽₂^S`). -/
theorem prob_iid_spanOf_eq (S : Finset ι) (n : ℕ) (A₀ : Fin 0 → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) :
    (Probability.FDist.iid (uniformCoord S) n).prob (fun A : Fin n → F2Vec ι => spanOf A = U₀)
      = (if U₀ ≤ coordSubspace S then (1 : ℝ) else 0)
        * ((((2 : ℝ) ^ S.card)⁻¹) ^ n * (spanCompletions A₀ U₀ n : ℝ)) := by
  classical
  have hA₀ : ∀ t : Fin 0, SupportedIn S (A₀ t) := fun t => t.elim0
  have h := iid_uniformCoord_probNNReal_span (n := n) S A₀ U₀ hA₀
  have hiff : ∀ A : Fin n → F2Vec ι, (spanOf A₀ ⊔ spanOf A = U₀) ↔ (spanOf A = U₀) := by
    intro A
    rw [spanOf_elim0, bot_sup_eq]
  have h2 : (Probability.FDist.iid (uniformCoord S) n).probNNReal
      (fun A : Fin n → F2Vec ι => spanOf A = U₀)
      = (if U₀ ≤ coordSubspace S then 1 else 0)
        * ((((2 : NNReal) ^ S.card)⁻¹) ^ n * (spanCompletions A₀ U₀ n : NNReal)) := by
    rw [← h]
    exact Probability.FDist.probNNReal_congr _ fun A => (hiff A).symm
  unfold Probability.FDist.prob
  rw [h2]
  by_cases hU : U₀ ≤ coordSubspace S
  · rw [if_pos hU, if_pos hU]
    push_cast
    ring
  · rw [if_neg hU, if_neg hU]
    simp

/-- **The conditional law of `U'` given `U`.**  For `U₀ ≤ W ≤ 𝔽₂^S` with `dim W = dim U₀ + 1`, a
uniform vector `x` of `𝔽₂^S` satisfies `U₀ + ⟨x⟩ = W` with probability
`(2^{dim W} - 2^{dim U₀})/2^{|S|}`, a quantity depending on `U₀` only through its dimension. -/
theorem prob_uniformCoord_adjoin (S : Finset ι) (U₀ W : Submodule (ZMod 2) (F2Vec ι))
    (hUW : U₀ ≤ W) (hWS : W ≤ coordSubspace S)
    (hrk : Module.finrank (ZMod 2) ↥W = Module.finrank (ZMod 2) ↥U₀ + 1) :
    (uniformCoord S).prob
        (fun x => U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) = W)
      = ((2 : ℝ) ^ Module.finrank (ZMod 2) ↥W - 2 ^ Module.finrank (ZMod 2) ↥U₀)
        / 2 ^ S.card := by
  classical
  have hiff : ∀ x : F2Vec ι,
      (U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) = W) ↔ (x ∈ W ∧ x ∉ U₀) := by
    intro x
    constructor
    · intro h
      have hxW : x ∈ W := by
        rw [← h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      refine ⟨hxW, fun hxU => ?_⟩
      have hle : Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) ≤ U₀ :=
        Submodule.span_le.2 (by simpa using hxU)
      rw [sup_eq_left.2 hle] at h
      rw [← h] at hrk
      omega
    · rintro ⟨hxW, hxU⟩
      refine Submodule.eq_of_le_of_finrank_eq
        (sup_le hUW (Submodule.span_le.2 (by simpa using hxW))) ?_
      rw [finrank_sup_span_singleton U₀ hxU, hrk]
  have hmass : (uniformCoord S).probNNReal
      (fun x => U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) = W)
      = ((Finset.univ.filter fun x : F2Vec ι => x ∈ W ∧ x ∉ U₀).card : NNReal)
        * ((2 : NNReal) ^ S.card)⁻¹ := by
    unfold Probability.FDist.probNNReal
    rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) =>
      show (if (U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec ι)) = W) then
          (uniformCoord S).p x else 0)
        = (if (x ∈ W ∧ x ∉ U₀) then ((2 : NNReal) ^ S.card)⁻¹ else 0) from by
      rw [uniformCoord_apply]
      by_cases h : x ∈ W ∧ x ∉ U₀
      · rw [if_pos ((hiff x).2 h), if_pos h, if_pos (supportedIn_iff.2 (hWS h.1))]
      · rw [if_neg (fun hc => h ((hiff x).1 hc)), if_neg h])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.univ.filter fun x : F2Vec ι => x ∈ U₀)
      ⊆ (Finset.univ.filter fun x : F2Vec ι => x ∈ W) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hUW hx
  have hsdiff : (Finset.univ.filter fun x : F2Vec ι => x ∈ W ∧ x ∉ U₀)
      = (Finset.univ.filter fun x : F2Vec ι => x ∈ W)
        \ (Finset.univ.filter fun x : F2Vec ι => x ∈ U₀) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hple : 2 ^ Module.finrank (ZMod 2) ↥U₀ ≤ 2 ^ Module.finrank (ZMod 2) ↥W :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcount : (Finset.univ.filter fun x : F2Vec ι => x ∈ W ∧ x ∉ U₀).card
      + 2 ^ Module.finrank (ZMod 2) ↥U₀ = 2 ^ Module.finrank (ZMod 2) ↥W := by
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_filter_mem_eq_pow_finrank,
      card_filter_mem_eq_pow_finrank]
    omega
  have hcountR : ((Finset.univ.filter fun x : F2Vec ι => x ∈ W ∧ x ∉ U₀).card : ℝ)
      = (2 : ℝ) ^ Module.finrank (ZMod 2) ↥W - 2 ^ Module.finrank (ZMod 2) ↥U₀ := by
    have h2 : ((Finset.univ.filter fun x : F2Vec ι => x ∈ W ∧ x ∉ U₀).card : ℝ)
        + (2 : ℝ) ^ Module.finrank (ZMod 2) ↥U₀
        = (2 : ℝ) ^ Module.finrank (ZMod 2) ↥W := by exact_mod_cast hcount
    linarith
  unfold Probability.FDist.prob
  rw [hmass]
  push_cast
  rw [hcountR, div_eq_mul_inv]

/-- A nonzero probability exhibits a charged point of the event. -/
theorem exists_of_prob_ne_zero {α : Type*} [Fintype α] (μ : FDist α) (P : α → Prop)
    (iP : DecidablePred P) (h : @Probability.FDist.prob _ _ μ P iP ≠ 0) : ∃ x, μ.p x ≠ 0 ∧ P x := by
  by_contra hc
  push_neg at hc
  refine h ?_
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
    show (if P x then μ.p x else 0) = 0 from by
      by_cases hP : P x
      · rw [if_pos hP]
        by_contra hp
        exact hp (hc x hp hP).elim
      · rw [if_neg hP]]
  simp

/-- A weight supported on `s` and constant there sums to `κ` times `|s|`. -/
theorem sum_eq_const_mul_card' {γ : Type*} [Fintype γ] (s : Finset γ) (Fw : γ → ℝ) (κ : ℝ)
    (hzero : ∀ g, g ∉ s → Fw g = 0) (hconst : ∀ g ∈ s, Fw g = κ) :
    ∑ g : γ, Fw g = κ * (s.card : ℝ) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun g _ hg => hzero g hg),
    Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A weight supported on `s` and constant there sums to `κ` times a cardinality. -/
theorem sum_eq_const_mul_card {γ : Type*} [Fintype γ] (s : Finset γ) (Fw : γ → ℝ) (κ : ℝ)
    (hzero : ∀ g, g ∉ s → Fw g = 0) (hconst : ∀ g ∈ s, Fw g = κ) (Tgt : γ → Prop) :
    ∑ g : γ, (if Tgt g then Fw g else 0) = κ * ((s.filter Tgt).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have h1 : ∑ g ∈ Finset.univ.filter Tgt, Fw g = ∑ g ∈ s.filter Tgt, Fw g := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg.2
    · intro g hg hng
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine hzero g fun hs => hng (Finset.mem_filter.2 ⟨hs, hg⟩)
  rw [h1, Finset.sum_congr rfl (fun g hg => hconst g (Finset.mem_filter.1 hg).1),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The probability of a product event under an independent pair, with all three `Decidable`
instances explicit (see `prob_congr'`: the combined event is the one the call site writes, and its
instance must be taken from the goal rather than re-synthesized). -/
theorem prob_prod_and {α γ : Type*} [Fintype α] [Fintype γ] (μ : FDist α) (ν : FDist γ)
    (P : α → Prop) (Q : γ → Prop) (R : α × γ → Prop)
    (iP : DecidablePred P) (iQ : DecidablePred Q) (iR : DecidablePred R)
    (h : ∀ z, R z ↔ (P z.1 ∧ Q z.2)) :
    @Probability.FDist.prob _ _ (μ.prod ν) R iR
      = @Probability.FDist.prob _ _ μ P iP * @Probability.FDist.prob _ _ ν Q iQ := by
  classical
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [← NNReal.coe_mul]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [FDist.prod_apply]
  by_cases hP : P x <;> by_cases hQ : Q y <;> simp [hP, hQ, h (x, y)]

set_option maxHeartbeats 1000000 in
/-- **The `(E', A_in, U)`-point mass of `𝒥_mid`.**  Through Remark 5.3 it factors as a weight
depending only on `(E', A_in)` times the completion count of `U`. -/
theorem midJoint_prob_fix_span (E : Tripled ι) (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (hq : q₂ ≤ ℓ) (S : Finset ι) (a : Fin q₁ → F2Vec ι) (A₀ : Fin 0 → F2Vec ι)
    (U₀ : Submodule (ZMod 2) (F2Vec ι)) :
    (midJoint E q₁ q₂ β hβ ℓ).prob (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
      = (((thin β hβ E).p S : ℝ)
          * (Probability.FDist.iid (uniformCoord S) q₁).prob (fun A₁ : Fin q₁ → F2Vec ι => A₁ = a))
        * ((if U₀ ≤ coordSubspace S then (1 : ℝ) else 0)
            * ((((2 : ℝ) ^ S.card)⁻¹) ^ ℓ * (spanCompletions A₀ U₀ ℓ : ℝ))) := by
  classical
  have hmar : (midMarginal E q₁ β hβ ℓ).prob
      (fun t => (t.2.1 = a ∧ t.1 = S) ∧ t.2.2 = U₀)
      = (midJoint E q₁ q₂ β hβ ℓ).prob (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀) := by
    rw [← midJoint_map_dropMid E q₁ q₂ ℓ β hβ hq, Probability.FDist.prob_map_preimage]
  rw [← hmar, midMarginal, Probability.FDist.prob_bind, Finset.sum_eq_single S]
  · have hstep : (((Probability.FDist.iid (uniformCoord S) q₁).prod (Probability.FDist.iid (uniformCoord S) ℓ)).map
          (fun A => (S, A.1, spanOf A.2))).prob
          (fun t => (t.2.1 = a ∧ t.1 = S) ∧ t.2.2 = U₀)
        = (Probability.FDist.iid (uniformCoord S) q₁).prob (fun A₁ : Fin q₁ → F2Vec ι => A₁ = a)
          * ((if U₀ ≤ coordSubspace S then (1 : ℝ) else 0)
              * ((((2 : ℝ) ^ S.card)⁻¹) ^ ℓ * (spanCompletions A₀ U₀ ℓ : ℝ))) := by
      rw [Probability.FDist.prob_map_preimage]
      refine Eq.trans (prob_prod_and _ _ (fun A₁ : Fin q₁ → F2Vec ι => A₁ = a)
        (fun A₂ : Fin ℓ → F2Vec ι => spanOf A₂ = U₀) _ inferInstance inferInstance _
        (fun A => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, rfl⟩, h.2⟩⟩)) ?_
      rw [prob_iid_spanOf_eq S ℓ A₀ U₀]
    rw [hstep]
    ring
  · intro S' _ hS'
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_map_preimage]
    exact prob_eq_zero' _ _ _ fun A hA => hS' hA.1.2
  · intro h
    exact absurd (Finset.mem_univ S) h

end PosteriorAux


/-! ### The three probabilistic inputs of Lemma 5.15

Step 1 needs the **posterior** law of `U` given `(E, A_in, E', U')` — not a forward kernel, since
`U'` is built *from* `U` in Definition 5.7; Step 2 needs Proposition 5.5 transported through
Remarks 5.9 and 5.3; Step 3 needs Proposition 5.4, again through Remark 5.9. -/

section Lemma515Bridges

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- **The `(E, E', A_in, A_mid, U')`-marginal mass of `𝒟_mid` at a fixed tripled set.**  An event
that pins `E = E₀` and otherwise reads only `(E', A_in, A_mid, U')` has `𝒟_mid`-mass equal to the
uniform weight of `E₀` times the mass of the corresponding event of `(E', A_in, A_mid, U)` under
`𝒥_mid(E₀, q₁, q₂, β, ℓ₂)` followed by the adjoining kernel of Definition 5.7.

Compared with `midProb_fix_marginal`, the event here also reads `U'`, which depends on the extra
vector `x` of Definition 5.7, so the adjoining kernel remains in the formula. -/
theorem midProb_fix_full (E₀ : EdgeChoice H k)
    (R : Finset (VertexIndex V k) → (Fin q₁ → F2Vec (VertexIndex V k)) →
      (Fin q₂ → F2Vec (VertexIndex V k)) → Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ R w.2.2.2.2.1 w.2.1 w.2.2.1 w.2.2.2.2.2)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * ((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).bind fun z =>
            (uniformCoord z.1).map fun x =>
              (z.1, z.2.1, z.2.2.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x})).prob
            (fun t => R t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  classical
  unfold midProb
  rw [dMid, Probability.FDist.prob_bind, Finset.sum_eq_single E₀]
  · congr 1
    rw [Probability.FDist.prob_bind, Probability.FDist.prob_bind]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [Probability.FDist.prob_map_preimage, Probability.FDist.prob_map_preimage]
    exact prob_congr' _ _ _ _ _ fun x => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro E _ hE
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_bind]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_map_preimage]
    exact prob_eq_zero' _ _ _ fun x hx => hE hx.1
  · intro h
    exact absurd (Finset.mem_univ E₀) h

/-- **The `(E, E', A_in, A_mid, U')`-marginal, through Remark 5.9.**  Adjoining the extra vector of
Definition 5.7 turns `𝒥_mid(E₀, q₁, q₂, β, ℓ₂)` into `𝒥_mid(E₀, q₁, q₂, β, ℓ₂+1)`
(`midJoint_bind_adjoin`), so an event of `(E', A_in, A_mid, U')` at a fixed `E` is an event of
`𝒥_mid(E₀, q₁, q₂, β, ℓ₂+1)`. -/
theorem midProb_fix_adjoin (E₀ : EdgeChoice H k) (hq : q₂ ≤ ℓ₂)
    (R : Finset (VertexIndex V k) → (Fin q₁ → F2Vec (VertexIndex V k)) →
      (Fin q₂ → F2Vec (VertexIndex V k)) → Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ R w.2.2.2.2.1 w.2.1 w.2.2.1 w.2.2.2.2.2)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (midJoint (tripledOf E₀) q₁ q₂ β hβ (ℓ₂ + 1)).prob
            (fun z => R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  rw [midProb_fix_full E₀ R, midJoint_bind_adjoin (tripledOf E₀) q₁ q₂ ℓ₂ β hβ hq]


set_option maxHeartbeats 1000000 in
/-- **The `(E, A_in, E', U', U)`-disintegration of `𝒟_mid`.**  The joint mass at a fixed tuple
factors as the `𝒥_mid`-mass of `(E', A_in, U)` times the chance that the extra vector of
Definition 5.7 completes `U` to `U'`. -/
theorem midProb_fix_pair (E₀ : EdgeChoice H k) (a : Fin q₁ → F2Vec (VertexIndex V k))
    (S : Finset (VertexIndex V k))
    (W U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :
    midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
          ∧ w.2.2.2.1 = U₀)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * ((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
              (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
            * (uniformCoord S).prob
                (fun x => U₀ ⊔ Submodule.span (ZMod 2)
                  ({x} : Set (F2Vec (VertexIndex V k))) = W)) := by
  classical
  unfold midProb
  rw [dMid, Probability.FDist.prob_bind, Finset.sum_eq_single E₀]
  · congr 1
    have hR : (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
          (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
        = ∑ z, ((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).p z : ℝ)
            * (if ((z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀) then (1 : ℝ) else 0) :=
      prob_eq_sum_mul_ite _ _ _
    rw [Probability.FDist.prob_bind, hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hinner : ∀ iP : DecidablePred (fun w : MidSample H k q₁ q₂ =>
          (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S) ∧ w.2.2.2.1 = U₀),
        @Probability.FDist.prob _ _ ((uniformCoord z.1).map (fun x => (E₀, z.2.1, z.2.2.1, z.2.2.2, z.1,
            z.2.2.2 ⊔ Submodule.span (ZMod 2)
              ({x} : Set (F2Vec (VertexIndex V k))))))
          (fun w => (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
            ∧ w.2.2.2.1 = U₀) iP
        = (if ((z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀) then (1 : ℝ) else 0)
          * (uniformCoord S).prob
              (fun x => U₀ ⊔ Submodule.span (ZMod 2)
                ({x} : Set (F2Vec (VertexIndex V k))) = W) := by
      intro iP
      rw [Probability.FDist.prob_map_preimage]
      by_cases hc : ((z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        rw [if_pos ⟨⟨h1, h2⟩, h3⟩, one_mul, h2, h3]
        exact prob_congr' _ _ _ _ _
          (fun x => ⟨fun h => h.1.1.2, fun h => ⟨⟨⟨⟨rfl, h1⟩, h⟩, rfl⟩, rfl⟩⟩)
      · rw [if_neg hc, zero_mul]
        exact prob_eq_zero' _ _ _ fun x hx => hc ⟨⟨hx.1.1.1.2, hx.1.2⟩, hx.2⟩
    rw [hinner]
    ring
  · intro E _ hE
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_bind]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_map_preimage]
    exact prob_eq_zero' _ _ _ fun x hx => hE hx.1.1.1.1
  · intro h
    exact absurd (Finset.mem_univ E₀) h

/-- **Step 1(a) of the proof of Lemma 5.15 of TR26-179, the `spanCompletions` posterior.**
Conditioned on `(E, A_in, U', E')` with `dim U' = ℓ₂ + 1`, the subspace `U` is *uniform* over
`Gr(U', ℓ₂)`.

This is a statement about the posterior, not about a forward kernel: `U' = U + ⟨x⟩` is built from
`U`.  The reason it holds is that the point mass of `𝒟_mid` at `(E, A_in, A_mid, U, E', U')`
factors (`midJoint_apply`) as a weight depending on `(E', A_in, U)` times the completion count
`spanCompletions`, and both factors are constant over `U ∈ Gr(U', ℓ₂)`: the completion count by
the `GL`-transport of `spanCompletions_eq_of_finrank_eq`, and the extra factor
`ℙ_x[U + ⟨x⟩ = U']` because `|U' ∖ U| = 2^{ℓ₂}` for every hyperplane `U` of `U'`.

The hypothesis `hpos` is needed: `midCond` is `0` on a null condition, while the right-hand side
is positive. -/
theorem midCond_subspace_of_fix_pair (E₀ : EdgeChoice H k)
    (a : Fin q₁ → F2Vec (VertexIndex V k)) (S : Finset (VertexIndex V k))
    (W : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (hq : q₂ ≤ ℓ₂)
    (hW : Module.finrank (ZMod 2) ↥W = ℓ₂ + 1)
    (Tgt : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
    (hpos : midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S) ≠ 0) :
    midCond H k ℓ₂ q₁ q₂ β hβ (fun w => Tgt w.2.2.2.1)
        (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
      = finsetProb (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W ℓ₂) Tgt := by
  classical
  set A₀ : Fin 0 → F2Vec (VertexIndex V k) := fun i => i.elim0 with hA₀def
  have hspanA₀ : spanOf A₀ = (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) := spanOf_elim0 A₀
  set u : ℝ := ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ) with hu
  have hupos : 0 < u := by
    have h : (0 : NNReal) < (Probability.FDist.uniform (EdgeChoice H k)).p E₀ := by
      rw [Probability.FDist.uniform_apply]
      positivity
    rw [hu]
    exact_mod_cast h
  -- the fibre weight of `U = U₀`
  set Fw : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → ℝ := fun U₀ =>
    (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
        (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
      * (uniformCoord S).prob
          (fun x => U₀ ⊔ Submodule.span (ZMod 2)
            ({x} : Set (F2Vec (VertexIndex V k))) = W) with hFwdef
  have hFwval : ∀ U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)), Fw U₀
      = (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
          (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀)
        * (uniformCoord S).prob
            (fun x => U₀ ⊔ Submodule.span (ZMod 2)
              ({x} : Set (F2Vec (VertexIndex V k))) = W) := fun U₀ => by rw [hFwdef]
  have hfibpoint : ∀ U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
      midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
            ∧ w.2.2.2.1 = U₀)
        = u * Fw U₀ := fun U₀ => midProb_fix_pair E₀ a S W U₀
  -- the fibre decomposition over `U`
  have hfib : ∀ Tgt' : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop,
      midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
            ∧ Tgt' w.2.2.2.1)
        = u * ∑ U₀, (if Tgt' U₀ then Fw U₀ else 0) := by
    intro Tgt'
    rw [midProb_eq_sum_fibres _ (fun w : MidSample H k q₁ q₂ => w.2.2.2.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U₀ _ => ?_
    by_cases hT : Tgt' U₀
    · rw [if_pos hT, ← hfibpoint U₀]
      exact midProb_congr fun w => ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, by rw [h.2]; exact hT⟩, h.2⟩⟩
    · rw [if_neg hT, mul_zero]
      exact midProb_eq_zero fun w hw => hT (by rw [← hw.2]; exact hw.1.2)
  -- what a charged fibre says about `U₀`
  have hkey : ∀ U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)), Fw U₀ ≠ 0 →
      U₀ ≤ W ∧ U₀ ≤ coordSubspace S ∧ Module.finrank (ZMod 2) ↥U₀ = ℓ₂
        ∧ ∃ x, (uniformCoord S).p x ≠ 0
            ∧ U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec (VertexIndex V k))) = W := by
    intro U₀ hne
    rw [hFwval U₀] at hne
    have hPne : (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
        (fun z => (z.2.1 = a ∧ z.1 = S) ∧ z.2.2.2 = U₀) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hcne : (uniformCoord S).prob
        (fun x => U₀ ⊔ Submodule.span (ZMod 2)
          ({x} : Set (F2Vec (VertexIndex V k))) = W) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hPval := midJoint_prob_fix_span (tripledOf E₀) q₁ q₂ ℓ₂ β hβ hq S a A₀ U₀
    have hUS : U₀ ≤ coordSubspace S := by
      by_contra hc
      exact hPne (by rw [hPval, if_neg hc]; ring)
    have hspne : spanCompletions A₀ U₀ ℓ₂ ≠ 0 := by
      intro h
      refine hPne ?_
      rw [hPval, h]
      simp
    have hle : Module.finrank (ZMod 2) ↥U₀ ≤ ℓ₂ :=
      finrank_le_of_spanCompletions_ne_zero A₀ U₀ hspne
    obtain ⟨x, hx, hxsp⟩ := exists_of_prob_ne_zero _ _ _ hcne
    have hUW : U₀ ≤ W := by
      rw [← hxsp]
      exact le_sup_left
    have hxU : x ∉ U₀ := by
      intro hxU
      have heq : U₀ ⊔ Submodule.span (ZMod 2) ({x} : Set (F2Vec (VertexIndex V k))) = U₀ :=
        sup_eq_left.2 (Submodule.span_le.2 (by simpa using hxU))
      rw [heq] at hxsp
      rw [← hxsp] at hW
      omega
    have hrk : Module.finrank (ZMod 2) ↥U₀ = ℓ₂ := by
      have h := finrank_sup_span_singleton U₀ hxU
      rw [hxsp] at h
      omega
    exact ⟨hUW, hUS, hrk, x, hx, hxsp⟩
  -- the conditioning event is non-null, so some fibre is charged
  have hden0 : midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
      = u * ∑ U₀, Fw U₀ := by
    rw [midProb_eq_sum_fibres _ (fun w : MidSample H k q₁ q₂ => w.2.2.2.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun U₀ _ => hfibpoint U₀
  have hsumne : (∑ U₀, Fw U₀) ≠ 0 := by
    intro h
    exact hpos (by rw [hden0, h, mul_zero])
  obtain ⟨U₁, -, hU₁ne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumne
  obtain ⟨hU₁W, hU₁S, hrk₁, x₁, hx₁, hx₁sp⟩ := hkey U₁ hU₁ne'
  have hWS : W ≤ coordSubspace S := by
    rw [← hx₁sp]
    exact sup_le hU₁S (Submodule.span_le.2 (by
      simpa using mem_coordSubspace_of_uniformCoord_pos hx₁))
  -- `Fw` is supported on `Gr(W, ℓ₂)` and constant there
  have hslice : ∀ U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
      U₀ ∉ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W ℓ₂ → Fw U₀ = 0 := by
    intro U₀ hU₀
    by_contra hc
    obtain ⟨hUW, -, hrk, -⟩ := hkey U₀ hc
    exact hU₀ (mem_sliceFinset.2 ⟨bot_le, hUW, hrk⟩)
  have hU₁mem : U₁ ∈ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W ℓ₂ :=
    mem_sliceFinset.2 ⟨bot_le, hU₁W, hrk₁⟩
  have hconst : ∀ U₀ ∈ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W ℓ₂,
      Fw U₀ = Fw U₁ := by
    intro U₀ hU₀
    obtain ⟨-, hUW, hrk⟩ := mem_sliceFinset.1 hU₀
    rw [hFwval U₀, hFwval U₁,
      midJoint_prob_fix_span (tripledOf E₀) q₁ q₂ ℓ₂ β hβ hq S a A₀ U₀,
      midJoint_prob_fix_span (tripledOf E₀) q₁ q₂ ℓ₂ β hβ hq S a A₀ U₁,
      if_pos (le_trans hUW hWS), if_pos (le_trans hU₁W hWS),
      prob_uniformCoord_adjoin S U₀ W hUW hWS (by rw [hW, hrk]),
      prob_uniformCoord_adjoin S U₁ W hU₁W hWS (by rw [hW, hrk₁]),
      spanCompletions_eq_of_finrank_eq A₀ U₀ U₁ (hspanA₀ ▸ bot_le) (hspanA₀ ▸ bot_le)
        (by rw [hrk, hrk₁]), hrk, hrk₁]
  -- the two masses
  have hsum : ∀ Tgt' : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop,
      (∑ U₀, (if Tgt' U₀ then Fw U₀ else 0))
        = Fw U₁ * (((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W
            ℓ₂).filter Tgt').card : ℝ) := fun Tgt' =>
    sum_eq_const_mul_card _ Fw (Fw U₁) hslice hconst Tgt'
  have hden : midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
      = u * (Fw U₁ * ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
          W ℓ₂).card : ℝ)) := by
    rw [hden0, sum_eq_const_mul_card' _ Fw (Fw U₁) hslice hconst]
  have hnum : midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => (((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
        ∧ Tgt w.2.2.2.1)
      = u * (Fw U₁ * (((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
          W ℓ₂).filter Tgt).card : ℝ)) := by
    rw [hfib Tgt, hsum Tgt]
  -- divide by the mass of the conditioning event
  have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (q₂ := q₂) (β := β) (hβ := hβ)
    (fun w : MidSample H k q₁ q₂ => Tgt w.2.2.2.1)
    (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
  rw [hden, hnum] at hmul
  have hprodne : u * (Fw U₁ * ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
      W ℓ₂).card : ℝ)) ≠ 0 := by
    rw [← hden]
    exact hpos
  have hu0 : u ≠ 0 := ne_of_gt hupos
  have hNne : ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) W ℓ₂).card : ℝ)
      ≠ 0 := by
    intro h
    exact hprodne (by rw [h, mul_zero, mul_zero])
  rw [finsetProb_eq_card_div, eq_div_iff hNne]
  refine mul_right_cancel₀ (mul_ne_zero hu0 hU₁ne') ?_
  linear_combination hmul

/-- **Step 2 of the proof of Lemma 5.15 of TR26-179**: Proposition 5.5 through Remarks 5.9
and 5.3.  Conditioned on `(E, A_in, U')`, a set of at most two vertices of `E` fails to survive
the thinning with probability at most `4^{q₁+ℓ₂+2} β`.

The exponent is `q₁ + (ℓ₂+1) + 1`: Remark 5.9 turns the law of `(E, E', A_in, A_mid, U')` under
`𝒟_mid` into the law of `(E, E', A_in, A_mid, U)` under `𝒥_mid(E, q₁, q₂, β, ℓ₂+1)`, Remark 5.3
drops `q₂` to `0`, and Proposition 5.5 (`prob_subset_cond_midJoint_ge`) is then applied at
`ℓ = ℓ₂ + 1`.

No non-degeneracy hypothesis is needed: on a null condition the left-hand side is `0`. -/
theorem midCond_not_subset_le (E₀ : EdgeChoice H k)
    (a : Fin q₁ → F2Vec (VertexIndex V k))
    (W : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (hq : q₂ ≤ ℓ₂) (hβ1 : β < 1)
    (T : Finset (VertexIndex V k)) (hT : T ⊆ (tripledOf E₀).carrier) (hcard : T.card ≤ 2) :
    midCond H k ℓ₂ q₁ q₂ β hβ (fun w => ¬ (T ⊆ w.2.2.2.2.1))
        (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W)
      ≤ 4 ^ (q₁ + ℓ₂ + 2) * (β : ℝ) := by
  classical
  set u : ℝ := ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ) with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set ν := midJoint (tripledOf E₀) q₁ q₂ β hβ (ℓ₂ + 1) with hν
  set μ₀ := midJoint (tripledOf E₀) q₁ 0 β hβ (ℓ₂ + 1) with hμ
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
  have hc0 : (0 : ℝ) ≤ 4 ^ (q₁ + ℓ₂ + 2) * (β : ℝ) := by positivity
  -- the two `𝒟_mid`-masses, through Remark 5.9
  have hden : midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W)
      = u * ν.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) := by
    rw [midProb_congr (Ev' := fun w => w.1 = E₀ ∧ (w.2.1 = a ∧ w.2.2.2.2.2 = W))
      (fun w => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩)]
    refine Eq.trans (midProb_fix_adjoin E₀ hq (fun _ a' _ W' => a' = a ∧ W' = W)) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  have hnum : midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => ((w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) ∧ ¬ (T ⊆ w.2.2.2.2.1))
      = u * ν.prob (fun z => (z.2.1 = a ∧ z.2.2.2 = W) ∧ ¬ (T ⊆ z.1)) := by
    rw [midProb_congr (Ev' := fun w =>
        w.1 = E₀ ∧ ((w.2.1 = a ∧ w.2.2.2.2.2 = W) ∧ ¬ (T ⊆ w.2.2.2.2.1)))
      (fun w => ⟨fun h => ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.2⟩,
        fun h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩⟩)]
    refine Eq.trans (midProb_fix_adjoin E₀ hq
      (fun S' a' _ W' => (a' = a ∧ W' = W) ∧ ¬ (T ⊆ S'))) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  -- Remark 5.3: the law of `(E', A_in, U)` does not depend on `q₂`
  have hdrop : ∀ (Q : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
        × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
      (P₁ : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
        × (Fin q₂ → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
      (i₁ : DecidablePred P₁)
      (P₂ : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
        × (Fin 0 → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
      (i₂ : DecidablePred P₂),
      (∀ z, P₁ z ↔ Q (z.1, z.2.1, z.2.2.2)) → (∀ z, P₂ z ↔ Q (z.1, z.2.1, z.2.2.2)) →
      @Probability.FDist.prob _ _ ν P₁ i₁ = @Probability.FDist.prob _ _ μ₀ P₂ i₂ := by
    intro Q P₁ i₁ P₂ i₂ h₁ h₂
    have h := midJoint_map_dropMid_indep_q₂ (tripledOf E₀) q₁ q₂ 0 (ℓ₂ + 1) β hβ
      (by omega) (by omega)
    have hb : (ν.map (fun z => (z.1, z.2.1, z.2.2.2))).prob Q
        = (μ₀.map (fun z => (z.1, z.2.1, z.2.2.2))).prob Q := by rw [hν, hμ, h]
    rw [Probability.FDist.prob_map_preimage, Probability.FDist.prob_map_preimage] at hb
    have e1 : @Probability.FDist.prob _ _ ν P₁ i₁ = ν.prob (fun z => Q (z.1, z.2.1, z.2.2.2)) :=
      prob_congr' ν P₁ _ i₁ _ h₁
    have e2 : @Probability.FDist.prob _ _ μ₀ P₂ i₂ = μ₀.prob (fun z => Q (z.1, z.2.1, z.2.2.2)) :=
      prob_congr' μ₀ P₂ _ i₂ _ h₂
    rw [e1, e2]
    exact hb
  have hd1 : ν.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W)
      = μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) :=
    hdrop (fun t => t.2.1 = a ∧ t.2.2 = W) _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hd2 : ν.prob (fun z => (z.2.1 = a ∧ z.2.2.2 = W) ∧ ¬ (T ⊆ z.1))
      = μ₀.prob (fun z => (z.2.1 = a ∧ z.2.2.2 = W) ∧ ¬ (T ⊆ z.1)) :=
    hdrop (fun t => (t.2.1 = a ∧ t.2.2 = W) ∧ ¬ (T ⊆ t.1)) _ _ _ _
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  -- Proposition 5.5 at `ℓ = ℓ₂ + 1`, in denominator-free form
  have hinter : (1 - 4 ^ (q₁ + (ℓ₂ + 1) + 1) * (β : ℝ))
        * μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W)
      ≤ μ₀.prob (fun z => (z.2.1 = a ∧ z.2.2.2 = W) ∧ T ⊆ z.1) :=
    prob_inter_ge_of_cond_ge μ₀ (fun z => z.2.1 = a ∧ z.2.2.2 = W) (fun z => T ⊆ z.1)
      (fun hpos => prob_subset_cond_midJoint_ge (tripledOf E₀) q₁ (ℓ₂ + 1) β hβ hβ1 a W hpos
        T hT hcard)
  have hexp : q₁ + (ℓ₂ + 1) + 1 = q₁ + ℓ₂ + 2 := by omega
  rw [hexp] at hinter
  have hsplit := prob_and_add_prob_and_not μ₀ (fun z => z.2.1 = a ∧ z.2.2.2 = W)
    (fun z => T ⊆ z.1)
  have hnotle : μ₀.prob (fun z => (z.2.1 = a ∧ z.2.2.2 = W) ∧ ¬ (T ⊆ z.1))
      ≤ 4 ^ (q₁ + ℓ₂ + 2) * (β : ℝ) * μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) := by
    nlinarith [hinter, hsplit]
  -- divide by the mass of the conditioning event
  by_cases hz : midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) = 0
  · rw [midCond_eq_zero_of_midProb_eq_zero hz]
    exact hc0
  · have hdenpos : 0 < midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W) :=
      lt_of_le_of_ne (midProb_nonneg _) (Ne.symm hz)
    have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (q₂ := q₂) (β := β) (hβ := hβ)
      (fun w : MidSample H k q₁ q₂ => ¬ (T ⊆ w.2.2.2.2.1))
      (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W)
    rw [hnum, hden, hd1, hd2] at hmul
    rw [hden, hd1] at hdenpos
    refine le_of_mul_le_mul_right ?_ hdenpos
    rw [hmul]
    nlinarith [hnotle, hu0, Probability.FDist.prob_nonneg μ₀ (fun z => z.2.1 = a ∧ z.2.2.2 = W)]

/-- **Step 3 of the proof of Lemma 5.15 of TR26-179**: Proposition 5.4 through Remark 5.9.
Conditioned on `(E, A_in)`, the law of `U'` is close to uniform over `Gr(𝔽₂^E, ℓ₂+1)`, so the
expectation of any `[0,1]`-valued statistic of `U'` is bounded by its uniform average plus the
Proposition 5.4 error.

Remark 5.9 (`dMid_map_adjoin`) identifies the law of `(E, E', A_in, A_mid, U')` under `𝒟_mid` with
the law of `(E, E', A_in, A_mid, U)` under `𝒥_mid(E, q₁, q₂, β, ℓ₂+1)`; Remark 5.3
(`midJoint_map_dropMid_indep_q₂`) drops `q₂` to `0`, so that Proposition 5.4
(`tv_midCond_subspace_le` at `q₂ = 0`, where `span(A_mid) = ⊥` and `grContaining S ℓ ⊥` is
`grAmbient S ℓ`) conditions on `A_in` alone.

No non-degeneracy hypothesis is needed: on a null condition the left-hand side is `0`. -/
theorem sum_midCond_uPrime_mul_le (E₀ : EdgeChoice H k)
    (a : Fin q₁ → F2Vec (VertexIndex V k)) (hq : q₂ ≤ ℓ₂) (hβ1 : β < 1)
    (hcard : ℓ₂ + 1 ≤ (tripledOf E₀).carrier.card)
    (hθ : (4 : ℝ) ^ (q₁ + (ℓ₂ + 1)) * (β : ℝ) ≤ 1)
    (f : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → ℝ)
    (hf0 : ∀ W, 0 ≤ f W) (hf1 : ∀ W, f W ≤ 1) :
    ∑ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        midCond H k ℓ₂ q₁ q₂ β hβ (fun w => w.2.2.2.2.2 = W) (fun w => w.1 = E₀ ∧ w.2.1 = a)
          * f W
      ≤ (∑ W ∈ grAmbient (tripledOf E₀).carrier (ℓ₂ + 1), f W)
          / ((grAmbient (tripledOf E₀).carrier (ℓ₂ + 1)).card : ℝ)
        + (4 ^ (q₁ + ℓ₂ + 1) * (β : ℝ)
            * Real.sqrt (((tripledOf E₀).carrier.card : ℝ) / 3)
          + 2 ^ (ℓ₂ + 1) / 2 ^ (tripledOf E₀).carrier.card) := by
  classical
  -- the empty middle advice of the `q₂ = 0` instance of Proposition 5.4
  set A₂ : Fin 0 → F2Vec (VertexIndex V k) := fun i => i.elim0 with hA₂def
  have hA₂uniq : ∀ x : Fin 0 → F2Vec (VertexIndex V k), x = A₂ := fun x => funext fun i => i.elim0
  have hspan : spanOf A₂ = (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) := by
    rw [spanOf, Set.range_eq_empty, Submodule.span_empty]
  set S₀ : Finset (VertexIndex V k) := (tripledOf E₀).carrier with hS₀
  set N : ℝ := ((grAmbient S₀ (ℓ₂ + 1)).card : ℝ) with hN
  have hN0 : (0 : ℝ) ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have hG : grContaining S₀ (ℓ₂ + 1) (spanOf A₂) = grAmbient S₀ (ℓ₂ + 1) := by
    rw [hspan]
    ext U
    simp only [grContaining, grAmbient, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, bot_le⟩⟩
  have hneG : (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)).Nonempty := by
    rw [hG, grAmbient_eq_sliceFinset]
    refine Finset.card_pos.1 ?_
    exact one_le_card_sliceFinset bot_le
      (by rw [finrank_bot]; exact Nat.zero_le _)
      (by rw [finrank_coordSubspace]; exact hcard)
  have herr0 : (0 : ℝ) ≤ 4 ^ (q₁ + ℓ₂ + 1) * (β : ℝ) * Real.sqrt ((S₀.card : ℝ) / 3)
      + 2 ^ (ℓ₂ + 1) / 2 ^ S₀.card := by
    have h1 : (0 : ℝ) ≤ 4 ^ (q₁ + ℓ₂ + 1) := pow_nonneg (by norm_num) _
    have h2 : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
    have h3 : (0 : ℝ) ≤ Real.sqrt ((S₀.card : ℝ) / 3) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ₂ + 1) / (2 : ℝ) ^ S₀.card :=
      div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    have h5 : (0 : ℝ) ≤ 4 ^ (q₁ + ℓ₂ + 1) * (β : ℝ) * Real.sqrt ((S₀.card : ℝ) / 3) :=
      mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  by_cases hz : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ w.2.1 = a) = 0
  · have hzero : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        midCond H k ℓ₂ q₁ q₂ β hβ (fun w => w.2.2.2.2.2 = W)
          (fun w => w.1 = E₀ ∧ w.2.1 = a) * f W = 0 := by
      intro W
      rw [midCond_eq_zero_of_midProb_eq_zero hz, zero_mul]
    rw [Finset.sum_congr rfl fun W _ => hzero W, Finset.sum_const_zero]
    have hsum : (0 : ℝ) ≤ (∑ W ∈ grAmbient S₀ (ℓ₂ + 1), f W) / N :=
      div_nonneg (Finset.sum_nonneg fun W _ => hf0 W) hN0
    linarith
  · set μ₀ := midJoint (tripledOf E₀) q₁ 0 β hβ (ℓ₂ + 1) with hμ
    set ν := midJoint (tripledOf E₀) q₁ q₂ β hβ (ℓ₂ + 1) with hν
    set u : ℝ := ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ) with hu
    have hupos : 0 < u := by
      have : (0 : NNReal) < (Probability.FDist.uniform (EdgeChoice H k)).p E₀ := by
        rw [Probability.FDist.uniform_apply]; positivity
      rw [hu]; exact_mod_cast this
    -- the two `𝒟_mid`-masses, through Remark 5.9
    have hden : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ w.2.1 = a)
        = u * ν.prob (fun z => z.2.1 = a) := by
      refine Eq.trans (midProb_fix_adjoin E₀ hq (fun _ a' _ _ => a' = a)) ?_
      congr 1
      exact prob_dec_irrel _ _ _ _
    have hnumW : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (w.1 = E₀ ∧ w.2.1 = a) ∧ w.2.2.2.2.2 = W)
          = u * ν.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) := by
      intro W
      rw [midProb_congr (Ev' := fun w => w.1 = E₀ ∧ (w.2.1 = a ∧ w.2.2.2.2.2 = W))
        (fun w => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩)]
      refine Eq.trans (midProb_fix_adjoin E₀ hq (fun _ a' _ W' => a' = a ∧ W' = W)) ?_
      congr 1
      exact prob_dec_irrel _ _ _ _
    -- Remark 5.3: the law of `(E', A_in, U)` does not depend on `q₂`
    have hdrop : ∀ (Q : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
          × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
        (P₁ : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
          × (Fin q₂ → F2Vec (VertexIndex V k))
            × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
        (i₁ : DecidablePred P₁)
        (P₂ : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
          × (Fin 0 → F2Vec (VertexIndex V k))
            × Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop)
        (i₂ : DecidablePred P₂),
        (∀ z, P₁ z ↔ Q (z.1, z.2.1, z.2.2.2)) → (∀ z, P₂ z ↔ Q (z.1, z.2.1, z.2.2.2)) →
        @Probability.FDist.prob _ _ ν P₁ i₁ = @Probability.FDist.prob _ _ μ₀ P₂ i₂ := by
      intro Q P₁ i₁ P₂ i₂ h₁ h₂
      have h := midJoint_map_dropMid_indep_q₂ (tripledOf E₀) q₁ q₂ 0 (ℓ₂ + 1) β hβ
        (by omega) (by omega)
      have hb : (ν.map (fun z => (z.1, z.2.1, z.2.2.2))).prob Q
          = (μ₀.map (fun z => (z.1, z.2.1, z.2.2.2))).prob Q := by rw [hν, hμ, h]
      rw [Probability.FDist.prob_map_preimage, Probability.FDist.prob_map_preimage] at hb
      have e1 : @Probability.FDist.prob _ _ ν P₁ i₁ = ν.prob (fun z => Q (z.1, z.2.1, z.2.2.2)) :=
        prob_congr' ν P₁ _ i₁ _ h₁
      have e2 : @Probability.FDist.prob _ _ μ₀ P₂ i₂ = μ₀.prob (fun z => Q (z.1, z.2.1, z.2.2.2)) :=
        prob_congr' μ₀ P₂ _ i₂ _ h₂
      rw [e1, e2]
      exact hb
    have hd0 : ν.prob (fun z => z.2.1 = a) = μ₀.prob (fun z => z.2.1 = a) :=
      hdrop (fun t => t.2.1 = a) _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    have hdW : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        ν.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W)
          = μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) := fun W =>
      hdrop (fun t => t.2.1 = a ∧ t.2.2 = W) _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    -- the conditioning event of Proposition 5.4 is the `A_in`-event, since `q₂ = 0`
    have hEviff : ∀ z : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k))
        × (Fin 0 → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        (z.2.1 = a ∧ z.2.2.1 = A₂) ↔ z.2.1 = a :=
      fun z => ⟨fun h => h.1, fun h => ⟨h, hA₂uniq _⟩⟩
    have hEvprob : μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.1 = A₂) = μ₀.prob (fun z => z.2.1 = a) :=
      prob_congr' μ₀ _ _ _ _ hEviff
    have hμpos : 0 < μ₀.prob (fun z => z.2.1 = a) := by
      rcases lt_or_eq_of_le (Probability.FDist.prob_nonneg μ₀ (fun z => z.2.1 = a)) with h | h
      · exact h
      · exact absurd (by rw [hden, hd0, ← h, mul_zero]) hz
    have hposEv : μ₀.probNNReal (fun z => z.2.1 = a ∧ z.2.2.1 = A₂) ≠ 0 := by
      intro hc
      have : μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.1 = A₂) = 0 := by
        unfold Probability.FDist.prob; rw [hc]; simp
      rw [hEvprob] at this
      linarith
    set ρ := ((μ₀.cond (fun z => z.2.1 = a ∧ z.2.2.1 = A₂) hposEv).map (fun z => z.2.2.2)) with hρ
    have hρval : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        ((ρ.p W : NNReal) : ℝ)
          = μ₀.prob (fun z => z.2.1 = a ∧ z.2.2.2 = W) / μ₀.prob (fun z => z.2.1 = a) := by
      intro W
      have h0 : ((ρ.p W : NNReal) : ℝ)
          = (μ₀.cond (fun z => z.2.1 = a ∧ z.2.2.1 = A₂) hposEv).prob
              (fun z => z.2.2.2 = W) := by
        rw [hρ, FDist.map_apply]
        rfl
      rw [h0, Probability.FDist.cond_prob_eq]
      congr 1 <;>
        first
          | exact prob_congr' μ₀ _ _ _ _
              (fun z => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hA₂uniq _⟩, h.2⟩⟩)
          | exact prob_congr' μ₀ _ _ _ _ hEviff
    -- the conditional law of `U'` *is* `ρ`
    have hlaw : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        midCond H k ℓ₂ q₁ q₂ β hβ (fun w => w.2.2.2.2.2 = W)
            (fun w => w.1 = E₀ ∧ w.2.1 = a)
          = ((ρ.p W : NNReal) : ℝ) := by
      intro W
      have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (q₂ := q₂) (β := β) (hβ := hβ)
        (fun w : MidSample H k q₁ q₂ => w.2.2.2.2.2 = W) (fun w => w.1 = E₀ ∧ w.2.1 = a)
      rw [hnumW W, hdW W, hden, hd0] at hmul
      rw [hρval W, eq_div_iff (ne_of_gt hμpos)]
      have hune : u ≠ 0 := ne_of_gt hupos
      field_simp at hmul
      nlinarith [hmul, hupos]
    -- Proposition 5.4
    have htv : FDist.tv ρ (uniformOnFinset (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)) hneG)
        ≤ 4 ^ (q₁ + ℓ₂ + 1) * (β : ℝ) * Real.sqrt ((S₀.card : ℝ) / 3)
          + 2 ^ (ℓ₂ + 1) / 2 ^ S₀.card :=
      tv_midCond_subspace_le (tripledOf E₀) q₁ 0 (ℓ₂ + 1) β hβ hβ1 hθ
        (Nat.zero_le _) hcard a A₂ (fun j => j.elim0)
        (by rw [hspan, finrank_bot]) hposEv hneG
    -- move the expectation to the uniform law
    have hmove := sum_mul_le_sum_mul_add_tv ρ
      (uniformOnFinset (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)) hneG) f hf0 hf1
    -- the uniform average
    have hpt : ∀ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        (((uniformOnFinset (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)) hneG).p W : NNReal) : ℝ)
          = if W ∈ grAmbient S₀ (ℓ₂ + 1) then N⁻¹ else 0 := by
      intro W
      have h1 : (uniformOnFinset (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)) hneG).p W
          = if W ∈ grContaining S₀ (ℓ₂ + 1) (spanOf A₂) then
              ((grContaining S₀ (ℓ₂ + 1) (spanOf A₂)).card : NNReal)⁻¹ else 0 := rfl
      rw [h1, hG]
      by_cases hW : W ∈ grAmbient S₀ (ℓ₂ + 1)
      · rw [if_pos hW, if_pos hW, hN]
        push_cast
        rfl
      · rw [if_neg hW, if_neg hW]
        simp
    have hunifsum : ∑ W : Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        (((uniformOnFinset (grContaining S₀ (ℓ₂ + 1) (spanOf A₂)) hneG).p W : NNReal) : ℝ) * f W
        = (∑ W ∈ grAmbient S₀ (ℓ₂ + 1), f W) / N := by
      rw [Finset.sum_congr rfl fun W _ => by rw [hpt W]]
      rw [Finset.sum_congr rfl fun W _ =>
        show (if W ∈ grAmbient S₀ (ℓ₂ + 1) then N⁻¹ else 0) * f W
          = if W ∈ grAmbient S₀ (ℓ₂ + 1) then N⁻¹ * f W else 0 by split <;> simp]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, inv_mul_eq_div]
    rw [Finset.sum_congr rfl fun W _ => by rw [hlaw W]]
    rw [hunifsum] at hmove
    linarith [hmove, htv]

end Lemma515Bridges

/-! ### Steps 1-3 of the proof of Lemma 5.15 -/

section Lemma515Steps

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `if c then 1 else 0` does not depend on the `Decidable` instance; this realigns a
`Classical.propDecidable` produced by a lemma with a predicate *variable* against the
`instDecidableAnd` produced by a concretely written event. -/
theorem ite_one_zero_irrel {c : Prop} (i₁ i₂ : Decidable c) :
    @ite ℝ c i₁ 1 0 = @ite ℝ c i₂ 1 0 := by rw [Subsingleton.elim i₁ i₂]

/-- If `∑_g wt g · 1[R g x] ≤ 1[Q x] + c` at every `x ∈ s`, then averaging over the nonempty
`Finset` `s` gives `∑_g wt g · ℙ_s[R g] ≤ ℙ_s[Q] + c`, where `ℙ_s` is the uniform probability on
`s`. -/
theorem sum_weight_mul_finsetProb_le {α γ : Type*} [Fintype γ] (s : Finset α) (hs : 0 < s.card)
    (wt : γ → ℝ) (R : γ → α → Prop) (Q : α → Prop) (c : ℝ)
    (hbound : ∀ x ∈ s, (∑ g : γ, wt g * (if R g x then (1 : ℝ) else 0))
        ≤ (if Q x then (1 : ℝ) else 0) + c) :
    ∑ g : γ, wt g * finsetProb s (R g) ≤ finsetProb s Q + c := by
  classical
  have hNpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  have hexp : ∀ g : γ, wt g * finsetProb s (R g)
      = (∑ x ∈ s, wt g * (if R g x then (1 : ℝ) else 0)) / (s.card : ℝ) := by
    intro g
    rw [finsetProb_eq_sum_ite, mul_div_assoc', Finset.mul_sum]
  rw [Finset.sum_congr rfl fun g _ => hexp g, ← Finset.sum_div, Finset.sum_comm]
  have hsum : (∑ x ∈ s, ∑ g : γ, wt g * (if R g x then (1 : ℝ) else 0))
      ≤ (∑ x ∈ s, (if Q x then (1 : ℝ) else 0)) + (s.card : ℝ) * c := by
    calc (∑ x ∈ s, ∑ g : γ, wt g * (if R g x then (1 : ℝ) else 0))
        ≤ ∑ x ∈ s, ((if Q x then (1 : ℝ) else 0) + c) := Finset.sum_le_sum hbound
      _ = (∑ x ∈ s, (if Q x then (1 : ℝ) else 0)) + (s.card : ℝ) * c := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [finsetProb_eq_sum_ite]
  have heq : (∑ x ∈ s, (if Q x then (1 : ℝ) else 0)) / (s.card : ℝ) + c
      = ((∑ x ∈ s, (if Q x then (1 : ℝ) else 0)) + (s.card : ℝ) * c) / (s.card : ℝ) := by
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hsum hNpos.le

/-- **Equation (5.2) of TR26-179**, Step 1 of the proof of Lemma 5.15.  With `E`, `A_in`, `E'` and
`U'` all fixed and `dim U' = ℓ₂ + 1`, `Vrf(E, A_in, *, E', U')²` is at most the probability that
two *independent* uniform `U₁, U₂ ∈ Gr(U', ℓ₂)` produce Alice entries that agree after restriction
to `𝔽₂^{E'}`. -/
theorem vrfEU_sq_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ} {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (S : Finset (VertexIndex V P.k))
    (W : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) (hq : P.q₂ ≤ P.ell₂)
    (hW : Module.finrank (ZMod 2) ↥W = P.ell₂ + 1) :
    midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) (Vrf F G)
        (fun w => ((w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S) ^ 2
      ≤ finsetProb (grPairsIn W P.ell₂)
          (fun p => ∃ f₁ f₂, F.entry (E, A_in, p.1) = some f₁ ∧
            F.entry (E, A_in, p.2) = some f₂ ∧ matProj S f₁ = matProj S f₂) := by
  classical
  by_cases hz : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
      (fun w => ((w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S) = 0
  · rw [midCond_eq_zero_of_midProb_eq_zero hz]
    simpa using finsetProb_nonneg (grPairsIn W P.ell₂) _
  · have hVrf : midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) (Vrf F G)
        (fun w => ((w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S)
        = midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w => (fun U => ∃ f g, F.entry (E, A_in, U) = some f ∧
                G.entry (S, A_in, W) = some g ∧ matProj S f = g) w.2.2.2.1)
            (fun w => ((w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ∧ w.2.2.2.2.1 = S) := by
      refine midCond_congr _ _ _ fun w hw => ?_
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
      simp only [Vrf, aliceQ, bobQ, h1, h2, h3, h4]
    rw [hVrf, midCond_subspace_of_fix_pair E A_in S W hq hW
        (fun U => ∃ f g, F.entry (E, A_in, U) = some f ∧
          G.entry (S, A_in, W) = some g ∧ matProj S f = g) hz,
      ← finsetProb_product_and]
    simp only [grPairsIn]
    refine finsetProb_mono _ _ _ fun p _ hp => ?_
    obtain ⟨⟨f₁, g₁, hf₁, hg₁, hm₁⟩, f₂, g₂, hf₂, hg₂, hm₂⟩ := hp
    refine ⟨f₁, f₂, hf₁, hf₂, ?_⟩
    rw [hm₁, hm₂]
    exact Option.some_injective _ (hg₁.symm.trans hg₂)

/-- **Step 2 of the proof of Lemma 5.15 of TR26-179**, one pair `(U₁, U₂)` at a time.  Conditioned
on `(E, A_in, U')`, the probability that the Alice entries at `U₁` and `U₂` are non-`nil` and agree
after restriction to `𝔽₂^{E'}` is at most `1[F[E,A_in,U₁] = F[E,A_in,U₂] ≠ nil] + 4^{q₁+ℓ₂+2} β`.

If the two entries are equal and non-`nil` the bound is trivial, and if one is `nil` the
probability is `0`.  Otherwise their difference is a nonzero matrix supported on `E × E` (this is
where `SupportedAlice` is used), so some pair of vertices of `E` witnesses it; the restrictions
can agree only if the thinned set `E'` misses one of the two, and `midCond_not_subset_le`
(Proposition 5.5) bounds that chance by `4^{q₁+ℓ₂+2} β`. -/
theorem midCond_projEq_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ} {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (W : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) (hq : P.q₂ ≤ P.ell₂)
    (p : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))
       × Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) :
    midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => ∃ f₁ f₂, F.entry (E, A_in, p.1) = some f₁ ∧
          F.entry (E, A_in, p.2) = some f₂ ∧ matProj w.2.2.2.2.1 f₁ = matProj w.2.2.2.2.1 f₂)
        (fun w => (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W)
      ≤ (if F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧ F.entry (E, A_in, p.1) ≠ none
          then (1 : ℝ) else 0) + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ) := by
  classical
  have hβ0 : (0 : ℝ) < P.β := P.β_pos
  have herr : (0 : ℝ) ≤ 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ) := by positivity
  by_cases hfull : F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
      F.entry (E, A_in, p.1) ≠ none
  · rw [if_pos hfull]
    have h1 := midCond_le_one (ℓ₂ := P.ell₂) (β := betaNN P) (hβ := betaNN_le_one P)
      (fun w : MidSample H P.k q₁ P.q₂ => ∃ f₁ f₂, F.entry (E, A_in, p.1) = some f₁ ∧
        F.entry (E, A_in, p.2) = some f₂ ∧ matProj w.2.2.2.2.1 f₁ = matProj w.2.2.2.2.1 f₂)
      (fun w => (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W)
    linarith
  · rw [if_neg hfull, zero_add]
    rcases hE1 : F.entry (E, A_in, p.1) with _ | f₁
    · refine le_trans (le_of_eq (midCond_eq_zero_of_forall_not ?_)) herr
      rintro w ⟨g₁, g₂, h1, -, -⟩
      simp at h1
    · rcases hE2 : F.entry (E, A_in, p.2) with _ | f₂
      · refine le_trans (le_of_eq (midCond_eq_zero_of_forall_not ?_)) herr
        rintro w ⟨g₁, g₂, -, h2, -⟩
        simp at h2
      · have hne : f₁ ≠ f₂ := by
          intro h
          exact hfull ⟨by rw [hE1, hE2, h], by rw [hE1]; simp⟩
        obtain ⟨u, hu⟩ : ∃ u, f₁ u ≠ f₂ u := Function.ne_iff.1 hne
        obtain ⟨v, hv⟩ : ∃ v, f₁ u v ≠ f₂ u v := Function.ne_iff.1 hu
        have hs1 : matProj (tripledOf E).carrier f₁ = f₁ := hF (E, A_in, p.1) f₁ hE1
        have hs2 : matProj (tripledOf E).carrier f₂ = f₂ := hF (E, A_in, p.2) f₂ hE2
        have hzero : ∀ X : VertexIndex V P.k → VertexIndex V P.k → ZMod 2,
            matProj (tripledOf E).carrier X = X →
            (u ∉ (tripledOf E).carrier ∨ v ∉ (tripledOf E).carrier) → X u v = 0 := by
          intro X hX hxy
          have h := congrFun (congrFun hX u) v
          rcases hxy with h1 | h1
          · rw [← h]; simp only [matProj, if_neg h1]
          · rw [← h]; simp only [matProj, if_neg h1, ite_self]
        have humem : u ∈ (tripledOf E).carrier := by
          by_contra hc
          exact hv (by rw [hzero f₁ hs1 (Or.inl hc), hzero f₂ hs2 (Or.inl hc)])
        have hvmem : v ∈ (tripledOf E).carrier := by
          by_contra hc
          exact hv (by rw [hzero f₁ hs1 (Or.inr hc), hzero f₂ hs2 (Or.inr hc)])
        have hTsub : ({u, v} : Finset (VertexIndex V P.k)) ⊆ (tripledOf E).carrier := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact humem
          · rw [Finset.mem_singleton.1 hx']; exact hvmem
        have hTcard : ({u, v} : Finset (VertexIndex V P.k)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        refine le_trans (midCond_mono_target
          (Tgt' := fun w : MidSample H P.k q₁ P.q₂ =>
            ¬ (({u, v} : Finset (VertexIndex V P.k)) ⊆ w.2.2.2.2.1)) ?_) ?_
        · rintro w ⟨g₁, g₂, h1, h2, h3⟩ hsub
          obtain rfl : g₁ = f₁ := (Option.some_injective _ h1).symm
          obtain rfl : g₂ = f₂ := (Option.some_injective _ h2).symm
          have hu' : u ∈ w.2.2.2.2.1 := hsub (by simp)
          have hv' : v ∈ w.2.2.2.2.1 := hsub (by simp)
          have h4 := congrFun (congrFun h3 u) v
          rw [show matProj w.2.2.2.2.1 g₁ u v = g₁ u v by
                simp only [matProj, if_pos hu', if_pos hv'],
            show matProj w.2.2.2.2.1 g₂ u v = g₂ u v by
                simp only [matProj, if_pos hu', if_pos hv']] at h4
          exact hv h4
        · have h := midCond_not_subset_le (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P)
            E A_in W hq (betaNN_lt_one P) ({u, v} : Finset (VertexIndex V P.k)) hTsub hTcard
          rwa [coe_betaNN] at h

/-- **Steps 1 and 2 of the proof of Lemma 5.15 of TR26-179**, with `U'` fixed: Equation (5.3).
For a supported Alice-table `F` and `dim U' = ℓ₂ + 1`, conditioned on `(E, A_in, U')`,
`Vrf(E, A_in, *, *, U')²` is at most the probability that a uniform pair `(U₁, U₂)` in
`Gr(U', ℓ₂)²` (diagonal included) carries equal non-`nil` Alice entries, plus `4^{q₁+ℓ₂+2} β`. -/
theorem vrfUPrime_sq_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ} {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (W : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) (hq : P.q₂ ≤ P.ell₂)
    (hW : Module.finrank (ZMod 2) ↥W = P.ell₂ + 1) :
    midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) (Vrf F G)
        (fun w => (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ^ 2
      ≤ finsetProb (grPairsIn W P.ell₂)
          (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
            F.entry (E, A_in, p.1) ≠ none)
        + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ) := by
  classical
  have hpairs : 0 < (grPairsIn W P.ell₂).card := by
    have h1 : 1 ≤ (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) W
        P.ell₂).card :=
      one_le_card_sliceFinset bot_le (by simp) (by rw [hW]; omega)
    rw [grPairsIn, Finset.card_product]
    exact Nat.mul_pos h1 h1
  refine le_trans (midCond_sq_le_sum_fibre_sq (Vrf F G)
    (fun w => (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W)
    (fun w : MidSample H P.k q₁ P.q₂ => w.2.2.2.2.1)) ?_
  refine le_trans (Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (vrfEU_sq_le P F G E A_in S W hq hW)
      (midCond_nonneg (ℓ₂ := P.ell₂) (β := betaNN P) (hβ := betaNN_le_one P) _ _))) ?_
  refine sum_weight_mul_finsetProb_le _ hpairs _ _ _ _ ?_
  intro pr _
  refine le_trans (sum_fibre_ite_le_midCond _
      (fun w : MidSample H P.k q₁ P.q₂ => w.2.2.2.2.1) _) ?_
  refine le_trans (midCond_projEq_le P F hF E A_in W hq pr) (le_of_eq ?_)
  congr 1
  exact ite_one_zero_irrel _ _


/-- **The Proposition 5.4 admissibility hypothesis at `ℓ = ℓ₂ + 1`**: `4^{q₁+ℓ₂+1} β ≤ 1` whenever
`q₁ ≤ 6 ℓ₁ 4^{ℓ₁}`. -/
theorem Condition39.four_pow_succ_beta_le_one {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) :
    (4 : ℝ) ^ (q₁ + (P.ell₂ + 1)) * (P.β : ℝ) ≤ 1 := by
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hs : (1 : ℝ) ≤ Real.sqrt (P.k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hk1
  have hApos : 0 ≤ (4 : ℝ) ^ (q₁ + P.ell₂) * (P.β : ℝ) := by
    have := P.β_pos; positivity
  have hmain := Condition39.four_pow_beta_sqrt_le P hq₁
  have hsmall : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) ≤ 1 / 4 := by
    have h : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    calc (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) ≤ (2 : ℝ) ^ (-2 : ℝ) := h
      _ = 1 / 4 := h2
  have hsplit : (4 : ℝ) ^ (q₁ + (P.ell₂ + 1)) = 4 * 4 ^ (q₁ + P.ell₂) := by
    rw [show q₁ + (P.ell₂ + 1) = (q₁ + P.ell₂) + 1 by omega, pow_succ]
    ring
  rw [hsplit]
  nlinarith [hApos, hs, hmain, hsmall]

/-- **The error accounting of Steps 2 and 3 of Lemma 5.15**: the Step 2 thinning loss
`4^{q₁+ℓ₂+2} β` and the Proposition 5.4 loss `4^{q₁+ℓ₂+1} β √k` together are at most the larger
`4^{q₁+2ℓ₂+4} β √k` that `Condition39.lemma515_error_le` bounds. -/
theorem Condition39.lemma515_step_error_le {C : ℝ} (P : Condition39 C) {q₁ : ℕ} :
    (4 : ℝ) ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ)
        + 4 ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
      ≤ 4 ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (P.k : ℝ) := P.one_le_k
  have hs : (1 : ℝ) ≤ Real.sqrt (P.k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hk1
  have hβ : (0 : ℝ) < P.β := P.β_pos
  have hA : (0 : ℝ) < (4 : ℝ) ^ (q₁ + P.ell₂ + 1) := by positivity
  have h2 : (4 : ℝ) ^ (q₁ + P.ell₂ + 2) = 4 * 4 ^ (q₁ + P.ell₂ + 1) := by
    rw [pow_succ]; ring
  have h3 : (4 : ℝ) ^ (q₁ + P.ell₂ + 1) * 16 ≤ 4 ^ (q₁ + 2 * P.ell₂ + 4) := by
    have he : (4 : ℝ) ^ (q₁ + P.ell₂ + 1) * 16 = 4 ^ (q₁ + P.ell₂ + 3) := by
      rw [show q₁ + P.ell₂ + 3 = (q₁ + P.ell₂ + 1) + 2 by omega,
        pow_add (4 : ℝ) (q₁ + P.ell₂ + 1) 2]
      norm_num
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbs : (0 : ℝ) ≤ (P.β : ℝ) * Real.sqrt (P.k : ℝ) := by positivity
  have hX : (0 : ℝ) ≤ (4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ) := by
    positivity
  calc (4 : ℝ) ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ)
        + 4 ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
      ≤ 4 * ((4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ))
          + 4 ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ) := by
        rw [h2]
        have hmul : (4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * 1
            ≤ (4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        linarith
    _ = 5 * ((4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)) := by ring
    _ ≤ 16 * ((4 : ℝ) ^ (q₁ + P.ell₂ + 1) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)) := by linarith
    _ = ((4 : ℝ) ^ (q₁ + P.ell₂ + 1) * 16) * ((P.β : ℝ) * Real.sqrt (P.k : ℝ)) := by ring
    _ ≤ 4 ^ (q₁ + 2 * P.ell₂ + 4) * ((P.β : ℝ) * Real.sqrt (P.k : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 hbs
    _ = 4 ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ) := by ring

end Lemma515Steps





-- Proof outline for Lemma 5.15 of TR26-179.  The paper's three steps are:
-- (1) fixing `E'` and `U'`: conditioned on `E, A_in, E', U'` the subspace `U` is uniform in
--     `Gr(U', ℓ₂)`, so `Vrf(E,A_in,*,E',U')²` is the probability that two independent
--     `U₁, U₂ ∈ Gr(U', ℓ₂)` both restrict to `G[E',A_in,U']`, hence at most the probability that
--     they restrict to the same form (Equation (5.2), `vrfEU_sq_le`);
-- (2) fixing only `U'`: when `F[E,A_in,U₁] ≠ F[E,A_in,U₂]` and both are non-nil, their difference
--     is witnessed by a pair of vertices of `E`, and Proposition 5.5 bounds by `4^{q₁+ℓ₂+2} β` the
--     chance that `E'` misses one of them, which the restrictions to `𝔽₂^{E'}` need in order to
--     agree (Equation (5.3), `vrfUPrime_sq_le`);
-- (3) both free: Proposition 5.4 makes `U'` almost uniform in `Gr(𝔽₂^E, ℓ₂+1)`, Cauchy–Schwarz
--     moves the square inside, and a uniform `U'` with a uniform non-equal pair
--     `U₁, U₂ ∈ Gr(U', ℓ₂)` is a uniform edge of `Gr(𝔽₂^E, ℓ₂)`, the diagonal costing
--     `(2^{ℓ₂+1}-1)^{-1}` (Equation (5.4)).
-- `vrfIn_sq_le_avg_grPairsIn` proves Steps 1-3 up to the pair average inside `U'`, and
-- `grassmannEqualityTest_ge` combines it with `avg_grPairsIn_le` (the pair average against the
-- Grassmann-edge probability, through the fibration `(U₁, U₂) ↦ U₁ ⊔ U₂` of
-- `Hardness.FourToOne.AppendixD.GrassmannEdge`) and with `Condition39.lemma515_error_le`, which
-- absorbs the three error terms of Equation (5.4).
--
-- The statement relies on two non-degeneracy facts, both supplied by Condition 3.9:
--  * The right-hand side is a uniform probability over `grEdgeAmbient (tripledOf E).carrier ℓ₂`,
--    which is `0` when that set is empty.  So the proof needs `|E| ≥ ℓ₂ + 1`, which holds because
--    `|E| = 3k` (`Tripled.card_carrier`) and `ℓ₂ ≤ k` (`Condition39.ell₂_le_k`).
--  * `grEdgeAmbient S 0` contains the diagonal: its defining condition is
--    `finrank (p.1 ⊓ p.2) = ell - 1`, and `0 - 1 = 0` in `ℕ`.  So reading it as ordered pairs of
--    distinct subspaces needs `1 ≤ ℓ₂`, which follows from `Condition39.thousand_le_ell₂`.
/-- **Steps 1-3 of the proof of Lemma 5.15 of TR26-179**, stopping just before the Grassmann-edge
identity.

Reading: `Vrf(E, A_in, *, *, *)²` is at most the probability that *two independent* uniform
`U₁, U₂ ∈ Gr(U', ℓ₂)`, inside a uniform `U' ∈ Gr(𝔽₂^E, ℓ₂+1)`, carry equal non-`nil` Alice
entries, up to the two error terms of Propositions 5.5 and 5.4.  The pair distribution
`grPairsIn U' ℓ₂` includes the diagonal; the diagonal is accounted for afterwards, by
`avg_grPairsIn_le`, at its exact mass `1/(2^{ℓ₂+1}-1)`.

The error term is stated generously — the paper's Step 2 loses only `4^{q₁+ℓ₂+2} β` and its
Step 3 only `4^{q₁+ℓ₂+1} β √(|E|/3) + 2^{ℓ₂+1-|E|}` — because
`Condition39.lemma515_error_le` has room to spare: both are `2^{-2ℓ₂²}`-small while the slack
left by the diagonal term is `2^{-ℓ₂}/3`.

`hF` (see the `SupportedAlice` section) is needed because Step 2 turns
`F[E,A_in,U₁] ≠ F[E,A_in,U₂]` into a pair of unit vectors `x, y` witnessing the difference, and
Proposition 5.5 (`prob_subset_cond_midJoint_ge`) can only be applied to them through its
hypothesis `S ⊆ E.carrier`. -/
theorem vrfIn_sq_le_avg_grPairsIn {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k)) :
    vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in ^ 2
      ≤ (∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1),
            finsetProb (grPairsIn W P.ell₂)
              (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
                F.entry (E, A_in, p.1) ≠ none))
          / ((grAmbient (tripledOf E).carrier (P.ell₂ + 1)).card : ℝ)
        + ((4 : ℝ) ^ (q₁ + 2 * P.ell₂ + 4) * (P.β : ℝ) * Real.sqrt (P.k : ℝ)
          + (2 : ℝ) ^ (P.ell₂ + 1) / (2 : ℝ) ^ (3 * P.k)) := by
  classical
  have hq : P.q₂ ≤ P.ell₂ := by exact_mod_cast P.q₂_le_ell₂
  have hkl : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hcarrier : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hk1 : 0 < P.k := P.k_pos
  have hSc : P.ell₂ + 1 ≤ (tripledOf E).carrier.card := by rw [hcarrier]; omega
  have hβ0 : (0 : ℝ) < P.β := P.β_pos
  have herr0 : (0 : ℝ) ≤ 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ) := by positivity
  -- the `[0,1]`-valued statistic of `U'` that Step 3 averages
  set Gf : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k)) → ℝ := fun W =>
    if W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1) then
      min 1 (finsetProb (grPairsIn W P.ell₂)
            (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
              F.entry (E, A_in, p.1) ≠ none)
          + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ))
    else 1 with hGdef
  have hGval : ∀ W, Gf W =
      if W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1) then
        min 1 (finsetProb (grPairsIn W P.ell₂)
              (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
                F.entry (E, A_in, p.1) ≠ none)
            + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ))
      else 1 := fun W => by rw [hGdef]
  have hG0 : ∀ W, 0 ≤ Gf W := by
    intro W
    rw [hGval]
    split
    · refine le_min zero_le_one ?_
      have := finsetProb_nonneg (grPairsIn W P.ell₂)
        (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
          F.entry (E, A_in, p.1) ≠ none)
      linarith
    · exact zero_le_one
  have hG1 : ∀ W, Gf W ≤ 1 := by
    intro W
    rw [hGval]
    split
    · exact min_le_left _ _
    · exact le_refl 1
  -- Steps 1 and 2, fibre by fibre over `U'`, together with the Cauchy-Schwarz step
  have hAB : vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in ^ 2
      ≤ ∑ W : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k)),
          midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w => w.2.2.2.2.2 = W) (fun w => w.1 = E ∧ w.2.1 = A_in) * Gf W := by
    refine le_trans (midCond_sq_le_sum_fibre_sq (Vrf F G) (fun w => w.1 = E ∧ w.2.1 = A_in)
      (fun w : MidSample H P.k q₁ P.q₂ => w.2.2.2.2.2)) ?_
    refine Finset.sum_le_sum fun W _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (midCond_nonneg _ _)
    show midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) (Vrf F G)
        (fun w : MidSample H P.k q₁ P.q₂ => (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W) ^ 2
      ≤ Gf W
    have h1 := midCond_le_one (ℓ₂ := P.ell₂) (β := betaNN P) (hβ := betaNN_le_one P)
      (Vrf F G) (fun w : MidSample H P.k q₁ P.q₂ =>
        (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W)
    have h0 := midCond_nonneg (ℓ₂ := P.ell₂) (β := betaNN P) (hβ := betaNN_le_one P)
      (Vrf F G) (fun w : MidSample H P.k q₁ P.q₂ =>
        (w.1 = E ∧ w.2.1 = A_in) ∧ w.2.2.2.2.2 = W)
    rw [hGval]
    split
    · rename_i hWmem
      exact le_min (by nlinarith)
        (vrfUPrime_sq_le P F G hF E A_in W hq (mem_grAmbient.1 hWmem).2)
    · nlinarith
  -- Step 3: Proposition 5.4 makes `U'` almost uniform in `Gr(𝔽₂^E, ℓ₂+1)`
  have hθ : (4 : ℝ) ^ (q₁ + (P.ell₂ + 1)) * ((betaNN P : NNReal) : ℝ) ≤ 1 := by
    rw [coe_betaNN]
    exact Condition39.four_pow_succ_beta_le_one P hq₁
  have hC := sum_midCond_uPrime_mul_le (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P)
    E A_in hq (betaNN_lt_one P) hSc hθ Gf hG0 hG1
  simp only [coe_betaNN] at hC
  -- the statistic is below the pair probability plus the Step 2 error
  have hD : (∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1), Gf W)
        / ((grAmbient (tripledOf E).carrier (P.ell₂ + 1)).card : ℝ)
      ≤ (∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1),
            finsetProb (grPairsIn W P.ell₂)
              (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
                F.entry (E, A_in, p.1) ≠ none))
          / ((grAmbient (tripledOf E).carrier (P.ell₂ + 1)).card : ℝ)
        + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ) := by
    refine div_le_div_add_of_le (Nat.cast_nonneg _) herr0 ?_
    calc (∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1), Gf W)
        ≤ ∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1),
            (finsetProb (grPairsIn W P.ell₂)
                (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
                  F.entry (E, A_in, p.1) ≠ none)
              + 4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ)) := by
          refine Finset.sum_le_sum fun W hW => ?_
          rw [hGval, if_pos hW]
          exact min_le_right _ _
      _ = (∑ W ∈ grAmbient (tripledOf E).carrier (P.ell₂ + 1),
              finsetProb (grPairsIn W P.ell₂)
                (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
                  F.entry (E, A_in, p.1) ≠ none))
            + ((grAmbient (tripledOf E).carrier (P.ell₂ + 1)).card : ℝ)
              * (4 ^ (q₁ + P.ell₂ + 2) * (P.β : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  -- the instance parameters of the two error terms
  have hsqrt : Real.sqrt (((tripledOf E).carrier.card : ℝ) / 3) = Real.sqrt (P.k : ℝ) := by
    rw [hcarrier]
    congr 1
    push_cast
    ring
  have h2pow : (2 : ℝ) ^ (tripledOf E).carrier.card = (2 : ℝ) ^ (3 * P.k) := by rw [hcarrier]
  rw [hsqrt, h2pow] at hC
  have hnum := Condition39.lemma515_step_error_le P (q₁ := q₁)
  linarith [hAB, hC, hD, hnum]

/-- **Lemma 5.15 of TR26-179.**  Assume Condition 3.9 and `q₁ ≤ 6 ℓ₁ 4^{ℓ₁}`.  For a supported
Alice-table `F`, a Bob-table `G`, a tripled set `E ∈ 𝓔(H,k)` and advice `A_in ∈ (𝔽₂^E)^{q₁}`,

`ℙ_{(U₁,U₂) ∼ 𝒢(𝔽₂^E, ℓ₂)}[F[E,A_in,U₁] = F[E,A_in,U₂] ≠ nil] ≥ Vrf_{F,G}(E,A_in,*,*,*)² - 2^{-ℓ₂}`.

In words: an Alice-table that, together with `G`, verifies often must pass the Grassmann
*equality test* of Theorem 3.3 with noticeable probability.

`hF` is the condition of the `SupportedAlice` section: without it the statement is false,
because the right-hand side compares whole ambient answer matrices while `Vrf` sees only
`matProj E'`.  Restricting to supported tables costs nothing
(`value_game2a_le_of_forall_supported_tables`), and it is what Step 2 of the paper's proof
silently uses: from `F[E,A_in,U₁] ≠ F[E,A_in,U₂]` it produces unit vectors `x, y` with
`(F[E,A_in,U₁] - F[E,A_in,U₂])(x ⊗ y) = 1` and then needs `supp(x) ∪ supp(y) ⊆ E'` for some
`E' ⊆ E` — which is impossible when the difference lives off `E`, and which Proposition 5.5
(`prob_subset_cond_midJoint_ge`) requires through its hypothesis `S ⊆ E.carrier`. -/
theorem grassmannEqualityTest_ge {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k)) :
    vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in ^ 2
        - (2 : ℝ) ^ (-(P.ell₂ : ℝ))
      ≤ finsetProb (grEdgeAmbient (tripledOf E).carrier P.ell₂)
          (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
            F.entry (E, A_in, p.1) ≠ none) := by
  classical
  -- the two non-degeneracy facts: `1 ≤ ℓ₂` and `ℓ₂ + 1 ≤ |E| = 3k`
  have hell1 : 1 ≤ P.ell₂ := by
    have h1000 := Condition39.thousand_le_ell₂ P
    have h : (1 : ℝ) ≤ (P.ell₂ : ℝ) := by linarith
    exact_mod_cast h
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hcard : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hSc : P.ell₂ + 1 ≤ (tripledOf E).carrier.card := by rw [hcard]; omega
  -- Steps 1-3 of the paper, up to the pair inside `U'`
  have hbr := vrfIn_sq_le_avg_grPairsIn P hq₁ F G hF E A_in
  -- the pair average against the Grassmann-edge probability
  have hb := avg_grPairsIn_le (tripledOf E).carrier P.ell₂ hell1 hSc
    (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧ F.entry (E, A_in, p.1) ≠ none)
  -- Condition 3.9 absorbs the three error terms
  have hnum := Condition39.lemma515_error_le P hq₁
  linarith

end Lemma515

/-! ## §5.3.2, Lemma 5.16: invoking the Grassmann decoding theorem -/

section Lemma516

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- The set `𝓕(E, A_in, A_mid)` of Step 1 of the proof of Lemma 5.19 of TR26-179: the
NAE-satisfying symmetric bilinear forms of rank at most `2q₂+1` that the Alice-table `F` returns
with conditional probability at least `2^{-ℓ₂²}` on questions `(E, A_in, U)` drawn from `𝒟_mid`
conditioned on `(E, A_in, A_mid)`.

This is also exactly the object whose nonemptiness Lemma 5.16 asserts: "there exists an
NAE-satisfying symmetric bilinear map `f_A` of rank at most `2q₂+1` satisfying
`ℙ[F[E,A_in,U] = f_A | E, A_in, A] ≥ 2^{-ℓ₂²}`". -/
def goodForms (F : AliceTable H k q₁) (E : EdgeChoice H k)
    (A_in : Fin q₁ → F2Vec (VertexIndex V k)) (A : Fin q₂ → F2Vec (VertexIndex V k)) :
    Set (MatAnswer V k) :=
  {f | IsSymm (bilinOfMat f) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat f) ∧
    bilinRank (bilinOfMat f) ≤ 2 * q₂ + 1 ∧
    (2 : ℝ) ^ (-((ℓ₂ : ℝ) ^ 2))
      ≤ midCond H k ℓ₂ q₁ q₂ β hβ (fun w => F.entry (aliceQ w) = some f)
          (fun w => w.1 = E ∧ w.2.1 = A_in ∧ w.2.2.1 = A)}

variable {H k ℓ₂ q₁ q₂ β hβ}

/-- **The counting step of Step 3 of the proof of Lemma 5.16 of TR26-179**: if `q + 1 ≤ |S|`, then
`ℙ_{A ∈ (𝔽₂^S)^{q}}[dim span(A) = q] ≥ 1/4`.

The paper writes only "clearly equal to"; the bound is the `W = ⊥` case of the greedy union bound
`prob_finrank_sup_aux` (Equation (C.5)), which gives the sharper `1 - 2^{q-|S|}`, at least `1/2`
as soon as `|S| ≥ q + 1`. -/
theorem prob_finrank_spanOf_eq_ge_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (q : ℕ) (hq : q + 1 ≤ S.card) :
    (1 : ℝ) / 4 ≤ (Probability.FDist.iid (uniformCoord S) q).prob
      (fun A : Fin q → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A) = q) := by
  classical
  have haux := prob_finrank_sup_aux S (⊥ : Submodule (ZMod 2) (F2Vec ι)) q
  have hbot : Module.finrank (ZMod 2) ↥(⊥ : Submodule (ZMod 2) (F2Vec ι)) = 0 := finrank_bot _ _
  have hev : ∀ A : Fin q → F2Vec ι,
      (Module.finrank (ZMod 2) ↥((⊥ : Submodule (ZMod 2) (F2Vec ι)) ⊔ spanOf A)
          = Module.finrank (ZMod 2) ↥(⊥ : Submodule (ZMod 2) (F2Vec ι)) + q)
        ↔ (Module.finrank (ZMod 2) ↥(spanOf A) = q) := by
    intro A
    rw [bot_sup_eq, hbot, Nat.zero_add]
  rw [Probability.FDist.prob_congr _ hev, hbot, Nat.zero_add] at haux
  refine le_trans ?_ haux
  have hpow : (2 : ℝ) ^ q / 2 ^ S.card ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    have : (2 : ℝ) ^ (q + 1) ≤ 2 ^ S.card :=
      pow_le_pow_right₀ (by norm_num) hq
    calc (2 : ℝ) ^ q * 2 = 2 ^ (q + 1) := by rw [pow_succ]
      _ ≤ 2 ^ S.card := this
      _ = 1 * 2 ^ S.card := by ring
  linarith

/-- The uniform law on a `Finset` computes `finsetProb`. -/
theorem prob_uniformOnFinset {X : Type*} [Fintype X] [DecidableEq X] (s : Finset X)
    (hs : s.Nonempty) (Ev : X → Prop) [DecidablePred Ev] :
    (uniformOnFinset s hs).prob Ev = finsetProb s Ev := by
  classical
  rw [finsetProb_eq_card_div]
  unfold Probability.FDist.prob Probability.FDist.probNNReal uniformOnFinset
  have hstep : ∀ x : X, (if Ev x then (if x ∈ s then ((s.card : NNReal))⁻¹ else 0) else 0)
      = (if x ∈ s.filter Ev then ((s.card : NNReal))⁻¹ else 0) := by
    intro x
    by_cases h1 : Ev x <;> by_cases h2 : x ∈ s <;> simp [h1, h2, Finset.mem_filter]
  simp only [hstep]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [div_eq_mul_inv]

/-- **The counting half of Step 3 of the proof of Lemma 5.16 of TR26-179** ("abundance of good
`A`'s").  For a uniform tuple `A ∈ (𝔽₂^S)^{ℓ'}`, the chance that `span(A₂) + span(A)` has full
dimension *and* lands in a prescribed set `G` of subspaces is at least a quarter of the density of
`G` inside `{U ∈ Gr(𝔽₂^S, q₂+ℓ') | span(A₂) ⊆ U}`.

The conditional law of `span(A₂) + span(A)` given full dimension is *exactly* uniform on that
window (`map_cond_uniform_eq_uniformOnFinset`), so this is the chain rule together with the
`ℙ[full dimension] ≥ ¼` supplied by `hquarter`. -/
theorem prob_iid_good_span_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (q₂ ℓ' : ℕ) (A₂ : Fin q₂ → F2Vec ι)
    (hA₂mem : ∀ j, A₂ j ∈ coordSubspace S)
    (hA₂ : Module.finrank (ZMod 2) (spanOf A₂) = q₂)
    (hle : q₂ + ℓ' ≤ S.card)
    (hne : (grContaining S (q₂ + ℓ') (spanOf A₂)).Nonempty)
    (hquarter : (1 : ℝ) / 4 ≤ (Probability.FDist.iid (uniformCoord S) ℓ').prob
      (fun A : Fin ℓ' → F2Vec ι => Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ'))
    (G : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    (1 : ℝ) / 4 * finsetProb (grContaining S (q₂ + ℓ') (spanOf A₂)) G
      ≤ (Probability.FDist.iid (uniformCoord S) ℓ').prob
          (fun A : Fin ℓ' → F2Vec ι =>
            Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ' ∧
              G (spanOf A₂ ⊔ spanOf A)) := by
  classical
  have hH : (Probability.FDist.iid (uniformCoord S) ℓ').probNNReal
      (fun A : Fin ℓ' → F2Vec ι =>
        Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ') ≠ 0 :=
    Probability.FDist.probNNReal_ne_zero_of_prob_pos _ _ (by linarith)
  have huni := map_cond_uniform_eq_uniformOnFinset S q₂ ℓ' A₂ hA₂mem hA₂ hle hH hne
  have hcond := congrArg
    (fun μ : FDist (Submodule (ZMod 2) (F2Vec ι)) => μ.prob G) huni
  simp only [Probability.FDist.prob_map_preimage, prob_uniformOnFinset] at hcond
  rw [Probability.FDist.cond_prob_eq] at hcond
  have hFpos : 0 < (Probability.FDist.iid (uniformCoord S) ℓ').prob
      (fun A : Fin ℓ' → F2Vec ι =>
        Module.finrank (ZMod 2) ↥(spanOf A₂ ⊔ spanOf A) = q₂ + ℓ') := by linarith
  have hfp : 0 ≤ finsetProb (grContaining S (q₂ + ℓ') (spanOf A₂)) G := finsetProb_nonneg _ _
  rw [div_eq_iff (ne_of_gt hFpos)] at hcond
  nlinarith [hcond, hFpos, hfp]

/-- Every tuple in the support of `⊗^n uniformCoord S` lies in `𝔽₂^S`. -/
theorem mem_coordSubspace_of_iid_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    {n : ℕ} {A : Fin n → F2Vec ι} (hA : (Probability.FDist.iid (uniformCoord S) n).p A ≠ 0) :
    ∀ t, A t ∈ coordSubspace S := by
  classical
  rw [iid_uniformCoord_apply] at hA
  by_cases h : ∀ t, SupportedIn S (A t)
  · exact fun t => supportedIn_iff.1 (h t)
  · rw [if_neg h] at hA; exact absurd rfl hA

/-- **Step 3 of the proof of Lemma 5.16 of TR26-179, the `q₂ = 0` instance of
`prob_iid_good_span_ge`.**  If `q + 1 ≤ |S|` and `Gr(𝔽₂^S, q)` is nonempty, then for a uniform
tuple `A ∈ (𝔽₂^S)^{q}` the chance that `A` is a basis of a subspace in `G` is at least a quarter of
the density of `G` in `Gr(𝔽₂^S, q)`.  The membership clause `∀ j, A j ∈ 𝔽₂^S` holds on the whole
support; it is included in the event because Step 2 needs it as a hypothesis. -/
theorem prob_iid_span_mem_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (q : ℕ)
    (hq : q + 1 ≤ S.card) (hne : (grAmbient S q).Nonempty)
    (G : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    (1 : ℝ) / 4 * finsetProb (grAmbient S q) G
      ≤ (Probability.FDist.iid (uniformCoord S) q).prob
          (fun A : Fin q → F2Vec ι => (∀ j, A j ∈ coordSubspace S) ∧
            Module.finrank (ZMod 2) ↥(spanOf A) = q ∧ G (spanOf A)) := by
  classical
  have hbot : spanOf (fun i : Fin 0 => Fin.elim0 i : Fin 0 → F2Vec ι) = ⊥ := by
    rw [spanOf, show Set.range (fun i : Fin 0 => Fin.elim0 i : Fin 0 → F2Vec ι)
      = (∅ : Set (F2Vec ι)) from Set.range_eq_empty _]
    exact Submodule.span_empty
  have hsup : ∀ A : Fin q → F2Vec ι,
      spanOf (fun i : Fin 0 => Fin.elim0 i : Fin 0 → F2Vec ι) ⊔ spanOf A = spanOf A := by
    intro A; rw [hbot, bot_sup_eq]
  have hgr : grContaining S (0 + q)
      (spanOf (fun i : Fin 0 => Fin.elim0 i : Fin 0 → F2Vec ι)) = grAmbient S q := by
    rw [hbot, Nat.zero_add]
    ext U
    simp only [grContaining, grAmbient, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, bot_le⟩⟩
  have hquarter : (1 : ℝ) / 4 ≤ (Probability.FDist.iid (uniformCoord S) q).prob
      (fun A : Fin q → F2Vec ι =>
        Module.finrank (ZMod 2)
          ↥(spanOf (fun i : Fin 0 => Fin.elim0 i : Fin 0 → F2Vec ι) ⊔ spanOf A) = 0 + q) := by
    refine le_trans (prob_finrank_spanOf_eq_ge_quarter S q hq) (le_of_eq ?_)
    exact prob_congr' _ _ _ _ _ fun A => by rw [hsup A, Nat.zero_add]
  have hmain := prob_iid_good_span_ge S 0 q (fun i : Fin 0 => Fin.elim0 i)
    (fun j => Fin.elim0 j) (by rw [hbot]; exact finrank_bot _ _) (by omega)
    (by rw [hgr]; exact hne) hquarter G
  rw [hgr] at hmain
  refine le_trans hmain ?_
  refine FDist.prob_mono_of_support _ fun A hA hev => ?_
  obtain ⟨h1, h2⟩ := hev
  rw [hsup A, Nat.zero_add] at h1
  rw [hsup A] at h2
  exact ⟨mem_coordSubspace_of_iid_ne_zero S hA, h1, h2⟩

/-- If a uniform probability is positive, the event is realised somewhere on the ground set. -/
theorem exists_mem_of_finsetProb_pos {α : Type*} (s : Finset α) (P : α → Prop)
    (h : 0 < finsetProb s P) : ∃ a ∈ s, P a := by
  classical
  by_contra hcon
  push_neg at hcon
  have hemp : s.filter P = ∅ := Finset.filter_eq_empty_iff.2 hcon
  rw [finsetProb, hemp] at h
  simp at h

/-! ### The `(E, A_in, A_mid, U)`-disintegration of `𝒟_mid`

Steps 2 and 3 of the proof of Lemma 5.16 both condition `𝒟_mid` on the tripled set `E` together
with some of `(A_in, A_mid)` and then read a *marginal* — the law of `U` in Step 2, the law of
`A_mid` in Step 3.  Both marginals are marginals of `𝒥_mid(E, q₁, q₂, β, ℓ₂)`: the extra vector
`x` of Definition 5.7 enters only through `U'`, and the tripled set enters only through the
uniform first stage of `dMid`.  `midProb_fix_marginal` is that statement.  Its conditional form
`midCond_fix_eq_midJoint` is used in Step 2; Step 3 uses `midCond_fix_in_eq_outer`, which further
identifies the `(A_in, A_mid)`-marginal with that of `𝒥_out`. -/

/-- **The `(A_in, A_mid, U)`-marginal mass of `𝒟_mid` at a fixed tripled set.**  An event that
pins `E = E₀` and otherwise reads only `(A_in, A_mid, U)` has `𝒟_mid`-mass equal to the uniform
weight of `E₀` times its `𝒥_mid(E₀, q₁, q₂, β, ℓ₂)`-mass. -/
theorem midProb_fix_marginal (E₀ : EdgeChoice H k)
    (R : (Fin q₁ → F2Vec (VertexIndex V k)) → (Fin q₂ → F2Vec (VertexIndex V k)) →
      Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ R w.2.1 w.2.2.1 w.2.2.2.1)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
            (fun z => R z.2.1 z.2.2.1 z.2.2.2) := by
  classical
  unfold midProb
  rw [dMid, Probability.FDist.prob_bind, Finset.sum_eq_single E₀]
  · congr 1
    rw [Probability.FDist.prob_bind, prob_eq_sum_mul_ite]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [Probability.FDist.prob_map_preimage]
    exact prob_const' _ _ _ (R z.2.1 z.2.2.1 z.2.2.2)
      fun _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro E _ hE
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_bind]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_map_preimage]
    exact prob_eq_zero' _ _ _ fun x hx => hE hx.1
  · intro h; exact absurd (Finset.mem_univ E₀) h

/-- **The conditional form of `midProb_fix_marginal`.**  Conditioning `𝒟_mid` on `E = E₀` together
with `(A_in, A_mid) = (a₁, A₂)` and then reading a function of `U` is the same as conditioning
`𝒥_mid(E₀, q₁, q₂, β, ℓ₂)` on `(A_in, A_mid) = (a₁, A₂)` and reading the same function of its `U`,
provided that event has positive `𝒥_mid`-mass (`hpos`).

Step 2 of the proof of Lemma 5.16 needs this in order to apply Proposition 5.4, which is stated for
`𝒥_mid` rather than for `𝒟_mid`.

The conditioning event is written out concretely rather than through a predicate variable, because
Proposition 5.4 (`tv_midCond_subspace_le`) writes it that way too: with `open scoped Classical` a
quantified predicate elaborates its `Decidable` argument as `Classical.propDecidable` and a
concrete conjunction as `instDecidableAnd`, and `FDist.cond` *carries* that argument, so the two
`cond`s would be different terms. -/
theorem midCond_fix_eq_midJoint (E₀ : EdgeChoice H k)
    (a₁ : Fin q₁ → F2Vec (VertexIndex V k)) (A₂ : Fin q₂ → F2Vec (VertexIndex V k))
    (Tgt : Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) [iT : DecidablePred Tgt]
    (hpos : (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).probNNReal
      (fun z => z.2.1 = a₁ ∧ z.2.2.1 = A₂) ≠ 0) :
    midCond H k ℓ₂ q₁ q₂ β hβ (fun w => Tgt w.2.2.2.1)
        (fun w => w.1 = E₀ ∧ w.2.1 = a₁ ∧ w.2.2.1 = A₂)
      = @Probability.FDist.prob _ _ (((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).cond
          (fun z => z.2.1 = a₁ ∧ z.2.2.1 = A₂) hpos).map (fun z => z.2.2.2)) Tgt iT := by
  classical
  have hcpos : (0 : ℝ) < ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ) := by
    have : (0 : NNReal) < (Probability.FDist.uniform (EdgeChoice H k)).p E₀ := by
      rw [Probability.FDist.uniform_apply]
      positivity
    exact_mod_cast this
  have hdpos : 0 < (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
      (fun z => z.2.1 = a₁ ∧ z.2.2.1 = A₂) := by
    have := (NNReal.coe_pos
      (r := (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).probNNReal
        (fun z => z.2.1 = a₁ ∧ z.2.2.1 = A₂))).2 (pos_iff_ne_zero.2 hpos)
    simpa [Probability.FDist.prob] using this
  -- numerator and denominator, both through `midProb_fix_marginal`
  have hden : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ w.2.1 = a₁ ∧ w.2.2.1 = A₂)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
            (fun z => z.2.1 = a₁ ∧ z.2.2.1 = A₂) := by
    refine Eq.trans (midProb_fix_marginal E₀ (fun a A _ => a = a₁ ∧ A = A₂)) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  have hnum : midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (w.1 = E₀ ∧ w.2.1 = a₁ ∧ w.2.2.1 = A₂) ∧ Tgt w.2.2.2.1)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob
            (fun z => (z.2.1 = a₁ ∧ z.2.2.1 = A₂) ∧ Tgt z.2.2.2) := by
    rw [midProb_congr (Ev' := fun w => w.1 = E₀ ∧ ((w.2.1 = a₁ ∧ w.2.2.1 = A₂) ∧ Tgt w.2.2.2.1))
      fun w => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩]
    refine Eq.trans (midProb_fix_marginal E₀ (fun a A U => (a = a₁ ∧ A = A₂) ∧ Tgt U)) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ)
    (fun w => Tgt w.2.2.2.1) (fun w => w.1 = E₀ ∧ w.2.1 = a₁ ∧ w.2.2.1 = A₂)
  rw [hden, hnum] at hmul
  rw [Probability.FDist.prob_map_preimage, Probability.FDist.cond_prob_eq, eq_div_iff (ne_of_gt hdpos)]
  nlinarith [hmul, hcpos, hdpos]

/-- **Remark 5.3 in probability form**: an event of `(A_in, A_mid)` alone has the same mass under
`𝒥_mid(E, q₁, q₂, β, ℓ)` as under `𝒥_out(E, q₁, q₂, β)`, because `𝒥_mid` *is* `𝒥_out` followed by a
kernel that leaves `(E', A_in, A_mid)` alone. -/
theorem midJoint_prob_advice {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Tripled ι)
    (q₁ q₂ ℓ : ℕ) (β : NNReal) (hβ : β ≤ 1)
    (R : (Fin q₁ → F2Vec ι) → (Fin q₂ → F2Vec ι) → Prop) :
    (midJoint E q₁ q₂ β hβ ℓ).prob (fun z => R z.2.1 z.2.2.1)
      = (outerJoint E q₁ q₂ β hβ).prob (fun T => R T.2.1 T.2.2) := by
  classical
  rw [midJoint, Probability.FDist.prob_bind, prob_eq_sum_mul_ite]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  rw [Probability.FDist.prob_map_preimage]
  exact prob_const' _ _ _ (R T.2.1 T.2.2) fun _ => Iff.rfl

/-- The `(A_in, A_mid)`-marginal of `𝒟_mid` at a fixed tripled set, through `𝒥_out`. -/
theorem midProb_fix_outer (E₀ : EdgeChoice H k)
    (R : (Fin q₁ → F2Vec (VertexIndex V k)) → (Fin q₂ → F2Vec (VertexIndex V k)) → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ R w.2.1 w.2.2.1)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (outerJoint (tripledOf E₀) q₁ q₂ β hβ).prob (fun T => R T.2.1 T.2.2) := by
  refine Eq.trans (midProb_fix_marginal E₀ (fun a A _ => R a A)) ?_
  congr 1
  exact midJoint_prob_advice _ _ _ _ _ _ _

/-- **The conditional form of `midProb_fix_outer`.**  Conditioning `𝒟_mid` on `(E, A_in)` and
reading the middle advice `A_mid` is conditioning `𝒥_out(E, q₁, q₂, β)` on `A_in` and reading its
own advice tuple — which is exactly what Proposition 4.8 (`outerCond_tv_advice_le`) controls. -/
theorem midCond_fix_in_eq_outer (E₀ : EdgeChoice H k) (a₁ : Fin q₁ → F2Vec (VertexIndex V k))
    (Tgt : (Fin q₂ → F2Vec (VertexIndex V k)) → Prop) [iT : DecidablePred Tgt]
    (hpos : (outerJoint (tripledOf E₀) q₁ q₂ β hβ).probNNReal (fun T => T.2.1 = a₁) ≠ 0) :
    midCond H k ℓ₂ q₁ q₂ β hβ (fun w => Tgt w.2.2.1) (fun w => w.1 = E₀ ∧ w.2.1 = a₁)
      = @Probability.FDist.prob _ _ (((outerJoint (tripledOf E₀) q₁ q₂ β hβ).cond
          (fun T => T.2.1 = a₁) hpos).map (fun T => T.2.2)) Tgt iT := by
  classical
  have hcpos : (0 : ℝ) < ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ) := by
    have : (0 : NNReal) < (Probability.FDist.uniform (EdgeChoice H k)).p E₀ := by
      rw [Probability.FDist.uniform_apply]
      positivity
    exact_mod_cast this
  have hdpos : 0 < (outerJoint (tripledOf E₀) q₁ q₂ β hβ).prob (fun T => T.2.1 = a₁) := by
    have := (NNReal.coe_pos
      (r := (outerJoint (tripledOf E₀) q₁ q₂ β hβ).probNNReal (fun T => T.2.1 = a₁))).2
      (pos_iff_ne_zero.2 hpos)
    simpa [Probability.FDist.prob] using this
  have hden : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => w.1 = E₀ ∧ w.2.1 = a₁)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (outerJoint (tripledOf E₀) q₁ q₂ β hβ).prob (fun T => T.2.1 = a₁) := by
    refine Eq.trans (midProb_fix_outer E₀ (fun a _ => a = a₁)) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  have hnum : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (w.1 = E₀ ∧ w.2.1 = a₁) ∧ Tgt w.2.2.1)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * (outerJoint (tripledOf E₀) q₁ q₂ β hβ).prob
            (fun T => T.2.1 = a₁ ∧ Tgt T.2.2) := by
    rw [midProb_congr (Ev' := fun w => w.1 = E₀ ∧ (w.2.1 = a₁ ∧ Tgt w.2.2.1))
      fun w => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩]
    refine Eq.trans (midProb_fix_outer E₀ (fun a A => a = a₁ ∧ Tgt A)) ?_
    congr 1
    exact prob_dec_irrel _ _ _ _
  have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (β := β) (hβ := hβ)
    (fun w => Tgt w.2.2.1) (fun w => w.1 = E₀ ∧ w.2.1 = a₁)
  rw [hden, hnum] at hmul
  rw [Probability.FDist.prob_map_preimage, Probability.FDist.cond_prob_eq, eq_div_iff (ne_of_gt hdpos)]
  nlinarith [hmul, hcpos, hdpos]

/-- A point of the support witnesses its event.  The `Decidable` instance is explicit, as in
`prob_congr'`. -/
theorem point_le_prob {α : Type*} [Fintype α] (μ : FDist α) (Ev : α → Prop)
    (iE : DecidablePred Ev) {w : α} (hw : Ev w) : ((μ.p w : NNReal) : ℝ) ≤ @Probability.FDist.prob α _ μ Ev iE :=
  by
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  have h : μ.p w ≤ ∑ a, if Ev a then μ.p a else 0 :=
    le_trans (le_of_eq (if_pos hw).symm)
      (Finset.single_le_sum (f := fun a => if Ev a then μ.p a else 0)
        (fun a _ => by positivity) (Finset.mem_univ w))
  exact_mod_cast h

/-- Monotonicity of `midCond` in the target, on the support of `𝒟_mid`.  Step 3 of the proof of
Lemma 5.16 needs exactly this: the implication "`A` spans a good zoom-in ⇒ `𝓕(E, A_in, A)` is
nonempty" is available only at tuples the conditional law actually charges. -/
theorem midCond_mono_of_support {Tgt Tgt' Ev : MidSample H k q₁ q₂ → Prop}
    (h : ∀ w, (dMid H k ℓ₂ q₁ q₂ β hβ).p w ≠ 0 → Ev w → Tgt' w → Tgt w) :
    midCond H k ℓ₂ q₁ q₂ β hβ Tgt' Ev ≤ midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev := by
  classical
  unfold midCond
  split
  · exact le_refl 0
  · rename_i hz
    refine FDist.prob_mono_of_support _ fun w hw hT => ?_
    have hEv : Ev w := by
      by_contra hc
      exact hw (FDist.cond_apply_of_not_mem _ _ hz hc)
    have hp : (dMid H k ℓ₂ q₁ q₂ β hβ).p w ≠ 0 := by
      intro hc
      exact hw (by rw [FDist.cond_apply_of_mem _ _ hz hEv, hc, zero_div])
    exact h w hp hEv hT

/-- A positive conditional probability certifies a non-null condition.  This is how Lemma 5.16
escapes the null-conditioning convention: its hypothesis `Vrf(E, A_in, *, *, *) ≥ 2^{-q₂/3} > 0`
already says that `(E, A_in)` has positive `𝒟_mid`-mass. -/
theorem midProb_ne_zero_of_midCond_pos {Tgt Ev : MidSample H k q₁ q₂ → Prop}
    (h : 0 < midCond H k ℓ₂ q₁ q₂ β hβ Tgt Ev) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev ≠ 0 := by
  classical
  unfold midCond at h
  split at h
  · exact absurd h (lt_irrefl 0)
  · rename_i hz
    unfold midProb Probability.FDist.prob
    simpa using hz

/-- The conditioning event of Step 2 of Lemma 5.16 is non-null wherever `𝒟_mid` charges a matching
sample; this is what lets `midCond_fix_eq_midJoint` be applied inside `midCond_mono_of_support`. -/
theorem midJoint_probNNReal_ne_zero_of_dMid {E₀ : EdgeChoice H k}
    {a : Fin q₁ → F2Vec (VertexIndex V k)} {A : Fin q₂ → F2Vec (VertexIndex V k)}
    {w : MidSample H k q₁ q₂} (hw : (dMid H k ℓ₂ q₁ q₂ β hβ).p w ≠ 0)
    (h1 : w.1 = E₀) (h2 : w.2.1 = a) (h3 : w.2.2.1 = A) :
    (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).probNNReal (fun z => z.2.1 = a ∧ z.2.2.1 = A)
      ≠ 0 := by
  classical
  intro hzero
  have hz : (midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).prob (fun z => z.2.1 = a ∧ z.2.2.1 = A) = 0 := by
    unfold Probability.FDist.prob
    rw [hzero]
    simp
  have hmar := midProb_fix_marginal (ℓ₂ := ℓ₂) (β := β) (hβ := hβ) E₀
    (fun a' A' _ => a' = a ∧ A' = A)
  have hmar0 : midProb H k ℓ₂ q₁ q₂ β hβ (fun w' => w'.1 = E₀ ∧ (w'.2.1 = a ∧ w'.2.2.1 = A))
      = 0 := by
    rw [hmar]
    exact mul_eq_zero_of_right _ ((prob_dec_irrel _ _ _ _).trans hz)
  have hpt : ((dMid H k ℓ₂ q₁ q₂ β hβ).p w : ℝ)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w' => w'.1 = E₀ ∧ (w'.2.1 = a ∧ w'.2.2.1 = A)) :=
    point_le_prob _ _ _ ⟨h1, h2, h3⟩
  rw [hmar0] at hpt
  have : ((dMid H k ℓ₂ q₁ q₂ β hβ).p w : ℝ) = 0 := le_antisymm hpt (by positivity)
  exact hw (by exact_mod_cast this)

/-- **The numeric transition of Equation (5.7) of TR26-179**:
`2^{-C₃q₂²} · 2^{-ℓ₂(q₂+1)} ≥ 2^{1-ℓ₂²}`, at the level of exponents.

"Where we used Condition 3.9 in the last transition": here it is `ℓ₂ ≥ 1000` together with the
constant-linkage hypothesis `hell₂`, which gives `q₂ + 1 ≤ ℓ₂ - 7 - 2C₃q₂²`. -/
theorem eq57_exponent_le {C C₃ : ℝ} (P : Condition39 C) (hC₃ : 0 < C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ)) :
    (1 : ℝ) - (P.ell₂ : ℝ) ^ 2
      ≤ -C₃ * (P.q₂ : ℝ) ^ 2 - (P.ell₂ : ℝ) * ((P.q₂ : ℝ) + 1) := by
  have hell : (1000 : ℝ) ≤ (P.ell₂ : ℝ) := Condition39.thousand_le_ell₂ P
  have hCq : (0 : ℝ) ≤ C₃ * (P.q₂ : ℝ) ^ 2 := by positivity
  have h1 : (P.q₂ : ℝ) + 1 ≤ (P.ell₂ : ℝ) - 7 - 2 * C₃ * (P.q₂ : ℝ) ^ 2 := by linarith
  have h2 : (P.ell₂ : ℝ) * ((P.q₂ : ℝ) + 1)
      ≤ (P.ell₂ : ℝ) * ((P.ell₂ : ℝ) - 7 - 2 * C₃ * (P.q₂ : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : C₃ * (P.q₂ : ℝ) ^ 2 ≤ (P.ell₂ : ℝ) * (2 * C₃ * (P.q₂ : ℝ) ^ 2) := by nlinarith
  nlinarith [h2, h3, hell]

/-- **Lemma B.5 and Equation (5.6) at one zoom-in.**  Let `F` be a supported Alice-table, let
`Q ≤ W ≤ 𝔽₂^E` with `dim Q = q₂`, `dim W = |E| - q₂` and `q₂ + 2 ≤ ℓ₂`, and suppose
`F[E, A_in, U] = s` for at least an `η` fraction of the `U ∈ Gr(𝔽₂^E, ℓ₂)` with `Q ⊆ U ⊆ W`, where
`η > 2^{4-(ℓ₂-q₂)/2}` and `2^{1-ℓ₂²} ≤ η 2^{-ℓ₂(q₂+1)}`.  Then `s` is symmetric, NAE-satisfying, of
rank at most `2q₂+1` (Lemma B.5, `bilinRank_le_of_finsetProb_gt_coord`), and `F` returns `s` on at
least a `2^{1-ℓ₂²}` fraction of the `U ⊇ Q` (Equation (5.6), `finsetProb_le_zoomOut_ge`). -/
theorem goodForm_of_dense_zoom.{u} {C : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ} {H : Hypergraph3 V}
    (F : AliceTable H P.k q₁) (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (Q W : Submodule (ZMod 2) (F2Vec (VertexIndex V P.k))) (s : MatAnswer V P.k)
    (η : ℝ) (hqell : P.q₂+2 ≤ P.ell₂)
    (hQW : Q ≤ W) (hWS : W ≤ coordSubspace (tripledOf E).carrier)
    (hQrk : Module.finrank (ZMod 2) Q=P.q₂)
    (hWrk : Module.finrank (ZMod 2) W=(tripledOf E).carrier.card-P.q₂)
    (hagree : η ≤ finsetProb (zoomAmbient P.ell₂ Q W) (fun U => F.entry (E,A_in,U)=some s))
    (hthreshold : (2 : ℝ)^(4-((P.ell₂ : ℝ)-(P.q₂ : ℝ))/2) < η)
    (hexp : (2 : ℝ)^(1-(P.ell₂ : ℝ)^2) ≤ η*(2 : ℝ)^(-(P.ell₂ : ℝ)*((P.q₂ : ℝ)+1))) :
    IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
    bilinRank (bilinOfMat s) ≤ 2*P.q₂+1 ∧
    (2 : ℝ)^(1-(P.ell₂ : ℝ)^2) ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
      (fun U => F.entry (E,A_in,U)=some s) := by
  classical
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hcard : (tripledOf E).carrier.card = 3*P.k := Tripled.card_carrier
  have hqS : P.q₂+P.ell₂ ≤ (tripledOf E).carrier.card := by rw [hcard]; omega
  have hQS : Q ≤ coordSubspace (tripledOf E).carrier := hQW.trans hWS
  have hcodim : Module.finrank (ZMod 2) W + P.q₂ = (tripledOf E).carrier.card := by
    rw [hWrk]; omega
  have hℓW : P.ell₂ ≤ Module.finrank (ZMod 2) W := by rw [hWrk]; omega
  have hQ2 : Module.finrank (ZMod 2) Q + 2 ≤ P.ell₂ := by omega
  -- a witness `U` in the window with `F[E, A_in, U] = s`
  have hpos : 0 < finsetProb (zoomAmbient P.ell₂ Q W)
      (fun U => F.entry (E, A_in, U) = some s) :=
    lt_of_lt_of_le (lt_trans (by positivity) hthreshold) hagree
  obtain ⟨U₀, hU₀mem, hU₀⟩ := exists_mem_of_finsetProb_pos _ _ hpos
  have hspec := F.entry_spec (E, A_in, U₀) s hU₀
  obtain ⟨hsymm, hnae, -⟩ := hspec
  -- `s` is supported on `E`, so Lemma B.5 (relative form) applies
  have hsupp : matProj (tripledOf E).carrier s = s := hF (E, A_in, U₀) s hU₀
  have hrk1 : (2 : ℝ) ^ ((4 : ℝ) - ((P.ell₂ : ℝ) - (Module.finrank (ZMod 2) Q : ℝ)) / 2)
      < finsetProb (zoomAmbient P.ell₂ Q W) (fun U => bilinRankOn U (bilinOfMat s) ≤ 1) := by
    have hmono : finsetProb (zoomAmbient P.ell₂ Q W) (fun U => F.entry (E, A_in, U) = some s)
        ≤ finsetProb (zoomAmbient P.ell₂ Q W) (fun U => bilinRankOn U (bilinOfMat s) ≤ 1) :=
      finsetProb_mono _ _ _ fun U _ hU => (F.entry_spec (E, A_in, U) s hU).2.2
    have hthr := hthreshold
    rw [hQrk]
    linarith
  have hrank : bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 := by
    have := bilinRank_le_of_finsetProb_gt_coord (tripledOf E).carrier P.ell₂ P.q₂ Q W
      hQW hWS hQ2 hℓW hcodim s hsupp hrk1
    omega
  -- Equation (5.6) removes the zoom-out
  refine ⟨hsymm, hnae, hrank, ?_⟩
  have hzoom : zoomAmbient P.ell₂ Q W
      = (grContaining (tripledOf E).carrier P.ell₂ Q).filter (fun U => U ≤ W) :=
    zoomAmbient_eq_filter _ P.ell₂ Q W hWS
  have hchain := finsetProb_filter_mul_le (grContaining (tripledOf E).carrier P.ell₂ Q)
    (fun U => U ≤ W) (fun U => F.entry (E, A_in, U) = some s)
  rw [← hzoom] at hchain
  have h56 := finsetProb_le_zoomOut_ge (tripledOf E).carrier P.ell₂ P.q₂ Q W hQW hWS hQS hQrk
    hcodim (by omega) (by rw [hcard]; omega)
  have hmul : η * (2 : ℝ) ^ (-(P.ell₂ : ℝ) * ((P.q₂ : ℝ) + 1))
      ≤ finsetProb (zoomAmbient P.ell₂ Q W) (fun U => F.entry (E, A_in, U) = some s)
        * finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q) (fun U => U ≤ W) :=
    mul_le_mul hagree h56 (by positivity) (finsetProb_nonneg _ _)
  linarith

/-- **Step 1 of the proof of Lemma 5.16 of TR26-179, i.e. Equation (5.7).**  Assume Condition 3.9,
Theorem 3.3 with a constant `C₃ > 0` (`h₃₃`) and the constant link `hell₂`, and let `(F, G)` be a
supported Alice-table and a Bob-table with `Vrf_{F,G}(E, A_in, *, *, *) ≥ 2^{-q₂/3}`.  Then for at
least a `2^{-q₂-ℓ₂²}` fraction of the zoom-ins `Q ∈ Gr(𝔽₂^E, q₂)` there is an NAE-satisfying
symmetric bilinear form `h_Q` of rank at most `2q₂+1` with

`ℙ_{U ∈ Gr(𝔽₂^E, ℓ₂)}[F[E, A_in, U] = h_Q | Q ⊆ U] ≥ 2^{1-ℓ₂²}`.

The three inputs are Lemma 5.15 (`grassmannEqualityTest_ge`) through the numeric entry condition
`two_rpow_four_sub_le`, Theorem 3.3 (`h₃₃`), and Lemma B.5 with Equation (5.6), applied at each
zoom-in by `goodForm_of_dense_zoom`. -/
theorem prob_goodZoomIn_ge.{u} {C C₃ : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (hVrf : (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
      ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in) :
    (2 : ℝ) ^ (-(P.q₂ : ℝ) - (P.ell₂ : ℝ) ^ 2)
      ≤ finsetProb (grAmbient (tripledOf E).carrier P.q₂) (fun Q =>
          ∃ s : MatAnswer V P.k,
            IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
            bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
            (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
              ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
                  (fun U => F.entry (E, A_in, U) = some s)) := by
  classical
  -- Natural-number consequences of `hell₂` and Table 1
  have hq8 : (P.q₂ : ℝ) + 8 < (P.ell₂ : ℝ) := by nlinarith [sq_nonneg ((P.q₂ : ℝ)), hC₃]
  have hq8' : P.q₂ + 8 < P.ell₂ := by exact_mod_cast hq8
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hcard : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hqS : P.q₂ + P.ell₂ ≤ (tripledOf E).carrier.card := by rw [hcard]; omega
  have hq1ell : P.q₂ + 1 ≤ P.ell₂ := by omega
  -- Step 1a: the Grassmann equality test (Lemma 5.15 plus `two_rpow_four_sub_le`)
  have h515 := grassmannEqualityTest_ge P hq₁ F G hF E A_in
  have hsq : (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 3)
      ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in ^ 2 := by
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3) := by positivity
    have : (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
        = (2 : ℝ) ^ (-2 * (P.q₂ : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    rw [← this, sq]
    exact mul_le_mul hVrf hVrf hnn (le_trans hnn hVrf)
  have htest : (2 : ℝ) ^ ((4 : ℝ) - (P.q₂ : ℝ))
      ≤ finsetProb (grEdgeAmbient (tripledOf E).carrier P.ell₂)
          (fun p => F.entry (E, A_in, p.1) = F.entry (E, A_in, p.2) ∧
            F.entry (E, A_in, p.1) ≠ none) := by
    have hnum := two_rpow_four_sub_le P
    linarith
  -- Step 1b: Theorem 3.3
  have h33 := h₃₃ (tripledOf E).carrier P.ell₂ P.q₂ (MatAnswer V P.k)
    (fun U => F.entry (E, A_in, U)) hqS hq1ell htest
  refine le_trans h33 (finsetProb_mono _ _ _ ?_)
  rintro Q hQ ⟨s, W, hQW, hWS, hWrk, hagree⟩
  have hQrk := (mem_grAmbient.1 hQ).2
  refine ⟨s,goodForm_of_dense_zoom P F hF E A_in Q W s _ (by omega)
    hQW hWS hQrk hWrk hagree (bilinB5_threshold_lt P hell₂) ?_⟩
  rw [← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [eq57_exponent_le P hC₃ hell₂])

/-- **Step 2 of the proof of Lemma 5.16 of TR26-179** ("a good zoom-in translates to a good
advice tuple").  If the middle advice `A` is a basis of a zoom-in `Q = span(A)` for which
Equation (5.7) supplies a form `s`, then `s ∈ 𝓕(E, A_in, A)`.

Proposition 5.4 (`tv_midCond_subspace_le`) replaces the `𝒟_mid`-conditional law of `U` given
`(E, A_in, A)` — which `midCond_fix_eq_midJoint` identifies with the corresponding `𝒥_mid`
conditional — by the uniform law on `{U ∈ Gr(𝔽₂^E, ℓ₂) | span(A) ⊆ U}`, at a total-variation cost
of at most `2^{-2ℓ₂²}` (`Condition39.four_pow_beta_sqrt_le` and
`Condition39.two_pow_ell₂_div_le`).  That leaves `2^{1-ℓ₂²} - 2^{-2ℓ₂²} ≥ 2^{-ℓ₂²}`, which is the
threshold `goodForms` records.

`hpos` is the non-degeneracy of the conditioning event; Step 3 supplies it through
`midJoint_probNNReal_ne_zero_of_dMid`, i.e. only at tuples `𝒟_mid` actually charges. -/
theorem goodForms_nonempty_of_good_span {C : ℝ} (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (A : Fin P.q₂ → F2Vec (VertexIndex V P.k))
    (hAmem : ∀ j, A j ∈ coordSubspace (tripledOf E).carrier)
    (hArk : Module.finrank (ZMod 2) (spanOf A) = P.q₂)
    (hpos : (midJoint (tripledOf E) q₁ P.q₂ (betaNN P) (betaNN_le_one P) P.ell₂).probNNReal
      (fun z => z.2.1 = A_in ∧ z.2.2.1 = A) ≠ 0)
    (s : MatAnswer V P.k)
    (hsym : IsSymm (bilinOfMat s)) (hnae : NAESatisfyingBilin (tripledOf E) (bilinOfMat s))
    (hrank : bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1)
    (hagree : (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
      ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf A))
          (fun U => F.entry (E, A_in, U) = some s)) :
    (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F E A_in A).Nonempty := by
  classical
  refine ⟨s, hsym, hnae, hrank, ?_⟩
  -- the window is nonempty, because `F` returns `s` somewhere on it
  have hposf : 0 < finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf A))
      (fun U => F.entry (E, A_in, U) = some s) := lt_of_lt_of_le (by positivity) hagree
  obtain ⟨U₀, hU₀mem, -⟩ := exists_mem_of_finsetProb_pos _ _ hposf
  have hne : (grContaining (tripledOf E).carrier P.ell₂ (spanOf A)).Nonempty := ⟨U₀, hU₀mem⟩
  -- parameter inequalities from Table 1
  have hcard : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hq₂ℓ : P.q₂ ≤ P.ell₂ := by exact_mod_cast P.q₂_le_ell₂
  have hβcoe : ((betaNN P : NNReal) : ℝ) = P.β := rfl
  -- the identification of the conditional law of `U`
  have hbridge := midCond_fix_eq_midJoint (ℓ₂ := P.ell₂) (β := betaNN P)
    (hβ := betaNN_le_one P) E A_in A
    (fun U => F.entry (E, A_in, U) = some s) hpos
  have hcong : midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => F.entry (aliceQ w) = some s)
        (fun w => w.1 = E ∧ w.2.1 = A_in ∧ w.2.2.1 = A)
      = midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => F.entry (E, A_in, w.2.2.2.1) = some s)
        (fun w => w.1 = E ∧ w.2.1 = A_in ∧ w.2.2.1 = A) :=
    midCond_congr _ _ _ fun w hw => by simp only [aliceQ, hw.1, hw.2.1]
  -- Proposition 5.4
  have htv := tv_midCond_subspace_le (tripledOf E) q₁ P.q₂ P.ell₂ (betaNN P)
    (betaNN_le_one P) (betaNN_lt_one P)
    (by rw [hβcoe]; exact Condition39.four_pow_beta_le_one P hq₁) hq₂ℓ (by omega)
    A_in A hAmem hArk hpos hne
  have hsqrt : Real.sqrt (((tripledOf E).carrier.card : ℝ) / 3) = Real.sqrt (P.k : ℝ) := by
    rw [hcard]; congr 1; push_cast; ring
  rw [hsqrt, hβcoe, hcard] at htv
  have herr : (4 : ℝ) ^ (q₁ + P.ell₂) * P.β * Real.sqrt (P.k : ℝ)
      + (2 : ℝ) ^ P.ell₂ / (2 : ℝ) ^ (3 * P.k) ≤ (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) := by
    have h1 := Condition39.four_pow_beta_sqrt_le P hq₁
    have h2 := Condition39.two_pow_ell₂_div_le P
    have hhalf : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) + (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1)
        = (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) := by
      rw [← two_mul, show (-2 * (P.ell₂ : ℝ) ^ 2 - 1) = (-2 * (P.ell₂ : ℝ) ^ 2) + (-1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 1, Real.rpow_one]
      ring
    linarith
  -- the uniform comparison
  have hcmp : (uniformOnFinset (grContaining (tripledOf E).carrier P.ell₂ (spanOf A)) hne).prob
        (fun U => F.entry (E, A_in, U) = some s)
      - (((midJoint (tripledOf E) q₁ P.q₂ (betaNN P) (betaNN_le_one P) P.ell₂).cond
          (fun z => z.2.1 = A_in ∧ z.2.2.1 = A) hpos).map (fun z => z.2.2.2)).prob
        (fun U => F.entry (E, A_in, U) = some s)
      ≤ FDist.tv (uniformOnFinset (grContaining (tripledOf E).carrier P.ell₂ (spanOf A)) hne)
          (((midJoint (tripledOf E) q₁ P.q₂ (betaNN P) (betaNN_le_one P) P.ell₂).cond
            (fun z => z.2.1 = A_in ∧ z.2.2.1 = A) hpos).map (fun z => z.2.2.2)) :=
    FDist.prob_sub_le_tv _ _ _
  rw [FDist.tv_comm] at hcmp
  rw [prob_uniformOnFinset] at hcmp
  rw [hcong, hbridge]
  have hdrop : (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg ((P.ell₂ : ℝ))])
  have hsplit : (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
      = 2 * (2 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) := by
    rw [show (1 : ℝ) - (P.ell₂ : ℝ) ^ 2 = 1 + -((P.ell₂ : ℝ) ^ 2) by ring,
      Real.rpow_add (by norm_num)]
    norm_num
  linarith

-- Proof outline for Lemma 5.16 of TR26-179.
-- Step 1 (Grassmann decoding, `prob_goodZoomIn_ge`): Lemma 5.15 and
--   `Vrf(E,A_in,*,*,*) ≥ 2^{-q₂/3}` give equality-test passing probability `≥ 2^{4-q₂}`, so
--   Theorem 3.3 yields a family `𝒬 ⊆ Gr(𝔽₂^E, q₂)` of zoom-ins of density `2^{-q₂-ℓ₂²}`, each
--   with a zoom-out `W_Q` of codimension `q₂` and a form `h_Q` of agreement `≥ 2^{-C₃ q₂²}` on the
--   window.  Lemma B.5 then gives `rank h_Q ≤ 2q₂+1`, and Equation (5.6),
--   `ℙ[U ⊆ W_Q | Q ⊆ U] ≥ 2^{-ℓ₂(q₂+1)}`, removes the zoom-out to give Equation (5.7)
--   (`goodForm_of_dense_zoom`).
-- Step 2 (a good `Q` gives a good `A`, `goodForms_nonempty_of_good_span`): Proposition 5.4
--   transfers Equation (5.8) from a uniform `U ⊇ span(A)` to the conditional law of `U` under
--   `𝒟_mid`.
-- Step 3 (abundance of good `A`'s, `prob_goodForms_nonempty_cond_ge_of_goodZoom`): the bound
--   `prob_iid_span_mem_ge` (`ℙ_A[dim span(A) = q₂] ≥ 1/4` times the density of `𝒬`) and
--   Proposition 4.8 (`outerCond_tv_advice_le`), transferred to `𝒟_mid` by
--   `midCond_fix_in_eq_outer`.
-- The hypothesis `hell₂ : q₂ + 8 + 2 C₃ q₂² < ℓ₂` of Lemma 5.16 is the condition under which
-- Theorem 3.3's agreement `2^{-C₃ q₂²}` exceeds Lemma B.5's threshold `2^{4-(ℓ₂-q₂)/2}`
-- (`bilinB5_threshold_lt`); see the module docstring.
/-- **Steps 2 and 3 of the proof of Lemma 5.16 of TR26-179**: Equation (5.7) at `(E, A_in)`
(`h57`) implies the conclusion of Lemma 5.16, namely that `𝓕(E, A_in, A)` is nonempty with
conditional probability at least `4^{-ℓ₂²}` given `(E, A_in)`.  `hmidpos` is the non-degeneracy
of the conditioning event. -/
theorem prob_goodForms_nonempty_cond_ge_of_goodZoom.{u} {C : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (hmidpos : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
      (fun w => w.1=E ∧ w.2.1=A_in) ≠ 0)
    (h57 : (2 : ℝ)^(-(P.q₂ : ℝ)-(P.ell₂ : ℝ)^2) ≤
      finsetProb (grAmbient (tripledOf E).carrier P.q₂) (fun Q =>
        ∃ s : MatAnswer V P.k, IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
          bilinRank (bilinOfMat s) ≤ 2*P.q₂+1 ∧
          (2 : ℝ)^(1-(P.ell₂ : ℝ)^2) ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
            (fun U => F.entry (E,A_in,U)=some s))) :
    (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2))
      ≤ midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F E A_in w.2.2.1).Nonempty)
          (fun w => w.1 = E ∧ w.2.1 = A_in) := by
  classical
  -- parameter inequalities from Table 1
  have hcard : (tripledOf E).carrier.card = 3 * P.k := Tripled.card_carrier
  have hkℓ : P.ell₂ ≤ P.k := by exact_mod_cast Condition39.ell₂_le_k P
  have hq₂ℓ : P.q₂ ≤ P.ell₂ := by exact_mod_cast P.q₂_le_ell₂
  have hkpos : 0 < P.k := P.k_pos
  have hβcoe : ((betaNN P : NNReal) : ℝ) = P.β := rfl
  -- Step 1 (Equation (5.7)): a positive-density family of good zoom-ins
  have hposQ : 0 < finsetProb (grAmbient (tripledOf E).carrier P.q₂) (fun Q =>
      ∃ s : MatAnswer V P.k,
        IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
        bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
        (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
          ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
              (fun U => F.entry (E, A_in, U) = some s)) :=
    lt_of_lt_of_le (by positivity) h57
  obtain ⟨Q₀, hQ₀, -⟩ := exists_mem_of_finsetProb_pos _ _ hposQ
  have hneQ : (grAmbient (tripledOf E).carrier P.q₂).Nonempty := ⟨Q₀, hQ₀⟩
  have hOuterPos : (outerJoint (tripledOf E) q₁ P.q₂ (betaNN P)
      (betaNN_le_one P)).probNNReal (fun T => T.2.1 = A_in) ≠ 0 := by
    intro hz
    refine hmidpos ?_
    refine Eq.trans (midProb_fix_outer (ℓ₂ := P.ell₂) E (fun a _ => a = A_in)) ?_
    exact mul_eq_zero_of_right _ (prob_eq_zero_of_probNNReal_eq_zero _ _ _ _ hz)
  -- Step 3, counting half
  have hcount := prob_iid_span_mem_ge (tripledOf E).carrier P.q₂ (by omega) hneQ
    (fun Q => ∃ s : MatAnswer V P.k,
      IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
      bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
      (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
        ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
            (fun U => F.entry (E, A_in, U) = some s))
  -- Step 3, transport to the true conditional law of `A_mid` (Proposition 4.8)
  have hmono4 : (4 : ℝ) ^ (q₁ + P.q₂) ≤ (4 : ℝ) ^ (q₁ + P.ell₂) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega)
  have hθ48 : (4 : ℝ) ^ (q₁ + P.q₂) * ((betaNN P : NNReal) : ℝ) ≤ 1 := by
    rw [hβcoe]
    nlinarith [Condition39.four_pow_beta_le_one P hq₁, P.β_pos, hmono4]
  have htv48 := outerCond_tv_advice_le (tripledOf E) q₁ P.q₂ (betaNN P) (betaNN_le_one P)
    (betaNN_lt_one P) hθ48 A_in hOuterPos
  have hsqrt : Real.sqrt (((tripledOf E).carrier.card : ℝ) / 3) = Real.sqrt (P.k : ℝ) := by
    rw [hcard]; congr 1; push_cast; ring
  rw [hsqrt, hβcoe] at htv48
  have herr48 : (4 : ℝ) ^ (q₁ + P.q₂) * P.β * Real.sqrt (P.k : ℝ)
      ≤ (2 : ℝ) ^ (-2 * (P.ell₂ : ℝ) ^ 2 - 1) :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmono4 P.β_pos.le) (Real.sqrt_nonneg _))
      (Condition39.four_pow_beta_sqrt_le P hq₁)
  -- transfer to `𝒟_mid`
  have hbridge := midCond_fix_in_eq_outer (ℓ₂ := P.ell₂) (β := betaNN P)
    (hβ := betaNN_le_one P) E A_in
    (fun A : Fin P.q₂ → F2Vec (VertexIndex V P.k) =>
      (∀ j, A j ∈ coordSubspace (tripledOf E).carrier) ∧
        Module.finrank (ZMod 2) ↥(spanOf A) = P.q₂ ∧
        ∃ s : MatAnswer V P.k,
          IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
          bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
          (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
            ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf A))
                (fun U => F.entry (E, A_in, U) = some s)) hOuterPos
  have hcmp := FDist.prob_sub_le_tv
    (Probability.FDist.iid (uniformCoord (tripledOf E).carrier) P.q₂)
    (((outerJoint (tripledOf E) q₁ P.q₂ (betaNN P) (betaNN_le_one P)).cond
      (fun T => T.2.1 = A_in) hOuterPos).map (fun T => T.2.2))
    (fun A : Fin P.q₂ → F2Vec (VertexIndex V P.k) =>
      (∀ j, A j ∈ coordSubspace (tripledOf E).carrier) ∧
        Module.finrank (ZMod 2) ↥(spanOf A) = P.q₂ ∧
        ∃ s : MatAnswer V P.k,
          IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
          bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
          (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
            ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf A))
                (fun U => F.entry (E, A_in, U) = some s))
  rw [FDist.tv_comm] at hcmp
  -- realign the `Decidable` instance of the counting bound with the one `hcmp` carries
  have hcount' : (1 : ℝ) / 4 *
        finsetProb (grAmbient (tripledOf E).carrier P.q₂) (fun Q =>
          ∃ s : MatAnswer V P.k,
            IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
            bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
            (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
              ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ Q)
                  (fun U => F.entry (E, A_in, U) = some s))
      ≤ (Probability.FDist.iid (uniformCoord (tripledOf E).carrier) P.q₂).prob
          (fun A : Fin P.q₂ → F2Vec (VertexIndex V P.k) =>
            (∀ j, A j ∈ coordSubspace (tripledOf E).carrier) ∧
              Module.finrank (ZMod 2) ↥(spanOf A) = P.q₂ ∧
              ∃ s : MatAnswer V P.k,
                IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
                bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
                (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
                  ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf A))
                      (fun U => F.entry (E, A_in, U) = some s)) :=
    le_trans hcount (le_of_eq (prob_dec_irrel _ _ _ _))
  -- Step 2: on the support of `𝒟_mid`, a good advice tuple makes `𝓕(E, A_in, A)` nonempty
  have hlift : midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => (∀ j, w.2.2.1 j ∈ coordSubspace (tripledOf E).carrier) ∧
          Module.finrank (ZMod 2) ↥(spanOf w.2.2.1) = P.q₂ ∧
          ∃ s : MatAnswer V P.k,
            IsSymm (bilinOfMat s) ∧ NAESatisfyingBilin (tripledOf E) (bilinOfMat s) ∧
            bilinRank (bilinOfMat s) ≤ 2 * P.q₂ + 1 ∧
            (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2)
              ≤ finsetProb (grContaining (tripledOf E).carrier P.ell₂ (spanOf w.2.2.1))
                  (fun U => F.entry (E, A_in, U) = some s))
        (fun w => w.1 = E ∧ w.2.1 = A_in)
      ≤ midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F E A_in w.2.2.1).Nonempty)
          (fun w => w.1 = E ∧ w.2.1 = A_in) := by
    refine midCond_mono_of_support fun w hw hEv hGA => ?_
    obtain ⟨hmem, hrk, s, hs1, hs2, hs3, hs4⟩ := hGA
    exact goodForms_nonempty_of_good_span P hq₁ F E A_in w.2.2.1 hmem hrk
      (midJoint_probNNReal_ne_zero_of_dMid hw hEv.1 hEv.2 rfl) s hs1 hs2 hs3 hs4
  have hfinal := Condition39.four_rpow_neg_le P
  rw [hbridge] at hlift
  linarith [hcount', hcmp, htv48, herr48, h57, hlift, hfinal]


/-- **Lemma 5.16 of TR26-179.**  Assume Condition 3.9.  Let `F` be a supported Alice-table and `G`
a Bob-table, and let `E ∈ 𝓔(H,k)` and `A_in ∈ (𝔽₂^E)^{q₁}` satisfy
`Vrf_{F,G}(E, A_in, *, *, *) ≥ 2^{-q₂/3}`.  Then with probability at least `4^{-ℓ₂²}` over
`(E, A_in, A, *, *, *) ∼ 𝒟_mid` conditioned on `E` and `A_in`, the set `𝓕(E, A_in, A)` of
NAE-satisfying symmetric bilinear forms of rank at most `2q₂+1` that `F` returns with conditional
probability at least `2^{-ℓ₂²}` is nonempty.

`C₃ > 0` is the absolute constant of Theorem 3.3 (`Theorem33At`), and `hell₂` is the paper's
"`C` sufficiently large": Step 1 of the proof combines the decoding agreement `2^{-C₃ q₂²}` with
Lemma B.5, whose threshold is `2^{4-(ℓ₂-q₂)/2}`, so `ℓ₂` must dominate `2 C₃ q₂²`.  Table 1's
`ℓ₂ ≥ C q₂²` alone does not give this; see the module docstring.

`hF` is the condition of the `SupportedAlice` section: without it the statement is false,
because `goodForms` asks for the *ambient* rank bound `bilinRank (bilinOfMat f) ≤ 2q₂+1`
while `IsAliceEntry` constrains an answer matrix only on `E × E`.  Restricting to supported tables
costs nothing (`value_game2a_le_of_forall_supported_tables`), and it is what makes `h_Q` a form on
`𝔽₂^E ⊗ 𝔽₂^E`, so that the rank Lemma B.5 bounds is the rank `goodForms` records. -/
theorem prob_goodForms_nonempty_cond_ge.{u} {C C₃ : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (E : EdgeChoice H P.k) (A_in : Fin q₁ → F2Vec (VertexIndex V P.k))
    (hVrf : (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
      ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in) :
    (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2))
      ≤ midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F E A_in w.2.2.1).Nonempty)
          (fun w => w.1 = E ∧ w.2.1 = A_in) := by
  exact prob_goodForms_nonempty_cond_ge_of_goodZoom P hq₁ F E A_in
    (midProb_ne_zero_of_midCond_pos (lt_of_lt_of_le (by positivity) hVrf))
    (prob_goodZoomIn_ge P hq₁ hC₃ h₃₃ hell₂ F G hF E A_in hVrf)

end Lemma516

/-! ## §5.3.3, Definition 5.17 and Proposition 5.18: `η`-pruning -/

section Pruning

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- **Definition 5.17 of TR26-179**: the `η`-pruning of `(F, G)`.  Alice's table keeps its entry
at a question `y = (E, A_in, U)` whose conditional success probability `Vrf_{F,G}(E, A_in, U, *, *)`
(`vrfQ`) is at least `η`, and answers `nil` elsewhere.  Bob's table is not changed by the pruning,
so only the Alice half is defined. -/
def pruneTable (F : AliceTable H k q₁) (G : BobTable V k q₁) (η : ℝ) : AliceTable H k q₁ where
  entry y := if η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y then F.entry y else none
  entry_spec := by
    intro y f hf
    by_cases h : η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y
    · rw [if_pos h] at hf
      exact F.entry_spec y f hf
    · rw [if_neg h] at hf
      exact absurd hf (by simp)

variable {H k ℓ₂ q₁ q₂ β hβ}

@[simp] theorem pruneTable_entry (F : AliceTable H k q₁) (G : BobTable V k q₁) (η : ℝ)
    (y : AliceQ2a H k q₁) :
    (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η).entry y
      = if η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y then F.entry y else none := rfl

/-- The `η`-pruning keeps a sub-table of `F`, so it inherits `SupportedAlice`. -/
theorem supportedAlice_pruneTable (F : AliceTable H k q₁) (G : BobTable V k q₁) (η : ℝ)
    (hF : SupportedAlice F) :
    SupportedAlice (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) := by
  intro y f hf
  rw [pruneTable_entry] at hf
  by_cases h : η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y
  · rw [if_pos h] at hf; exact hF y f hf
  · rw [if_neg h] at hf; exact absurd hf (by simp)

/-- On a question the pruning keeps, the pruned table verifies exactly when the original does. -/
theorem vrf_pruneTable_iff (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ}
    {w : MidSample H k q₁ q₂} (h : η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G (aliceQ w)) :
    Vrf (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) G w ↔ Vrf F G w := by
  unfold Vrf
  rw [pruneTable_entry, if_pos h]

/-- On a question the pruning drops, the pruned table never verifies. -/
theorem not_vrf_pruneTable (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ}
    {w : MidSample H k q₁ q₂} (h : ¬ η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G (aliceQ w)) :
    ¬ Vrf (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) G w := by
  rintro ⟨f, g, hf, -, -⟩
  rw [pruneTable_entry, if_neg h] at hf
  exact absurd hf (by simp)

/-- Every non-`nil` entry of the `η`-pruned table has conditional success probability at least
`η` — for the pruned pair `(F', G)` itself, which is the form §5.3.3 uses. -/
theorem vrfQ_pruneTable_ge (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ}
    (y : AliceQ2a H k q₁)
    (hy : (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η).entry y ≠ none) :
    η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) G y := by
  classical
  by_cases h : η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y
  · have hcongr : vrfQ H k ℓ₂ q₁ q₂ β hβ (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) G y
        = vrfQ H k ℓ₂ q₁ q₂ β hβ F G y := by
      unfold vrfQ
      refine midCond_congr _ _ _ fun w hw => ?_
      exact vrf_pruneTable_iff F G (by rw [hw]; exact h)
    rw [hcongr]; exact h
  · rw [pruneTable_entry, if_neg h] at hy
    exact absurd rfl hy

end Pruning

/-! ### Generic fiberwise averaging

Both Proposition 5.18 and the Markov step (5.9) of Lemma 5.19 have the same shape: an event is
compared with another one fiber by fiber over an auxiliary observable, with a slack `η` per
fiber. -/

section Fiberwise

variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

/-- The fibers of an observable partition the mass. -/
theorem sum_prob_fibers (μ : FDist α) (key : α → γ) :
    ∑ g : γ, μ.prob (fun a => key a = g) = 1 := by
  classical
  have h := FourToOne.Middle.prob_eq_sum_fibers μ (fun _ => True) key
  have h1 : μ.prob (fun _ : α => True) = 1 := FDist.prob_true μ
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Probability.FDist.prob_congr _ fun a => ⟨fun hh => ⟨trivial, hh⟩, fun hh => hh.2⟩

/-- **Fiberwise comparison with slack.**  If on every fiber of `key` the event `P` is dominated by
`R` plus `η` times the fiber mass, then `ℙ[P] ≤ ℙ[R] + η`. -/
theorem prob_le_of_fiberwise (μ : FDist α) (P R : α → Prop) (key : α → γ) {η : ℝ}
    (h : ∀ g : γ, μ.prob (fun a => P a ∧ key a = g)
        ≤ μ.prob (fun a => R a ∧ key a = g) + η * μ.prob (fun a => key a = g)) :
    μ.prob P ≤ μ.prob R + η := by
  classical
  rw [FourToOne.Middle.prob_eq_sum_fibers μ P key,
    FourToOne.Middle.prob_eq_sum_fibers μ R key]
  calc ∑ g : γ, μ.prob (fun a => P a ∧ key a = g)
      ≤ ∑ g : γ, (μ.prob (fun a => R a ∧ key a = g) + η * μ.prob (fun a => key a = g)) :=
        Finset.sum_le_sum fun g _ => h g
    _ = (∑ g : γ, μ.prob (fun a => R a ∧ key a = g))
          + η * ∑ g : γ, μ.prob (fun a => key a = g) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ g : γ, μ.prob (fun a => R a ∧ key a = g)) + η := by
        rw [sum_prob_fibers μ key, mul_one]

end Fiberwise

section FiberwiseMid

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]
variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- `prob_le_of_fiberwise` for `midProb`, the probability under `𝒟_mid`. -/
theorem midProb_le_of_fiberwise (P R : MidSample H k q₁ q₂ → Prop)
    (key : MidSample H k q₁ q₂ → γ) {η : ℝ}
    (h : ∀ g : γ, midProb H k ℓ₂ q₁ q₂ β hβ (fun w => P w ∧ key w = g)
        ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => R w ∧ key w = g)
          + η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g)) :
    midProb H k ℓ₂ q₁ q₂ β hβ P ≤ midProb H k ℓ₂ q₁ q₂ β hβ R + η := by
  unfold midProb at h ⊢
  refine prob_le_of_fiberwise _ P R key fun g => ?_
  have hg := h g
  convert hg using 4

/-- `Hardness.FourToOne.Middle.prob_inter_ge_of_fiberwise` for `midProb`, the probability under
`𝒟_mid`: if `c · ℙ[Ev ∧ key = g] ≤ ℙ[Ev ∧ key = g ∧ Tgt]` on every fiber, then
`c · ℙ[Ev] ≤ ℙ[Ev ∧ Tgt]`. -/
theorem midProb_inter_ge_of_fiberwise (Ev Tgt : MidSample H k q₁ q₂ → Prop)
    (key : MidSample H k q₁ q₂ → γ) {c : ℝ}
    (h : ∀ g : γ, c * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ key w = g)
        ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Ev w ∧ key w = g) ∧ Tgt w)) :
    c * midProb H k ℓ₂ q₁ q₂ β hβ Ev
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Ev w ∧ Tgt w) := by
  unfold midProb at h ⊢
  have hkey := FourToOne.Middle.prob_inter_ge_of_fiberwise
    (dMid H k ℓ₂ q₁ q₂ β hβ) Ev Tgt key (fun g => by
      have hg := h g
      convert hg using 4)
  convert hkey using 4

end FiberwiseMid

/-! ### Proposition 5.18 -/

section Prop518

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- **Proposition 5.18 of TR26-179.**  `η`-pruning drops the success probability of the pair of
tables by at most `η`: `Vrf_{F',G} ≥ Vrf_{F,G} - η`.

The proof is the paper's: fiber over Alice's question.  On a kept question the two tables verify
on exactly the same samples; on a dropped one the original verifies with conditional probability
below `η`, so it contributes at most `η` times the mass of the fiber. -/
theorem vrfProb_pruneTable_ge (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ}
    (hη : 0 ≤ η) :
    vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) F G - η
      ≤ vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ)
          (pruneTable H k ℓ₂ q₁ q₂ β hβ F G η) G := by
  classical
  set F' := pruneTable H k ℓ₂ q₁ q₂ β hβ F G η with hF'
  have key : ∀ y : AliceQ2a H k q₁,
      midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ aliceQ w = y)
        ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F' G w ∧ aliceQ w = y)
          + η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = y) := by
    intro y
    by_cases hy : η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y
    · have heq : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ aliceQ w = y)
          = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F' G w ∧ aliceQ w = y) :=
        midProb_congr fun w => by
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨(vrf_pruneTable_iff F G (by rw [h2]; exact hy)).2 h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨(vrf_pruneTable_iff F G (by rw [h2]; exact hy)).1 h1, h2⟩
      have hnn : 0 ≤ η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = y) :=
        mul_nonneg hη (midProb_nonneg _)
      rw [heq]; linarith
    · have hzero : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F' G w ∧ aliceQ w = y) = 0 :=
        midProb_eq_zero fun w hw =>
          not_vrf_pruneTable F G (by rw [hw.2]; exact hy) hw.1
      have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) (Vrf F G)
        (fun w : MidSample H k q₁ q₂ => aliceQ w = y)
      have hswap : midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => aliceQ w = y ∧ Vrf F G w)
          = midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => Vrf F G w ∧ aliceQ w = y) :=
        midProb_congr fun w => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hswap] at hmul
      have hbound : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ aliceQ w = y)
          ≤ η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = y) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right ((not_le.mp hy).le) (midProb_nonneg _)
      rw [hzero]; linarith
  have hfib : midProb H k ℓ₂ q₁ q₂ β hβ (Vrf F G)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (Vrf F' G) + η :=
    midProb_le_of_fiberwise (Vrf F G) (Vrf F' G) (fun w => aliceQ w) key
  rw [vrfProb_eq_midProb, vrfProb_eq_midProb]
  linarith

end Prop518

/-! ### The Markov step, Equation (5.9) -/

section Markov

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- **Equation (5.9) of TR26-179** (the footnote-2 Markov step).  If `Vrf_{F,G} ≥ 2η` then the
tuple `(E, A_in)` has `Vrf_{F,G}(E, A_in, *, *, *) ≥ η` with probability at least `η`.

Indeed, fibering over `(E, A_in)`, the fibers with small conditional value contribute at most
`η`, and the rest contribute at most their total mass. -/
theorem prob_vrfIn_ge (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ} (hη : 0 ≤ η)
    (h : 2 * η ≤ vrfProb (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) F G) :
    η ≤ midProb H k ℓ₂ q₁ q₂ β hβ
      (fun w => η ≤ vrfIn H k ℓ₂ q₁ q₂ β hβ F G w.1 w.2.1) := by
  classical
  set R : MidSample H k q₁ q₂ → Prop :=
    fun w => η ≤ vrfIn H k ℓ₂ q₁ q₂ β hβ F G w.1 w.2.1 with hR
  set key : MidSample H k q₁ q₂ → EdgeChoice H k × (Fin q₁ → F2Vec (VertexIndex V k)) :=
    fun w => (w.1, w.2.1) with hkey
  have step : ∀ g, midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ key w = g)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => R w ∧ key w = g)
        + η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) := by
    intro g
    have hiff : ∀ w : MidSample H k q₁ q₂, key w = g ↔ (w.1 = g.1 ∧ w.2.1 = g.2) := by
      intro w
      constructor
      · intro hw; exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    by_cases hg : η ≤ vrfIn H k ℓ₂ q₁ q₂ β hβ F G g.1 g.2
    · have hsub : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ key w = g)
          ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => R w ∧ key w = g) := by
        refine midProb_mono fun w hw => ⟨?_, hw.2⟩
        have hw2 := (hiff w).1 hw.2
        simp only [hR]
        rw [hw2.1, hw2.2]
        exact hg
      have hnn : 0 ≤ η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) :=
        mul_nonneg hη (midProb_nonneg _)
      linarith
    · have hmul := midCond_mul_prob (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) (Vrf F G)
        (fun w : MidSample H k q₁ q₂ => w.1 = g.1 ∧ w.2.1 = g.2)
      have hden : midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => w.1 = g.1 ∧ w.2.1 = g.2)
          = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) :=
        midProb_congr fun w => (hiff w).symm
      have hnum : midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => (w.1 = g.1 ∧ w.2.1 = g.2) ∧ Vrf F G w)
          = midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ key w = g) :=
        midProb_congr fun w => by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, (hiff w).2 h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨(hiff w).1 h2, h1⟩
      rw [hden, hnum] at hmul
      have hbound : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Vrf F G w ∧ key w = g)
          ≤ η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => key w = g) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right ((not_le.mp hg).le) (midProb_nonneg _)
      have hnn : 0 ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => R w ∧ key w = g) :=
        midProb_nonneg _
      linarith
  have hfib : midProb H k ℓ₂ q₁ q₂ β hβ (Vrf F G)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ R + η :=
    midProb_le_of_fiberwise (Vrf F G) R key step
  rw [vrfProb_eq_midProb] at h
  linarith

end Markov

/-! ### Equation (5.10): abundance of good advice -/

section Eq510

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Equation (5.10) at a general threshold `θ > 0`: if every `(E, A_in)` with
`Vrf_{F,G}(E, A_in, *, *, *) ≥ θ` satisfies the conclusion of Lemma 5.16 (`hcond`) and
`Vrf_{F,G} ≥ 2θ`, then `𝓕(E, A_in, A_mid) ≠ ∅` with probability at least `4^{-ℓ₂²} θ` under
`𝒟_mid`.  This is the Markov step (5.9) combined with Lemma 5.16. -/
theorem prob_goodForms_nonempty_ge_of_cond.{u} {C : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (θ : ℝ) (hθ : 0 < θ)
    (hcond : ∀ E A_in, θ ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G E A_in →
      (4 : ℝ)^(-(P.ell₂ : ℝ)^2) ≤ midCond H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F E A_in w.2.2.1).Nonempty)
        (fun w => w.1=E ∧ w.2.1=A_in))
    (hVrf : (2*θ)
      ≤ vrfProb (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F G) :
    (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * θ
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F w.1 w.2.1 w.2.2.1).Nonempty) := by
  classical
  let η : ℝ := θ
  set c : ℝ := (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) with hc
  set Ev : MidSample H P.k q₁ P.q₂ → Prop :=
    fun w => η ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G w.1 w.2.1 with hEv
  set Good : MidSample H P.k q₁ P.q₂ → Prop :=
    fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
      F w.1 w.2.1 w.2.2.1).Nonempty with hGood
  have hηpos : (0 : ℝ) < η := hθ
  -- Markov (5.9)
  have hMarkov : η ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Ev := by
    refine prob_vrfIn_ge F G hηpos.le ?_
    exact hVrf
  -- the fiberwise application of Lemma 5.16
  set key : MidSample H P.k q₁ P.q₂ →
      EdgeChoice H P.k × (Fin q₁ → F2Vec (VertexIndex V P.k)) := fun w => (w.1, w.2.1) with hkey
  have hfib : ∀ g,
      c * midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ev w ∧ key w = g)
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (Ev w ∧ key w = g) ∧ Good w) := by
    intro g
    have hiff : ∀ w : MidSample H P.k q₁ P.q₂, key w = g ↔ (w.1 = g.1 ∧ w.2.1 = g.2) := by
      intro w
      constructor
      · intro hw; exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    by_cases hg : η ≤ vrfIn H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G g.1 g.2
    · -- on this fiber, `Ev` is automatic, and Lemma 5.16 applies
      have h516 := hcond g.1 g.2 hg
      have hstep := prob_inter_ge_of_midCond_ge (ℓ₂ := P.ell₂) (q₂ := P.q₂)
        (hβ := betaNN_le_one P) h516
      have hleft : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w => Ev w ∧ key w = g)
          = midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w : MidSample H P.k q₁ P.q₂ => w.1 = g.1 ∧ w.2.1 = g.2) :=
        midProb_congr fun w => by
          constructor
          · rintro ⟨-, h2⟩; exact (hiff w).1 h2
          · intro hw
            refine ⟨?_, (hiff w).2 hw⟩
            simp only [hEv]; rw [hw.1, hw.2]; exact hg
      have hright : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w : MidSample H P.k q₁ P.q₂ => (w.1 = g.1 ∧ w.2.1 = g.2) ∧
              (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
                F g.1 g.2 w.2.2.1).Nonempty)
          ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            (fun w => (Ev w ∧ key w = g) ∧ Good w) := by
        refine midProb_mono fun w hw => ?_
        obtain ⟨⟨h1, h2⟩, h3⟩ := hw
        refine ⟨⟨?_, (hiff w).2 ⟨h1, h2⟩⟩, ?_⟩
        · simp only [hEv]; rw [h1, h2]; exact hg
        · simp only [hGood]; rw [h1, h2]; exact h3
      rw [hleft]
      exact le_trans hstep hright
    · have hzero : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ev w ∧ key w = g) = 0 := by
        refine midProb_eq_zero fun w hw => ?_
        obtain ⟨h1, h2⟩ := hw
        obtain ⟨he, ha⟩ := (hiff w).1 h2
        simp only [hEv] at h1
        rw [he, ha] at h1
        exact hg h1
      rw [hzero, mul_zero]
      exact midProb_nonneg _
  have hkey : c * midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Ev
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ev w ∧ Good w) :=
    midProb_inter_ge_of_fiberwise Ev Good key hfib
  have hmono : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => Ev w ∧ Good w)
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Good :=
    midProb_mono fun w hw => hw.2
  have hcnn : 0 ≤ c := by rw [hc]; positivity
  calc c * η ≤ c * midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Ev :=
        mul_le_mul_of_nonneg_left hMarkov hcnn
    _ ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ev w ∧ Good w) := hkey
    _ ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Good := hmono


/-- **Equation (5.10) of TR26-179.**  Assume Condition 3.9, and let `F` be a supported Alice-table
and `G` a Bob-table with `Vrf_{F,G} ≥ 2^{1-q₂/3}`.  Then `𝓕(E, A_in, A_mid) ≠ ∅` with probability
at least `4^{-ℓ₂²} · 2^{-q₂/3} = 2^{-2ℓ₂² - q₂/3}` under `𝒟_mid`.

The paper's derivation: the Markov step (5.9) gives a `2^{-q₂/3}` fraction of pairs `(E, A_in)`
with `Vrf_{F,G}(E, A_in, *, *, *) ≥ 2^{-q₂/3}`, on each of which Lemma 5.16 gives conditional
probability `4^{-ℓ₂²}` of a nonempty `𝓕`.

`C₃`, `h₃₃` and `hell₂` are Lemma 5.16's hypotheses, passed on unchanged; see
`prob_goodForms_nonempty_cond_ge`. -/
theorem prob_goodForms_nonempty_ge.{u} {C C₃ : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [Nonempty (EdgeChoice H P.k)] (F : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hF : SupportedAlice F)
    (hVrf : (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3)
      ≤ vrfProb (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F G) :
    (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F w.1 w.2.1 w.2.2.1).Nonempty) := by
  refine prob_goodForms_nonempty_ge_of_cond P F G _ (by positivity)
    (fun E A_in h => prob_goodForms_nonempty_cond_ge P hq₁ hC₃ h₃₃ hell₂ F G hF E A_in h) ?_
  rw [show (1 : ℝ)-(P.q₂ : ℝ)/3 = 1+(-(P.q₂ : ℝ)/3) by ring,
    Real.rpow_add (by norm_num),Real.rpow_one] at hVrf
  exact hVrf

end Eq510


/-! ### The `(E, A_in, A_mid, E')`-disintegration of `𝒟_mid`

Two of the four ingredients that Steps 1 and 2 of the proof of Lemma 5.19 of TR26-179 need (all
four are listed in the docstring of `value_game1b_gt_of_prob_goodForms`) are structural facts about
`𝒟_mid` alone, and both follow from one disintegration:

* **(a)** "the distribution of `(E, A_in, A_mid, E')` in `Game1b[H,k,q₁,q₂,r,β]` is identical to
  the distribution of the sample `(E, A_in, A_mid, *, E', *) ∼ 𝒟_mid`" — this is
  `game1aQuestions_eq_map_dMid` below;
* **(b)** "conditioned on `E, A_in, A_mid` and `E'`, the distribution of `U'` does not depend on
  `E`" — this is `dMid_eq_bind_midTail`, whose tail kernel `midTail` is *syntactically* a function
  of `(E', A_mid)` only. -/

section Seed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The shared random seed of Bob's derived strategy** (Step 1 of the proof of Lemma 5.19 of
TR26-179): `n` independent uniform vectors of `𝔽₂^ι` together with one more independent uniform
vector.

Bob has to sample the subspace `U'` from its conditional law given his question
`(E', A_in, A_mid)`, while `Game.randomized_strategies_do_not_help` only allows shared randomness
whose law does not depend on the question.  So the seed is drawn from the ambient uniform law and
Bob projects it onto `𝔽₂^{E'}` himself: `uniformCoord S` is by definition the pushforward of the
ambient uniform law along `coordProj S` (Remark 4.6), so the projected seed has the law that
Definitions 5.1 and 5.7 prescribe. -/
def seedDist (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    FDist ((Fin n → F2Vec ι) × F2Vec ι) :=
  (Probability.FDist.iid (Probability.FDist.uniform (F2Vec ι)) n).prod (Probability.FDist.uniform (F2Vec ι))

/-- The subspace `U'` that Bob reconstructs from `E'` (here `S`), the middle advice `A_mid` (here
`A`) and the seed `r`: `span(A) + span(π r.1) + span(π r.2)` with `π = coordProj S`, i.e. the
`n` extra generators of `U` of Definition 5.1 and the one adjoined vector of Definition 5.7, both
projected onto `𝔽₂^{E'}`. -/
def bobU' {q₂ n : ℕ} (r : (Fin n → F2Vec ι) × F2Vec ι) (S : Finset ι)
    (A : Fin q₂ → F2Vec ι) : Submodule (ZMod 2) (F2Vec ι) :=
  spanOf A ⊔ spanOf (fun i => coordProj S (r.1 i)) ⊔
    Submodule.span (ZMod 2) {coordProj S r.2}

end Seed

section Disintegration

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- The tail kernel of `𝒟_mid` (Notation 5.11 of TR26-179): given the thinned set `E'` and the
middle advice `A_mid`, the joint law of `(U, U')`.  One draws the `ℓ₂ - q₂` extra vectors `A'` of
Definition 5.1 and the one extra vector `x` of Definition 5.7, and outputs
`U = span(A_mid) + span(A')` and `U' = U + span(x)`.

The tripled set `E` is not an argument.  This is ingredient (b) of Steps 1-2 of the proof of
Lemma 5.19, which makes Bob's derived strategy well defined. -/
def midTail (S : Finset (VertexIndex V k)) (A : Fin q₂ → F2Vec (VertexIndex V k)) :
    FDist (Submodule (ZMod 2) (F2Vec (VertexIndex V k)) ×
      Submodule (ZMod 2) (F2Vec (VertexIndex V k))) :=
  (Probability.FDist.iid (uniformCoord S) (ℓ₂ - q₂)).bind fun A' =>
    (uniformCoord S).map fun x =>
      (spanOf A ⊔ spanOf A', spanOf A ⊔ spanOf A' ⊔ Submodule.span (ZMod 2) {x})

/-- **Bob's seed reproduces the conditional law of `U'`.**  The `U'`-marginal of the tail kernel
`midTail(E', A_mid)` is the pushforward of the question-independent `seedDist` along
`bobU' · E' A_mid`. -/
theorem midTail_map_snd (S : Finset (VertexIndex V k))
    (A : Fin q₂ → F2Vec (VertexIndex V k)) :
    (midTail k ℓ₂ q₂ S A).map Prod.snd
      = (seedDist (VertexIndex V k) (ℓ₂ - q₂)).map (fun r => bobU' r S A) := by
  classical
  have hleft : (midTail k ℓ₂ q₂ S A).map Prod.snd
      = ((Probability.FDist.iid (uniformCoord S) (ℓ₂ - q₂)).prod (uniformCoord S)).map
          (fun z => spanOf A ⊔ spanOf z.1 ⊔ Submodule.span (ZMod 2) {z.2}) := by
    rw [midTail, FDist.map_bind, prod_map_eq_bind]
    exact congrArg _ (funext fun A' => FDist.map_map _ _ _)
  have hcoord : ((Probability.FDist.iid (Probability.FDist.uniform (F2Vec (VertexIndex V k))) (ℓ₂ - q₂)).prod
          (Probability.FDist.uniform (F2Vec (VertexIndex V k)))).map
          (fun z => ((fun i => coordProj S (z.1 i)), coordProj S z.2))
      = (Probability.FDist.iid (uniformCoord S) (ℓ₂ - q₂)).prod (uniformCoord S) := by
    rw [FDist.prod_map_pair (f := fun (w : Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) i =>
      coordProj S (w i)) (g := fun x => coordProj S x), uniformCoord, FDist.iid_map]
  rw [hleft, ← hcoord, FDist.map_map, seedDist]
  rfl

/-- **The `(E, A_in, A_mid, E')`-disintegration of `𝒟_mid`.**  Sampling `𝒟_mid` is: choose the
tripled set `E`, then `(E', A_in, A_mid) ∼ 𝒥_out(E, q₁, q₂, β)` (Definition 4.5), then
`(U, U') ∼ midTail(E', A_mid)`.

The third stage is a kernel in `(E', A_mid)` alone, so the conditional law of
`(U, U')` given `(E, A_in, A_mid, E')` does not depend on `E` — ingredient (b) of Steps 1 and 2 of
the proof of Lemma 5.19 of TR26-179. -/
theorem dMid_eq_bind_midTail :
    dMid H k ℓ₂ q₁ q₂ β hβ
      = (Probability.FDist.uniform (EdgeChoice H k)).bind fun E =>
          (outerJoint (tripledOf E) q₁ q₂ β hβ).bind fun T =>
            (midTail k ℓ₂ q₂ T.1 T.2.2).map fun p =>
              (E, T.2.1, T.2.2, p.1, T.1, p.2) := by
  classical
  rw [dMid]
  refine congrArg _ (funext fun E => ?_)
  rw [midJoint, FDist.bind_bind]
  refine congrArg _ (funext fun T => ?_)
  rw [FDist.bind_map_eq_bind_comp, midTail, FDist.map_bind]
  refine congrArg _ (funext fun A' => ?_)
  rw [FDist.map_map]

/-- **Ingredient (a) of Steps 1 and 2 of the proof of Lemma 5.19 of TR26-179**: "the distribution
of `(E, A_in, A_mid, E')` in `Game1b[H, k, q₁, q₂, r, β]` is identical to the distribution of the
sample `(E, A_in, A_mid, *, E', *) ∼ 𝒟_mid`".

Both are `game1aQuestions H k q₁ q₂ β` (Definition 4.16, which `Game1b` of Definition 4.22
reuses verbatim): marginalising `𝒟_mid` over `U` and `U'` discards the whole tail of
Definitions 5.1 and 5.7 and leaves `𝒥_out`. -/
theorem game1aQuestions_eq_map_dMid :
    game1aQuestions H k q₁ q₂ β hβ
      = (dMid H k ℓ₂ q₁ q₂ β hβ).map fun w =>
          ((w.2.2.2.2.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.1)) := by
  classical
  rw [dMid, FDist.map_bind, game1aQuestions]
  refine congrArg _ (funext fun E => ?_)
  rw [FDist.map_bind]
  have hinner : ∀ z : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
        (Fin q₂ → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
      ((uniformCoord z.1).map fun x =>
          ((E, z.2.1, z.2.2.1, z.2.2.2, z.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x}) :
            MidSample H k q₁ q₂)).map
          (fun w => ((w.2.2.2.2.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.1)))
        = FDist.pure ((z.1, z.2.1, z.2.2.1), (E, z.2.1, z.2.2.1)) := by
    intro z
    rw [FDist.map_map]
    exact FDist.map_const (uniformCoord z.1) ((z.1, z.2.1, z.2.2.1), (E, z.2.1, z.2.2.1))
  have hRHS : (midJoint (tripledOf E) q₁ q₂ β hβ ℓ₂).bind
        (fun z => ((uniformCoord z.1).map fun x =>
            ((E, z.2.1, z.2.2.1, z.2.2.2, z.1, z.2.2.2 ⊔ Submodule.span (ZMod 2) {x}) :
              MidSample H k q₁ q₂)).map
            (fun w => ((w.2.2.2.2.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.1))))
      = (midJoint (tripledOf E) q₁ q₂ β hβ ℓ₂).map
          (fun z => ((z.1, z.2.1, z.2.2.1), (E, z.2.1, z.2.2.1))) := by
    rw [← FDist.bind_pure_comp]
    exact congrArg _ (funext hinner)
  rw [hRHS, midJoint, FDist.map_bind, ← FDist.bind_pure_comp]
  refine congrArg _ (funext fun T => ?_)
  rw [FDist.map_map]
  exact (FDist.map_const (Probability.FDist.iid (uniformCoord T.1) (ℓ₂ - q₂))
    ((T.1, T.2.1, T.2.2), (E, T.2.1, T.2.2))).symm

/-- Pulling a weighted outer sum through a weighted inner sum. -/
theorem sum_swap_mul {R S : Type*} [Fintype R] [Fintype S] (ρ : R → ℝ) (u : S → ℝ)
    (f : R → S → ℝ) :
    (∑ r, ρ r * ∑ s, u s * f r s) = ∑ s, u s * ∑ r, ρ r * f r s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-- `midProb` expanded along the `(E, A_in, A_mid, E')`-disintegration of `dMid_eq_bind_midTail`. -/
theorem midProb_eq_sum_disint (Ev : MidSample H k q₁ q₂ → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ Ev
      = ∑ E : EdgeChoice H k, ((Probability.FDist.uniform (EdgeChoice H k)).p E : ℝ) *
          ∑ T : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
              (Fin q₂ → F2Vec (VertexIndex V k)),
            ((outerJoint (tripledOf E) q₁ q₂ β hβ).p T : ℝ) *
              (midTail k ℓ₂ q₂ T.1 T.2.2).prob
                (fun p => Ev (E, T.2.1, T.2.2, p.1, T.1, p.2)) := by
  classical
  unfold midProb
  rw [dMid_eq_bind_midTail, Probability.FDist.prob_bind]
  refine Finset.sum_congr rfl fun E _ => ?_
  congr 1
  rw [Probability.FDist.prob_bind]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  exact Probability.FDist.prob_map_preimage _ _ _

/-- **The seed transfer identity** (Steps 1-2 of the proof of Lemma 5.19 of TR26-179).  Let `Ψ`
be an event in `(E, A_in, A_mid, E', U')`.  Averaging over Bob's question-independent seed `r` the
probability of `Ψ` with `U'` replaced by `bobU' r E' A_mid` gives the probability of `Ψ` with the
`U'` of the `𝒟_mid` sample.

The proof expands `midProb` along `dMid_eq_bind_midTail`, whose tail kernel is a function of
`(E', A_mid)` alone, and applies `midTail_map_snd` on each fiber.  So Bob, who sees
`(E', A_in, A_mid)` but not `E`, can sample `U'` from its conditional law. -/
theorem sum_seed_midProb_eq
    (Ψ : EdgeChoice H k → (Fin q₁ → F2Vec (VertexIndex V k)) →
      (Fin q₂ → F2Vec (VertexIndex V k)) → Finset (VertexIndex V k) →
      Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) :
    ∑ r : (Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) × F2Vec (VertexIndex V k),
        ((seedDist (VertexIndex V k) (ℓ₂ - q₂)).p r : ℝ) *
          midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 (bobU' r w.2.2.2.2.1 w.2.2.1))
      = midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) := by
  classical
  -- the per-fiber identity: the seed average of the constant event is the `U'`-marginal event
  have hfiber : ∀ (E : EdgeChoice H k)
      (T : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
        (Fin q₂ → F2Vec (VertexIndex V k))),
      (∑ r : (Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) × F2Vec (VertexIndex V k),
          ((seedDist (VertexIndex V k) (ℓ₂ - q₂)).p r : ℝ) *
            (midTail k ℓ₂ q₂ T.1 T.2.2).prob
              (fun _ => Ψ E T.2.1 T.2.2 T.1 (bobU' r T.1 T.2.2)))
        = (midTail k ℓ₂ q₂ T.1 T.2.2).prob
            (fun p => Ψ E T.2.1 T.2.2 T.1 p.2) := by
    intro E T
    have hL : ∀ r : (Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) × F2Vec (VertexIndex V k),
        (midTail k ℓ₂ q₂ T.1 T.2.2).prob
            (fun _ => Ψ E T.2.1 T.2.2 T.1 (bobU' r T.1 T.2.2))
          = if Ψ E T.2.1 T.2.2 T.1 (bobU' r T.1 T.2.2) then (1 : ℝ) else 0 :=
      fun r => prob_const _ _
    rw [Finset.sum_congr rfl fun r _ => by rw [hL r]]
    rw [FourToOne.Outer.sum_mul_ite, one_mul]
    have h1 := Probability.FDist.prob_map_preimage (midTail k ℓ₂ q₂ T.1 T.2.2) Prod.snd
      (fun U => Ψ E T.2.1 T.2.2 T.1 U)
    have h2 := Probability.FDist.prob_map_preimage (seedDist (VertexIndex V k) (ℓ₂ - q₂))
      (fun r => bobU' r T.1 T.2.2) (fun U => Ψ E T.2.1 T.2.2 T.1 U)
    rw [← h1, midTail_map_snd, h2]
  rw [midProb_eq_sum_disint]
  have hexp : ∀ r : (Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) × F2Vec (VertexIndex V k),
      midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 (bobU' r w.2.2.2.2.1 w.2.2.1))
        = ∑ E : EdgeChoice H k, ((Probability.FDist.uniform (EdgeChoice H k)).p E : ℝ) *
            ∑ T : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
                (Fin q₂ → F2Vec (VertexIndex V k)),
              ((outerJoint (tripledOf E) q₁ q₂ β hβ).p T : ℝ) *
                (midTail k ℓ₂ q₂ T.1 T.2.2).prob
                  (fun _ => Ψ E T.2.1 T.2.2 T.1 (bobU' r T.1 T.2.2)) :=
    fun r => by rw [midProb_eq_sum_disint]
  rw [Finset.sum_congr rfl fun r _ => by rw [hexp r], sum_swap_mul]
  refine Finset.sum_congr rfl fun E _ => ?_
  congr 1
  rw [sum_swap_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  exact hfiber E T

end Disintegration

/-! ### The `A_mid`-refinement of a conditional bound

Step 2 of the proof of Lemma 5.19 of TR26-179 uses the pruning hypothesis, which controls
`Vrf_{F',G}(E, A_in, U, *, *)`, *inside* a conditioning on `A_mid`.  That is legitimate only
because `A_mid` is conditionally independent of `(E', U')` given `(E, A_in, U)`, which is the
factorization `Hardness.FourToOne.Middle.midJoint_apply` of the point masses of `𝒥_mid`.  Here that
identity is upgraded to `𝒟_mid`-probabilities, in the form Step 2 uses.

The main statement is `midProb_fix_eq`: a `𝒟_mid`-event that pins `(E, A_in, U)`, constrains
`A_mid` by an arbitrary predicate `P` and constrains `(E', U')` by an arbitrary predicate `Φ` has
probability exactly a *product* of a factor depending only on `P` with a factor depending only on
`Φ`.  The other statements of this section are corollaries of that factorization. -/

section CondIndep

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hypergraph3 V} {k ℓ₂ q₁ q₂ : ℕ} {β : NNReal} {hβ : β ≤ 1}
  [Nonempty (EdgeChoice H k)]

/-- **The product formula for a `𝒟_mid`-event that pins `(E, A_in, U)`.**  Conditionally on
`(E, A_in, U) = (E₀, a, U₀)`, the middle advice `A_mid` and the pair `(E', U')` are independent:
the probability of `{E = E₀, A_in = a, P(A_mid), U = U₀, Φ(E', U')}` is the uniform weight of `E₀`,
times the sum over `A_mid` satisfying `P` of the completion counts `spanCompletions A_mid U₀`,
times the sum over `E'` of `midWeight(E', a, U₀)` multiplied by the probability that
`Φ(E', U₀ + span(x))` for `x ∼ uniformCoord E'`.

This is `Hardness.FourToOne.Middle.midJoint_apply` (the factorization `p(E', A_in, A_mid, U) =
midWeight(E', A_in, U) · spanCompletions(A_mid, U)`) transported to `𝒟_mid`, the extra vector `x`
of Definition 5.7 being absorbed into the `E'`-factor because its law depends only on `E'`. -/
theorem midProb_fix_eq (E₀ : EdgeChoice H k) (a : Fin q₁ → F2Vec (VertexIndex V k))
    (U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k)))
    (P : (Fin q₂ → F2Vec (VertexIndex V k)) → Prop)
    (Φ : Finset (VertexIndex V k) → Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop) :
    midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ P w.2.2.1 ∧ w.2.2.2.1 = U₀ ∧
          Φ w.2.2.2.2.1 w.2.2.2.2.2)
      = ((Probability.FDist.uniform (EdgeChoice H k)).p E₀ : ℝ)
        * ((∑ A : Fin q₂ → F2Vec (VertexIndex V k),
              (if P A then ((spanCompletions A U₀ (ℓ₂ - q₂) : ℕ) : ℝ) else 0))
          * (∑ S : Finset (VertexIndex V k),
              ((midWeight (tripledOf E₀) q₁ q₂ ℓ₂ β hβ S a U₀ : NNReal) : ℝ) *
                (uniformCoord S).prob
                  (fun x => Φ S (U₀ ⊔ Submodule.span (ZMod 2) {x})))) := by
  classical
  set tt : Finset (VertexIndex V k) → ℝ := fun S =>
    (uniformCoord S).prob (fun x => Φ S (U₀ ⊔ Submodule.span (ZMod 2) {x})) with htt
  -- the purely arithmetical half: the factorization of `midJoint_apply`, summed out
  have hmid : (∑ z : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
        (Fin q₂ → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
        (((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).p z : NNReal) : ℝ) *
          (if z.2.1 = a ∧ P z.2.2.1 ∧ z.2.2.2 = U₀ then tt z.1 else 0))
      = (∑ A : Fin q₂ → F2Vec (VertexIndex V k),
            (if P A then ((spanCompletions A U₀ (ℓ₂ - q₂) : ℕ) : ℝ) else 0))
        * (∑ S : Finset (VertexIndex V k),
            ((midWeight (tripledOf E₀) q₁ q₂ ℓ₂ β hβ S a U₀ : NNReal) : ℝ) * tt S) := by
    have hstep : ∀ S : Finset (VertexIndex V k),
        (∑ y : (Fin q₁ → F2Vec (VertexIndex V k)) × (Fin q₂ → F2Vec (VertexIndex V k)) ×
            Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
          (((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).p (S, y) : NNReal) : ℝ) *
            (if y.1 = a ∧ P y.2.1 ∧ y.2.2 = U₀ then tt S else 0))
          = ∑ A : Fin q₂ → F2Vec (VertexIndex V k),
              (if P A then ((spanCompletions A U₀ (ℓ₂ - q₂) : ℕ) : ℝ) else 0) *
                (((midWeight (tripledOf E₀) q₁ q₂ ℓ₂ β hβ S a U₀ : NNReal) : ℝ) * tt S) := by
      intro S
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_eq_single U₀]
        · by_cases hP : P A
          · rw [if_pos (show (a = a ∧ P A ∧ U₀ = U₀) from ⟨rfl, hP, rfl⟩), if_pos hP,
              midJoint_apply]
            push_cast
            ring
          · rw [if_neg (show ¬ (a = a ∧ P A ∧ U₀ = U₀) from fun h => hP h.2.1), if_neg hP,
              mul_zero, zero_mul]
        · intro U _ hU
          rw [if_neg (show ¬ (a = a ∧ P A ∧ U = U₀) from fun h => hU h.2.2), mul_zero]
        · intro h; exact absurd (Finset.mem_univ U₀) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [if_neg (show ¬ (a' = a ∧ P y.1 ∧ y.2 = U₀) from fun h => ha' h.1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    calc (∑ z : Finset (VertexIndex V k) × (Fin q₁ → F2Vec (VertexIndex V k)) ×
            (Fin q₂ → F2Vec (VertexIndex V k)) × Submodule (ZMod 2) (F2Vec (VertexIndex V k)),
            (((midJoint (tripledOf E₀) q₁ q₂ β hβ ℓ₂).p z : NNReal) : ℝ) *
              (if z.2.1 = a ∧ P z.2.2.1 ∧ z.2.2.2 = U₀ then tt z.1 else 0))
        = ∑ S : Finset (VertexIndex V k), ∑ A : Fin q₂ → F2Vec (VertexIndex V k),
            (if P A then ((spanCompletions A U₀ (ℓ₂ - q₂) : ℕ) : ℝ) else 0) *
              (((midWeight (tripledOf E₀) q₁ q₂ ℓ₂ β hβ S a U₀ : NNReal) : ℝ) * tt S) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun S _ => hstep S
      _ = ∑ A : Fin q₂ → F2Vec (VertexIndex V k), ∑ S : Finset (VertexIndex V k),
            (if P A then ((spanCompletions A U₀ (ℓ₂ - q₂) : ℕ) : ℝ) else 0) *
              (((midWeight (tripledOf E₀) q₁ q₂ ℓ₂ β hβ S a U₀ : NNReal) : ℝ) * tt S) :=
          Finset.sum_comm
      _ = _ := (Finset.sum_mul_sum _ _ _ _).symm
  unfold midProb
  rw [dMid, Probability.FDist.prob_bind, Finset.sum_eq_single E₀]
  · -- the `E = E₀` term
    congr 1
    rw [Probability.FDist.prob_bind]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) hmid
    congr 1
    rw [Probability.FDist.prob_map_preimage]
    by_cases hc : z.2.1 = a ∧ P z.2.2.1 ∧ z.2.2.2 = U₀
    · rw [if_pos hc, htt]
      refine prob_congr' _ _ _ _ _ fun x => ?_
      constructor
      · rintro ⟨-, -, -, -, h5⟩
        rwa [hc.2.2] at h5
      · intro h
        exact ⟨rfl, hc.1, hc.2.1, hc.2.2, by rwa [hc.2.2]⟩
    · rw [if_neg hc]
      exact prob_eq_zero' _ _ _ fun x hx => hc ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  · intro E _ hE
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_bind]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine mul_eq_zero_of_right _ ?_
    rw [Probability.FDist.prob_map_preimage]
    exact prob_eq_zero' _ _ _ fun x hx => hE hx.1
  · intro h; exact absurd (Finset.mem_univ E₀) h

/-- The algebraic shape of the `A_mid`-refinement: a bound that holds for the whole `A_mid`-sum
holds for each summand, because the `A_mid`-factor is the *same* on both sides. -/
theorem mul_le_mul_of_factor {u cA C M N c : ℝ} (hu : 0 ≤ u) (hcA : 0 ≤ cA) (hCA : cA ≤ C)
    (h : c * (u * (C * M)) ≤ u * (C * N)) :
    c * (u * (cA * M)) ≤ u * (cA * N) := by
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · rw [← hu0]; ring_nf; exact le_refl 0
  rcases eq_or_lt_of_le (hcA.trans hCA) with hC0 | hC0
  · have hcA0 : cA = 0 := le_antisymm (hCA.trans (le_of_eq hC0.symm)) hcA
    rw [hcA0]; ring_nf; exact le_refl 0
  · have hpos : 0 < u * C := mul_pos hu0 hC0
    have h' : (u * C) * (c * M) ≤ (u * C) * N := by
      have e1 : (u * C) * (c * M) = c * (u * (C * M)) := by ring
      have e2 : (u * C) * N = u * (C * N) := by ring
      rw [e1, e2]; exact h
    have hkey : c * M ≤ N := le_of_mul_le_mul_left h' hpos
    have e3 : c * (u * (cA * M)) = (u * cA) * (c * M) := by ring
    have e4 : u * (cA * N) = (u * cA) * N := by ring
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hu hcA)

/-- **The `A_mid`-refinement of the pruning hypothesis** (Step 2 of the proof of Lemma 5.19 of
TR26-179).  If `c ≤ Vrf_{F,G}(E₀, a, U₀, *, *)`, then for every middle advice `A`,
`c · ℙ[E = E₀, A_in = a, A_mid = A, U = U₀]` is at most the probability under `𝒟_mid` that
`E = E₀, A_in = a, A_mid = A, U = U₀` and the verifier `Vrf_{F,G}` accepts.

The pruning of Definition 5.17 controls the conditional probability given `(E, A_in, U)` only; this
lemma gives the same bound after conditioning further on `A_mid`.  That is legitimate because,
given `(E, A_in, U)`, the middle advice `A_mid` is independent of `(E', U')` (`midProb_fix_eq`). -/
theorem midProb_inter_mid_ge (F : AliceTable H k q₁) (G : BobTable V k q₁)
    (E₀ : EdgeChoice H k) (a : Fin q₁ → F2Vec (VertexIndex V k))
    (A : Fin q₂ → F2Vec (VertexIndex V k))
    (U₀ : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) {c : ℝ}
    (h : c ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G (E₀, a, U₀)) :
    c * midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀) ∧ Vrf F G w) := by
  classical
  set Φ : Finset (VertexIndex V k) → Submodule (ZMod 2) (F2Vec (VertexIndex V k)) → Prop :=
    fun S W => ∃ f g, F.entry (E₀, a, U₀) = some f ∧ G.entry (S, a, W) = some g ∧
      matProj S f = g with hΦ
  -- the four events, each put in `midProb_fix_eq` shape
  have halice : ∀ w : MidSample H k q₁ q₂,
      (aliceQ w = (E₀, a, U₀)) ↔ (w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.2.1 = U₀) := by
    intro w
    constructor
    · intro hw
      exact ⟨congrArg Prod.fst hw, congrArg (fun y => y.2.1) hw, congrArg (fun y => y.2.2) hw⟩
    · rintro ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
  have hvrf : ∀ w : MidSample H k q₁ q₂, w.1 = E₀ → w.2.1 = a → w.2.2.2.1 = U₀ →
      (Vrf F G w ↔ Φ w.2.2.2.2.1 w.2.2.2.2.2) := by
    intro w h1 h2 h3
    unfold Vrf aliceQ bobQ
    rw [h1, h2, h3, hΦ]
  have f1 := midProb_fix_eq (H := H) (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) E₀ a U₀
    (fun _ => True) (fun _ _ => True)
  have f2 := midProb_fix_eq (H := H) (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) E₀ a U₀
    (fun _ => True) Φ
  have f3 := midProb_fix_eq (H := H) (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) E₀ a U₀
    (fun A' => A' = A) (fun _ _ => True)
  have f4 := midProb_fix_eq (H := H) (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) E₀ a U₀
    (fun A' => A' = A) Φ
  have e1 : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = (E₀, a, U₀))
      = midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ True ∧ w.2.2.2.1 = U₀ ∧ True) :=
    midProb_congr fun w => by
      rw [halice w]
      exact ⟨fun hh => ⟨hh.1, hh.2.1, trivial, hh.2.2, trivial⟩,
        fun hh => ⟨hh.1, hh.2.1, hh.2.2.2.1⟩⟩
  have e2 : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = (E₀, a, U₀) ∧ Vrf F G w)
      = midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ True ∧ w.2.2.2.1 = U₀ ∧
          Φ w.2.2.2.2.1 w.2.2.2.2.2) :=
    midProb_congr fun w => by
      rw [halice w]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hv⟩
        exact ⟨h1, h2, trivial, h3, (hvrf w h1 h2 h3).1 hv⟩
      · rintro ⟨h1, h2, -, h3, hv⟩
        exact ⟨⟨h1, h2, h3⟩, (hvrf w h1 h2 h3).2 hv⟩
  have e3 : midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀)
      = midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀ ∧ True) :=
    midProb_congr fun w =>
      ⟨fun hh => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, trivial⟩,
        fun hh => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩⟩
  have e4 : midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => (w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀) ∧ Vrf F G w)
      = midProb H k ℓ₂ q₁ q₂ β hβ
        (fun w => w.1 = E₀ ∧ w.2.1 = a ∧ w.2.2.1 = A ∧ w.2.2.2.1 = U₀ ∧
          Φ w.2.2.2.2.1 w.2.2.2.2.2) :=
    midProb_congr fun w => by
      constructor
      · rintro ⟨⟨h1, h2, hA, h3⟩, hv⟩
        exact ⟨h1, h2, hA, h3, (hvrf w h1 h2 h3).1 hv⟩
      · rintro ⟨h1, h2, hA, h3, hv⟩
        exact ⟨⟨h1, h2, hA, h3⟩, (hvrf w h1 h2 h3).2 hv⟩
  have hstart : c * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = (E₀, a, U₀))
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => aliceQ w = (E₀, a, U₀) ∧ Vrf F G w) :=
    prob_inter_ge_of_midCond_ge h
  rw [e1.trans f1, e2.trans f2] at hstart
  rw [e3.trans f3, e4.trans f4]
  refine mul_le_mul_of_factor (NNReal.coe_nonneg _) ?_ ?_ hstart
  · refine Finset.sum_nonneg fun A' _ => ?_
    by_cases hA : A' = A
    · rw [if_pos hA]; positivity
    · rw [if_neg hA]
  · refine Finset.sum_le_sum fun A' _ => ?_
    by_cases hA : A' = A
    · rw [if_pos hA, if_pos trivial]
    · rw [if_neg hA, if_pos trivial]; positivity

end CondIndep

/-! ### §5.3.3 Steps 1 and 2: the derived strategy for the outer PCP -/

section DerivedStrategy

variable {V : Type*} [Fintype V] [LinearOrder V]

section Strategies

variable (H : Hypergraph3 V) (k ℓ₂ q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1)
  [Nonempty (EdgeChoice H k)]

/-- **Alice's derived strategy** (Step 1 of the proof of Lemma 5.19 of TR26-179): on a question
`(E, A_in, A_mid)` she answers with an element of `𝓕(E, A_in, A_mid)` when that set is nonempty.

Off the event `𝓕 ≠ ∅` the answer does not matter, since the estimate of Step 2 only counts
questions on which `𝓕` is nonempty, so the fallback is the zero form rather than Corollary 4.15's
rank-one form. -/
def aliceAns (F : AliceTable H k q₁) (y : AliceQuestion H k q₁ q₂) : MatAnswer V k :=
  if h : (goodForms H k ℓ₂ q₁ q₂ β hβ F y.1 y.2.1 y.2.2).Nonempty then h.some else 0

variable {H k ℓ₂ q₁ q₂ β hβ}

theorem aliceAns_mem {F : AliceTable H k q₁} {y : AliceQuestion H k q₁ q₂}
    (h : (goodForms H k ℓ₂ q₁ q₂ β hβ F y.1 y.2.1 y.2.2).Nonempty) :
    aliceAns H k ℓ₂ q₁ q₂ β hβ F y ∈ goodForms H k ℓ₂ q₁ q₂ β hβ F y.1 y.2.1 y.2.2 := by
  rw [aliceAns, dif_pos h]
  exact h.some_mem

variable (H k ℓ₂ q₁ q₂ β hβ)

/-- **Bob's derived strategy** (Step 1 of the proof of Lemma 5.19 of TR26-179): on a question
`(E', A_in, A_mid)` he reconstructs `U'` from the shared seed (`bobU'`, whose law given the
question is exactly the conditional law of `U'` under `𝒟_mid` — `midTail_map_snd`) and returns
`G[E', A_in, U']`, or the zero form if that entry is `nil`. -/
def bobAns (G : BobTable V k q₁)
    (r : (Fin (ℓ₂ - q₂) → F2Vec (VertexIndex V k)) × F2Vec (VertexIndex V k))
    (x : BobQuestion V k q₁ q₂) : MatAnswer V k :=
  (G.entry (x.1, x.2.1, bobU' r x.1 x.2.2)).getD 0

variable {H k ℓ₂ q₁ q₂ β hβ}

/-- **Step 2 of the proof of Lemma 5.19 of TR26-179**, as a `𝒟_mid`-estimate.  Suppose every
non-`nil` entry `y` of `F` has `Vrf_{F,G}(y, *, *) ≥ η` (as for an `η`-pruned table, see
`vrfQ_pruneTable_ge`).  Then the probability that `𝓕(E, A_in, A_mid)` is nonempty and Bob's table
returns, at `(E', A_in, U')`, the restriction to `E'` of Alice's answer `aliceAns` is at least
`2^{-ℓ₂²} · η · ℙ[𝓕(E, A_in, A_mid) ≠ ∅]`.

The proof chains three bounds.  (γ) By the definition of `𝓕`, the table `F` returns Alice's answer
with conditional probability at least `2^{-ℓ₂²}` given `(E, A_in, A_mid)`.  (β) On such a question
the entry of `F` is not `nil`, so the pruning hypothesis gives verification with conditional
probability at least `η` given `(E, A_in, U)`; `midProb_inter_mid_ge` refines this to a conditioning
on `(E, A_in, A_mid, U)`.  (α) A verifying sample on which `F` returns Alice's answer is one on
which `G` returns its restriction. -/
theorem midProb_bobMatch_ge (F : AliceTable H k q₁) (G : BobTable V k q₁) {η : ℝ} (hη : 0 ≤ η)
    (hpruned : ∀ y : AliceQ2a H k q₁, F.entry y ≠ none → η ≤ vrfQ H k ℓ₂ q₁ q₂ β hβ F G y) :
    (2 : ℝ) ^ (-((ℓ₂ : ℝ) ^ 2)) * η *
        midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => (goodForms H k ℓ₂ q₁ q₂ β hβ F w.1 w.2.1 w.2.2.1).Nonempty)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => (goodForms H k ℓ₂ q₁ q₂ β hβ F w.1 w.2.1 w.2.2.1).Nonempty ∧
            G.entry (w.2.2.2.2.1, w.2.1, w.2.2.2.2.2)
              = some (matProj w.2.2.2.2.1
                  (aliceAns H k ℓ₂ q₁ q₂ β hβ F (w.1, w.2.1, w.2.2.1)))) := by
  classical
  set Good : MidSample H k q₁ q₂ → Prop :=
    fun w => (goodForms H k ℓ₂ q₁ q₂ β hβ F w.1 w.2.1 w.2.2.1).Nonempty with hGood
  set Am : MidSample H k q₁ q₂ → Prop :=
    fun w => F.entry (aliceQ w) = some (aliceAns H k ℓ₂ q₁ q₂ β hβ F (w.1, w.2.1, w.2.2.1))
    with hAm
  -- (γ) Alice's answer is the table's entry with conditional probability `2^{-ℓ₂²}`
  have hgam : (2 : ℝ) ^ (-((ℓ₂ : ℝ) ^ 2)) * midProb H k ℓ₂ q₁ q₂ β hβ Good
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Good w ∧ Am w) := by
    refine midProb_inter_ge_of_fiberwise Good Am
      (fun w : MidSample H k q₁ q₂ => ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂))
      fun g => ?_
    have hiff : ∀ w : MidSample H k q₁ q₂,
        ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂) = g
          ↔ (w.1 = g.1 ∧ w.2.1 = g.2.1 ∧ w.2.2.1 = g.2.2) := by
      intro w
      constructor
      · intro hw
        exact ⟨congrArg Prod.fst hw, congrArg (fun y => y.2.1) hw, congrArg (fun y => y.2.2) hw⟩
      · rintro ⟨h1, h2, h3⟩
        exact Prod.ext h1 (Prod.ext h2 h3)
    by_cases hg : (goodForms H k ℓ₂ q₁ q₂ β hβ F g.1 g.2.1 g.2.2).Nonempty
    · have hmem := aliceAns_mem (F := F) (y := g) hg
      have hstep := prob_inter_ge_of_midCond_ge (ℓ₂ := ℓ₂) (q₂ := q₂) (hβ := hβ) hmem.2.2.2
      have hleft : midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w => Good w ∧ ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂) = g)
          = midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => w.1 = g.1 ∧ w.2.1 = g.2.1 ∧ w.2.2.1 = g.2.2) :=
        midProb_congr fun w => by
          rw [hiff w]
          refine ⟨fun hh => hh.2, fun hh => ⟨?_, hh⟩⟩
          simp only [hGood]
          rw [hh.1, hh.2.1, hh.2.2]
          exact hg
      have hright : midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w : MidSample H k q₁ q₂ => (w.1 = g.1 ∧ w.2.1 = g.2.1 ∧ w.2.2.1 = g.2.2) ∧
              F.entry (aliceQ w) = some (aliceAns H k ℓ₂ q₁ q₂ β hβ F g))
          ≤ midProb H k ℓ₂ q₁ q₂ β hβ
            (fun w => (Good w ∧ ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂) = g) ∧ Am w) := by
        refine midProb_mono fun w hw => ?_
        obtain ⟨⟨h1, h2, h3⟩, hent⟩ := hw
        have hkey : ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂) = g := (hiff w).2 ⟨h1, h2, h3⟩
        refine ⟨⟨?_, hkey⟩, ?_⟩
        · simp only [hGood]; rw [h1, h2, h3]; exact hg
        · simp only [hAm]; rw [hkey]; exact hent
      rw [hleft]
      exact le_trans hstep hright
    · have hzero : midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => Good w ∧ ((w.1, w.2.1, w.2.2.1) : AliceQuestion H k q₁ q₂) = g) = 0 := by
        refine midProb_eq_zero fun w hw => ?_
        obtain ⟨h1, h2, h3⟩ := (hiff w).1 hw.2
        have := hw.1
        simp only [hGood] at this
        rw [h1, h2, h3] at this
        exact hg this
      rw [hzero, mul_zero]
      exact midProb_nonneg _
  -- (β) the pruning hypothesis, refined through `A_mid`
  have hbet : η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Good w ∧ Am w)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Good w ∧ Am w) ∧ Vrf F G w) := by
    refine midProb_inter_ge_of_fiberwise (fun w => Good w ∧ Am w) (Vrf F G)
      (fun w : MidSample H k q₁ q₂ => (w.1, w.2.1, w.2.2.1, w.2.2.2.1)) fun g => ?_
    have hiff : ∀ w : MidSample H k q₁ q₂,
        ((w.1, w.2.1, w.2.2.1, w.2.2.2.1) = g)
          ↔ (w.1 = g.1 ∧ w.2.1 = g.2.1 ∧ w.2.2.1 = g.2.2.1 ∧ w.2.2.2.1 = g.2.2.2) := by
      intro w
      constructor
      · intro hw
        exact ⟨congrArg Prod.fst hw, congrArg (fun y => y.2.1) hw,
          congrArg (fun y => y.2.2.1) hw, congrArg (fun y => y.2.2.2) hw⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    by_cases hboth : (goodForms H k ℓ₂ q₁ q₂ β hβ F g.1 g.2.1 g.2.2.1).Nonempty ∧
        F.entry (g.1, g.2.1, g.2.2.2)
          = some (aliceAns H k ℓ₂ q₁ q₂ β hβ F (g.1, g.2.1, g.2.2.1))
    · have hne : F.entry (g.1, g.2.1, g.2.2.2) ≠ none := by rw [hboth.2]; simp
      have hkey := midProb_inter_mid_ge (ℓ₂ := ℓ₂) F G g.1 g.2.1 g.2.2.1 g.2.2.2
        (hpruned (g.1, g.2.1, g.2.2.2) hne)
      have hEv : ∀ w : MidSample H k q₁ q₂,
          ((Good w ∧ Am w) ∧ (w.1, w.2.1, w.2.2.1, w.2.2.2.1) = g)
            ↔ (w.1 = g.1 ∧ w.2.1 = g.2.1 ∧ w.2.2.1 = g.2.2.1 ∧ w.2.2.2.1 = g.2.2.2) := by
        intro w
        rw [hiff w]
        refine ⟨fun hh => hh.2, fun hh => ⟨⟨?_, ?_⟩, hh⟩⟩
        · simp only [hGood]; rw [hh.1, hh.2.1, hh.2.2.1]; exact hboth.1
        · simp only [hAm, aliceQ]; rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]; exact hboth.2
      rw [midProb_congr hEv, midProb_congr (fun w => and_congr_left (fun _ => hEv w))]
      exact hkey
    · have hzero : midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => (Good w ∧ Am w) ∧ (w.1, w.2.1, w.2.2.1, w.2.2.2.1) = g) = 0 := by
        refine midProb_eq_zero fun w hw => ?_
        obtain ⟨h1, h2, h3, h4⟩ := (hiff w).1 hw.2
        refine hboth ⟨?_, ?_⟩
        · have := hw.1.1
          simp only [hGood] at this
          rw [h1, h2, h3] at this
          exact this
        · have := hw.1.2
          simp only [hAm, aliceQ] at this
          rw [h1, h2, h3, h4] at this
          exact this
      rw [hzero, mul_zero]
      exact midProb_nonneg _
  -- (α) a verifying tuple on which Alice's table returns her answer is a Bob match
  have halp : midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Good w ∧ Am w) ∧ Vrf F G w)
      ≤ midProb H k ℓ₂ q₁ q₂ β hβ
          (fun w => Good w ∧ G.entry (w.2.2.2.2.1, w.2.1, w.2.2.2.2.2)
            = some (matProj w.2.2.2.2.1
                (aliceAns H k ℓ₂ q₁ q₂ β hβ F (w.1, w.2.1, w.2.2.1)))) := by
    refine midProb_mono fun w hw => ?_
    obtain ⟨⟨hgood, ham⟩, f, gg, hf, hgg, hres⟩ := hw
    refine ⟨hgood, ?_⟩
    simp only [hAm] at ham
    have hfeq : f = aliceAns H k ℓ₂ q₁ q₂ β hβ F (w.1, w.2.1, w.2.2.1) :=
      Option.some_injective _ (hf.symm.trans ham)
    rw [← hfeq, hres]
    exact hgg
  have hGn : 0 ≤ midProb H k ℓ₂ q₁ q₂ β hβ Good := midProb_nonneg _
  calc (2 : ℝ) ^ (-((ℓ₂ : ℝ) ^ 2)) * η * midProb H k ℓ₂ q₁ q₂ β hβ Good
      = η * ((2 : ℝ) ^ (-((ℓ₂ : ℝ) ^ 2)) * midProb H k ℓ₂ q₁ q₂ β hβ Good) := by ring
    _ ≤ η * midProb H k ℓ₂ q₁ q₂ β hβ (fun w => Good w ∧ Am w) :=
        mul_le_mul_of_nonneg_left hgam hη
    _ ≤ midProb H k ℓ₂ q₁ q₂ β hβ (fun w => (Good w ∧ Am w) ∧ Vrf F G w) := hbet
    _ ≤ _ := halp

end Strategies

/-- **Steps 1 and 2 of the proof of Lemma 5.19 of TR26-179**: let `F'` be an Alice-table and `G` a
Bob-table such that every non-`nil` entry of `F'` has `Vrf_{F',G}(E, A_in, U, *, *) ≥ 2^{1-q₂/3}`,
and such that `𝓕(E, A_in, A_mid)` (for `F'`) is nonempty with probability at least
`4^{-ℓ₂²} · 2^{-q₂/3}` under `𝒟_mid`.  Then the value of
`Game1b[H, k, q₁, q₂, r, β]` (Definition 4.22) is more than `k^{-1/2}`.

The pruning hypothesis is the conclusion of Definition 5.17 (`vrfQ_pruneTable_ge` supplies it for
`pruneTable F G η`) and is used in Step 2 to convert an agreement of Alice's table with `f` into an
agreement of Bob's table with `f|_{𝔽₂^{E'} ⊗ 𝔽₂^{E'}}`.

The strategies: Alice answers a question `(E, A_in, A_mid)` with an element of `𝓕(E, A_in, A_mid)`
when that set is nonempty (`aliceAns`); its rank is at most `2q₂ + 1 = r` by Condition 3.9
(`P.r_eq`).  Bob answers `(E', A_in, A_mid)` by reconstructing `U'` from the shared seed and
returning `G[E', A_in, U']` (`bobAns`).  The proof uses four ingredients:
* (a) the `(E, A_in, A_mid, E')`-marginal of `𝒟_mid` is the question distribution
  `game1aQuestions` (`game1aQuestions_eq_map_dMid`);
* (b) the tail kernel `midTail E' A_mid` is a function of `(E', A_mid)` alone
  (`dMid_eq_bind_midTail`), which makes Bob's strategy well defined;
* (c) `Game.randomized_strategies_do_not_help`, applied to the question-independent `seedDist`:
  `uniformCoord S` is the pushforward of the ambient uniform law along `coordProj S`, so Bob can
  project an ambient seed himself (`midTail_map_snd`, `sum_seed_midProb_eq`);
* (d) the final numerical inequality `k_rpow_neg_half_lt`.

Step 2 itself is `midProb_bobMatch_ge`. -/
theorem value_game1b_gt_of_prob_goodForms {C : ℝ} (P : Condition39 C) {q₁ : ℕ} {H : Hypergraph3 V}
    [Nonempty (EdgeChoice H P.k)] (F' : AliceTable H P.k q₁) (G : BobTable V P.k q₁)
    (hpruned : ∀ y : AliceQ2a H P.k q₁, F'.entry y ≠ none →
      (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3)
        ≤ vrfQ H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F' G y)
    (h510 : (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
            F' w.1 w.2.1 w.2.2.1).Nonempty)) :
    (P.k : ℝ) ^ (-(1 : ℝ) / 2)
      < (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).value := by
  classical
  set η : ℝ := (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3) with hη
  have hηpos : (0 : ℝ) < η := by rw [hη]; positivity
  -- the event that Alice's derived answer is matched by Bob's table
  set Ψ : EdgeChoice H P.k → (Fin q₁ → F2Vec (VertexIndex V P.k)) →
      (Fin P.q₂ → F2Vec (VertexIndex V P.k)) → Finset (VertexIndex V P.k) →
      Submodule (ZMod 2) (F2Vec (VertexIndex V P.k)) → Prop :=
    fun E a A S W =>
      (goodForms H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F' E a A).Nonempty ∧
        G.entry (S, a, W) = some (matProj S
          (aliceAns H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F' (E, a, A))) with hΨ
  -- Step 1: for each seed, the derived strategy pair wins whenever `Ψ` holds
  have hwin : ∀ r : (Fin (P.ell₂ - P.q₂) → F2Vec (VertexIndex V P.k)) × F2Vec (VertexIndex V P.k),
      midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 (bobU' r w.2.2.2.2.1 w.2.2.1))
        ≤ (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).winProb
            (bobAns (k := P.k) (ℓ₂ := P.ell₂) (q₁ := q₁) (q₂ := P.q₂) G r,
              aliceAns H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F') := by
    intro r
    have hq : (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).q
        = (dMid H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)).map
            (fun w => ((w.2.2.2.2.1, w.2.1, w.2.2.1), (w.1, w.2.1, w.2.2.1))) :=
      game1aQuestions_eq_map_dMid H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
    unfold Game.winProb midProb
    rw [hq, Probability.FDist.prob_map_preimage]
    refine prob_mono' _ _ _ _ _ fun w hw => ?_
    obtain ⟨hgood, hent⟩ := hw
    have hmem := aliceAns_mem (F := F')
      (y := ((w.1, w.2.1, w.2.2.1) : AliceQuestion H P.k q₁ P.q₂)) hgood
    refine ⟨hmem.1, hmem.2.1, ?_, ?_⟩
    · rw [P.r_eq]; exact hmem.2.2.1
    · show (G.entry (w.2.2.2.2.1, w.2.1, bobU' r w.2.2.2.2.1 w.2.2.1)).getD 0 = _
      rw [hent]
      rfl
  -- Step 1, averaged over the seed: `Game.randomized_strategies_do_not_help`
  have hval : midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
        (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
      ≤ (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P)).value := by
    have hseed := sum_seed_midProb_eq H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) Ψ
    have hrand := Game.randomized_strategies_do_not_help
      (game1b H P.k q₁ P.q₂ P.r (betaNN P) (betaNN_le_one P))
      (seedDist (VertexIndex V P.k) (P.ell₂ - P.q₂))
      (fun r => bobAns (k := P.k) (ℓ₂ := P.ell₂) (q₁ := q₁) (q₂ := P.q₂) G r)
      (fun _ => aliceAns H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F')
    refine le_trans (le_trans (le_of_eq hseed.symm) ?_) hrand
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hwin r) (NNReal.coe_nonneg _)
  -- Step 2: the `𝒟_mid` estimate
  have hstep2 := midProb_bobMatch_ge (ℓ₂ := P.ell₂) F' G hηpos.le hpruned
  -- Equation (5.10)
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * η := by positivity
  have hchain : (4 : ℝ) ^ (-((P.ell₂ : ℝ) ^ 2)) * (2 : ℝ) ^ (-(P.q₂ : ℝ) / 3)
        * (2 : ℝ) ^ (1 - (P.ell₂ : ℝ) ^ 2 - (P.q₂ : ℝ) / 3)
      ≤ midProb H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)
          (fun w => Ψ w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left h510 hnn) hstep2)
    rw [← two_rpow_merge (P.ell₂ : ℝ) (P.q₂ : ℝ), ← hη]
    ring
  exact lt_of_lt_of_le (lt_of_lt_of_le (k_rpow_neg_half_lt P) hchain) hval

end DerivedStrategy

/-! ## Lemma 5.19: soundness of `Game2a` -/

section Lemma519

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Lemma 5.19 (Game2a soundness) of TR26-179.**  Assume Condition 3.9, that `H` has an edge, and
that in every `4^r`-colouring of `H` at least an `ε` fraction of the edges are monochromatic
(`NoCasePow H 4 r ε`).  Then

`val(Game2a[H, k, ℓ₂, q₁, q₂, β]) ≤ 2^{-q₂/4}`.

The paper's proof, assembled here: by `value_game2a_le_of_forall_supported_tables` it suffices
to bound `Vrf_{F,G}` for every pair of tables with `F` supported.  Suppose some pair exceeds
`2^{-q₂/4}`.  Its `2^{1-q₂/3}`-pruning `(F', G)` still has `Vrf_{F',G} ≥ 2^{1-q₂/3}`
(Proposition 5.18 and `q₂ ≥ 24`, via `two_mul_rpow_le`), so Equation (5.10) applies, and Steps 1-2
of §5.3.3 turn `(F', G)` into a `Game1b[H, k, q₁, q₂, r, β]` strategy of value more than
`k^{-1/2}`, contradicting Lemma 4.25 (`Hardness.FourToOne.Outer.value_game1b_le`).

`C₃`, `h₃₃` and `hell₂` are Lemma 5.16's hypotheses (`prob_goodForms_nonempty_cond_ge`): `C₃` is
Theorem 3.3's absolute constant and `hell₂` is the paper's "`C` sufficiently large", which
Table 1 does not by itself supply. -/
theorem value_game2a_le_pow.{u} {C C₃ : ℝ} {V : Type u} [Fintype V] [LinearOrder V]
    (P : Condition39 C) {q₁ : ℕ}
    (hq₁ : q₁ ≤ 6 * P.ell₁ * 4 ^ P.ell₁) {H : Hypergraph3 V}
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [Nonempty (EdgeChoice H P.k)] (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game2a H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P)).value
      ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 4) := by
  classical
  have hqℓ : P.q₂ ≤ P.ell₂ := by exact_mod_cast P.q₂_le_ell₂
  refine value_game2a_le_of_forall_supported_tables hqℓ fun F G hFsup => ?_
  by_contra hcon
  rw [not_le] at hcon
  set η : ℝ := (2 : ℝ) ^ (1 - (P.q₂ : ℝ) / 3) with hη
  have hηpos : 0 < η := by rw [hη]; positivity
  set F' := pruneTable H P.k P.ell₂ q₁ P.q₂ (betaNN P) (betaNN_le_one P) F G η with hF'
  -- Proposition 5.18 plus `q₂ ≥ 24`
  have h518 := vrfProb_pruneTable_ge (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P)
    F G hηpos.le
  have hnum := two_mul_rpow_le P
  have hF'val : η ≤ vrfProb (ℓ₂ := P.ell₂) (q₂ := P.q₂) (hβ := betaNN_le_one P) F' G := by
    rw [hF']
    linarith
  -- Equation (5.10)
  have hF'sup : SupportedAlice F' := by
    rw [hF']; exact supportedAlice_pruneTable F G η hFsup
  have h510 := prob_goodForms_nonempty_ge P hq₁ hC₃ h₃₃ hell₂ F' G hF'sup hF'val
  -- Steps 1 and 2: the derived `Game1b` strategy
  have hgt := value_game1b_gt_of_prob_goodForms P F' G
    (fun y hy => vrfQ_pruneTable_ge F G y hy) h510
  -- Lemma 4.25
  have h425 := value_game1b_le P hq₁ (H := H) hHne hH
  linarith

end Lemma519

end Middle

end

end Hardness.FourToOne
