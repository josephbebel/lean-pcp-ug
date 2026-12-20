import UniqueGames.DKKMS.AgreementTest.AgrOn
import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.Reduction.UnfoldedGame
import UniqueGames.DKKMS.Soundness.Players
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.DKKMS.Soundness.LemAux
import UniqueGames.DKKMS.Reduction.Covering
import UniqueGames.DKKMS.AgreementTest.Hypothesis
import UniqueGames.DKKMS.TestSide.TrivialMeet
import UniqueGames.DKKMS.TestSide.Assembly
import UniqueGames.DKKMS.ListDecoding.FlagSampling
import UniqueGames.DKKMS.Statements
import UniqueGames.DKKMS.Soundness.Regime
import Games.Rao.Theorem4
import Mathlib.Algebra.Order.Chebyshev
import UniqueGames.DKKMS.Soundness.OuterGameSetup
import UniqueGames.DKKMS.Soundness.OuterBlockGame

/-!
# DKKMS Section 5.2: the proof of the soundness lemma

This file completes the proof of the soundness lemma of Section 5.2 of Dinur, Khot, Kindler,
Minzer and Safra (DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*, continuing
`UniqueGames.DKKMS.Soundness.OuterGameSetup` (which gives the overview of the argument) and
`UniqueGames.DKKMS.Soundness.OuterBlockGame`.  It contains:

* `lem_aux` and `lem_aux_conditional`: the auxiliary lemma of Section 5.2, that
  `dim(W ∩ X_V) = |V| - r` with high probability over the restriction `V`;
* `unfoldedValue_eq_avgOn_pOfTuple`: the value of a pair of tables is `E_U[p(U)]`;
* `eq1` and `claim_high_agr`: the paper's equation (eq1) and its claim
  `agr(F_U) ≥ p(U)² - O(√β k^{1/4} 2^ℓ)`;
* `event_one`, `event_two`, `event_three` and `avgOn_event_one_two_three`: the three events
  `E₁, E₂, E₃` of the proof and the bound `Pr[E₁ ∧ E₂ ∧ E₃] ≥ δα(ℓ)/4` on their conjunction;
* the players' randomized strategies of the outer PCP game, their derandomization, and the good
  event `GoodEvent` on which they win;
* `lem_s`, the soundness lemma.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## The auxiliary lemma of Section 5.2 -/

open Boolean
omit [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **Unconditional form of the auxiliary lemma of Section 5.2.**  For a fixed tuple `U` and a
subspace `W ⊆ X_U` of codimension `r`, a random restriction `V` (drawn with `restrictionWeight`)
satisfies `dim(W ∩ X_V) = |V| - r` except with probability at most `2^{3q+r+1}β`.

The paper's lemma conditions the restriction on the revealed `q`-space `Q`.  That conditional
estimate is `lem_aux_conditional` below, and it is the one the proof of `lem_s` uses; the
unconditional distribution cannot replace it there.  In this unconditional estimate `q` only
contributes slack.

The hypothesis `0 ≤ β ≤ 1` is needed.  For `β < 0` the left-hand side `1 - 2^{3q+r+1}β` grows
linearly in `|β|` while the right-hand side is a signed combination that grows only like
`(1-β/3)^r`; at `q = 0`, `r = 20`, `β = -0.001` the left side is about `2098` and the right side
about `1.0067`.  In the paper `β` is a probability.

The proof is `lem_aux_uncond` (in `UniqueGames.DKKMS.Soundness.LemAux`), which has the better
constant `2^r`.  It replaces the paper's dual union bound over the `2^r` linear combinations
cutting out `W` by the equivalent primal one: the event is `W ⊔ X_V = X_U`
(`finrank_inf_add_eq_iff`), its failure is witnessed by one of the at most `2^r` hyperplanes of
`X_U` containing `W` (`exists_hyperplane_of_sup_ne`, `card_hyperplanes_le`), and each such
hyperplane misses a standard basis vector `e_a` with `a` a variable of `U`, so it is hit only when
`a ∉ V`, which happens with probability `β` (`wexp_coordSpace_le_le`). -/
theorem lem_aux (inst : ThreeLin ι E) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (q r : ℕ) (U : Finset E)
    (Wsub : Submodule F2 (Space ι)) (hW : Wsub ≤ inst.varSpace U)
    (hcodim : Module.finrank F2 Wsub + r = Module.finrank F2 (inst.varSpace U)) :
    1 - 2 ^ (3 * q + r + 1) * β
      ≤ wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
          if Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
              Submodule F2 (Space ι))) + r
              = (restrVars inst U p).card then (1 : ℝ) else 0 := by
  refine le_trans ?_ (lem_aux_uncond inst β h0 h1 r U Wsub hW hcodim)
  have hpow : (2 : ℝ) ^ r ≤ 2 ^ (3 * q + r + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have := mul_le_mul_of_nonneg_right hpow h0
  linarith

/-! ## The value of a pair of tables -/

open Grassmann Boolean
open Classical in
/-- The constraint of `G_unfolded` at a flat edge, read off a pair of tables. -/
def unfoldedAccepts (inst : ThreeLin ι E) (ell : ℕ)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    (x : EdgeIndex ι E ell) : Prop :=
  ∃ h : (x.2.1 : Submodule F2 (Space ι)) ≤ (x.2.2 : Submodule F2 (Space ι)),
    resLE h (A x.1.1 x.2.2) = B (restrVars inst x.1.1 x.1.2) x.2.1

open Grassmann Boolean
open Classical in
/-- The unfolded value of a pair of tables `A` (on the `A` side) and `B` (on the `B` side): the
weighted fraction of constraints of `G_unfolded` they satisfy.

This is `WeightedGame.value` of `unfoldedGame` at the assignment `(A, B)`
(`unfoldedValue_eq_value`), written without the hypotheses `unfoldedGame` needs. -/
def unfoldedValue (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) : ℝ :=
  ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x *
    (if unfoldedAccepts inst ell A B x then (1 : ℝ) else 0)

open Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `unfoldedValue` is the value of `unfoldedGame` at the assignment `(A, B)`. -/
theorem unfoldedValue_eq_value {β : ℝ} {k : ℕ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) :
    unfoldedValue inst β ell k A B
      = (unfoldedGame inst β ell k h0 h1 hne hell).value
          { labelA := fun a => A a.1 a.2, labelB := fun b => B b.1 b.2 } := by
  rw [WeightedGame.value, wexp, unfoldedValue]
  rfl

open Boolean Grassmann
open Classical in
/-- `p(U)`, the fraction of constraints satisfied by `A, B` after picking the tuple `U`. -/
def pOfTuple (inst : ThreeLin ι E) (β : ℝ) (ell : ℕ) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
    Probability.avgOn (zoomB inst ell U p) fun Lp =>
      Probability.avgOn (zoomA inst ell U Lp) fun L =>
        if ∃ h : (Lp : Submodule F2 (Space ι)) ≤ (L : Submodule F2 (Space ι)),
            resLE h (A U L) = B (restrVars inst U p) Lp
          then (1 : ℝ) else 0

open Boolean Grassmann
omit [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `p(U)` is a probability: it is nonnegative. -/
theorem pOfTuple_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) :
    0 ≤ pOfTuple inst β ell U A B := by
  classical
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_nonneg fun p _ => ?_
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun Lp _ => ?_
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => ?_
  split <;> norm_num

open Grassmann Boolean
omit [Fintype E] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `p(U)` is a probability: it is at most `1`. -/
theorem pOfTuple_le_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) :
    pOfTuple inst β ell U A B ≤ 1 := by
  classical
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le fun p _ => ?_
  refine Soundness.avgOn_le_one fun Lp _ => ?_
  refine Soundness.avgOn_le_one fun L _ => ?_
  split <;> norm_num

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- **`E_U[p(U)]` is the unfolded value.**  The paper opens the proof of the soundness lemma
with

> Let `p(U)` denote the fraction of constraints satisfied by `A, B` after picking `U`.  So
> `E_U[p(U)] ≥ δ`.

which is this identity read against the hypothesis of the soundness lemma.  It connects that
hypothesis, a bound on the value, with `pOfTuple`, the quantity `claim_high_agr` is about.

The proof is the flattening identity `sum_edgeIndexSet_eq_avgOn`, in the version that lets the
integrand see the whole flat edge; the ordinary `graphExp_eq_sum` does not apply, because the
acceptance indicator reads `V` (see the module docstring of
`UniqueGames.DKKMS.Reduction.UnfoldedGame`). -/
theorem unfoldedValue_eq_avgOn_pOfTuple (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp) :
    unfoldedValue inst β ell k A B
      = Probability.avgOn (legitTuples inst k) fun U => pOfTuple inst β ell U A B := by
  classical
  rw [unfoldedValue, sum_edgeSupport, sum_edgeIndexSet_eq_avgOn]
  refine avgOn_congr _ fun U _ => ?_
  rw [pOfTuple]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  beta_reduce
  rw [subspaceExp_eq_zoom]
  exact avgOn_congr _ fun Lp _ => avgOn_congr _ fun L _ => if_congr Iff.rfl rfl rfl

/-- **The squaring step of the high-agreement claim.**  If `a - e ≤ b` for probabilities `a, b`
and an error `e ≥ 0`, then `a² - 3e ≤ b²`.

The factor `3` is what `(b+e)² = b² + 2be + e²` costs when `b ≤ 1` and `e ≤ 1`; for `e > 1` the
bound is trivial because `a² ≤ 1 < 3e`. -/
theorem sq_sub_le_sq_of_sub_le {a b e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (he : 0 ≤ e) (h : a - e ≤ b) :
    a ^ 2 - 3 * e ≤ b ^ 2 := by
  rcases le_or_gt e 1 with he1 | he1
  · nlinarith
  · nlinarith

/-! ## Rewriting `𝓛` and `𝓛'` as averages

`UniqueGames.DKKMS.Reduction.Covering` states the covering property for the two weightings
`uniformVarDist` and `coveringDist` on all of `Gr(X,m)`.  The soundness argument meets them as
uniform averages over zoom windows.  The lemmas below translate between the two. -/

open Grassmann Boolean
omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `𝓛`-weighted sums are uniform averages over `Gr(X_U, m)`. -/
theorem wexp_uniformVarDist (m : ℕ) (U : Finset E) (f : GrVertex m (Space ι) → ℝ) :
    wexp Finset.univ (uniformVarDist inst m U) f
      = Probability.avgOn (zoom m (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)) f := by
  classical
  set S := zoom m (⊥ : Submodule F2 (Space ι)) (inst.varSpace U) with hS
  have hpt : ∀ L : GrVertex m (Space ι), uniformVarDist inst m U L * f L
      = if L ∈ S then ((S.card : ℝ))⁻¹ * f L else 0 := by
    intro L
    simp only [uniformVarDist, hS]
    split <;> ring
  rw [wexp, Finset.sum_congr rfl (fun L _ => hpt L), Finset.sum_ite_mem, Finset.univ_inter,
    avgOn_eq_sum_inv]

open Boolean Grassmann
omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **Conditioning the uniform `ell`-space distribution on `Q ≤ L` is the uniform zoom
average.**  This is the `𝓛_Q` side of the definition of a smooth `Q`, in the form used in the
proof of the soundness lemma. -/
theorem wexp_condDist_uniformVarDist {U : Finset E} {Q : Submodule F2 (Space ι)} {q : ℕ}
    (hQW : Q ≤ inst.varSpace U) (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (hell : ell ≤ Module.finrank F2 (inst.varSpace U))
    (f : GrVertex ell (Space ι) → ℝ) :
    wexp Finset.univ
        (condDist (uniformVarDist inst ell U)
          (zoom ell Q (inst.varSpace U))) f
      = Probability.avgOn (zoom ell Q (inst.varSpace U)) f := by
  classical
  set S := zoom ell Q (inst.varSpace U) with hS
  set T := zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U) with hT
  have hST : S ⊆ T := by
    intro L hL
    exact mem_zoom.2 ⟨bot_le, (mem_zoom.1 hL).2⟩
  have hSne : S.Nonempty := zoom_nonempty hQW (by rw [hQ]; exact hq) hell
  have hTne : T.Nonempty := zoom_nonempty bot_le (by simp) hell
  have hScard : ((S.card : ℝ)) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.2 hSne
  have hTcard : ((T.card : ℝ)) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.2 hTne
  have hmass : ∑ y ∈ S, uniformVarDist inst ell U y = (S.card : ℝ) * (T.card : ℝ)⁻¹ := by
    calc ∑ y ∈ S, uniformVarDist inst ell U y
        = ∑ _y ∈ S, (T.card : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [uniformVarDist, ite_eq_left (hST hy), hT]
      _ = (S.card : ℝ) * (T.card : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ L : GrVertex ell (Space ι),
      condDist (uniformVarDist inst ell U) S L
        = if L ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    intro L
    rw [condDist]
    by_cases hLS : L ∈ S
    · rw [ite_eq_left hLS, uniformVarDist, ite_eq_left (hST hLS), hmass, hT]
      field_simp
      have hTne' : (grSlice ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty := hTne
      simp [hLS, hScard, hTne']
    · simp [hLS]
  rw [wexp, Finset.sum_congr rfl (fun L _ => by rw [hS, hpoint L]),
    sum_univ_ite_mem_mul, avgOn_eq_sum_inv]

open Boolean Grassmann
omit [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **A smooth `Q` transfers a uniform conditional average to the conditioned covering
distribution.**  For a smooth `Q` and `|f| ≤ 1`, the average of `f` over `Zoom[Q, X_U]` exceeds
its expectation under `coveringDist` conditioned on `Q ≤ L` by at most
`2·√β k^{1/4} 2^{ℓ+5}`.  This is the first use of the conditional covering lemma of Section 4.4 in
the proof of the soundness lemma; the factor `2` comes from `abs_wexp_sub_wexp_le`. -/
theorem avgOn_sub_le_wexp_condDist_covering {β : ℝ} {k q : ℕ} {U : Finset E}
    (Q : GrVertex q (Space ι))
    (hQW : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U) (hq : q ≤ ell)
    (hell : ell ≤ Module.finrank F2 (inst.varSpace U))
    (hsmooth : Smooth inst β ell k U Q) (f : GrVertex ell (Space ι) → ℝ)
    (hf : ∀ L, |f L| ≤ 1) :
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)) f
        - 2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5))
      ≤ wexp Finset.univ
          (condDist (coveringDist inst β ell U)
            (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) f := by
  have htrans := abs_wexp_sub_wexp_le
    (condDist (uniformVarDist inst ell U)
      (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
    (condDist (coveringDist inst β ell U)
      (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) f hf
  rw [wexp_condDist_uniformVarDist hQW Q.2 hq hell] at htrans
  have hgap := (abs_le.1 htrans).2
  norm_num at hgap
  have hgap' : Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)) f
      ≤ 2 * statDist
          (condDist (uniformVarDist inst ell U)
            (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
          (condDist (coveringDist inst β ell U)
            (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
        + wexp Finset.univ
          (condDist (coveringDist inst β ell U)
            (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) f := by
    simpa only [zoom] using hgap
  have hsd := mul_le_mul_of_nonneg_left hsmooth (by norm_num : (0 : ℝ) ≤ 2)
  calc Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)) f
          - 2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5))
      ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)) f
          - 2 * statDist
            (condDist (uniformVarDist inst ell U)
              (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
            (condDist (coveringDist inst β ell U)
              (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) :=
        sub_le_sub_left hsd _
    _ ≤ wexp Finset.univ
          (condDist (coveringDist inst β ell U)
            (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) f := by
        linarith [hgap']

open Grassmann Boolean
omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The same for the components of `𝓛'`, the uniform distributions on the `Gr(X_V, m)`. -/
theorem wexp_uniformCoordDist (m : ℕ) (W : Finset ι) (f : GrVertex m (Space ι) → ℝ) :
    wexp Finset.univ (uniformCoordDist m W) f
      = Probability.avgOn (zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace W)) f := by
  classical
  set S := zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace W) with hS
  have hpt : ∀ L : GrVertex m (Space ι), uniformCoordDist m W L * f L
      = if L ∈ S then ((S.card : ℝ))⁻¹ * f L else 0 := by
    intro L
    simp only [uniformCoordDist, hS]
    split <;> ring
  rw [wexp, Finset.sum_congr rfl (fun L _ => hpt L), Finset.sum_ite_mem, Finset.univ_inter,
    avgOn_eq_sum_inv]

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **One covering component's containment mass.**  For a fixed variable set `V`, the chance
that a uniform `ell`-space of `X_V` contains `Q` is `grCard ell q` times the uniform mass of the
particular `q`-space `Q`.  The statement includes the case `Q ≰ X_V`, where both sides are `0`. -/
theorem sum_zoom_uniformCoordDist_eq {V : Finset ι} {Q : GrVertex q (Space ι)}
    (hq : q ≤ ell) (hell : ell ≤ V.card) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V), uniformCoordDist ell V L
      = grCard ell q * uniformCoordDist q V Q := by
  classical
  set W := coordSpace (ι := ι) V with hW
  set A := zoom q (⊥ : Submodule F2 (Space ι)) W with hA
  set B := zoom ell (Q : Submodule F2 (Space ι)) W with hB
  set C := zoom ell (⊥ : Submodule F2 (Space ι)) W with hC
  by_cases hQW : (Q : Submodule F2 (Space ι)) ≤ W
  · have hAne : A.Nonempty := zoom_nonempty bot_le (by simp) (by
      rw [hW, finrank_coordSpace]
      exact le_trans hq hell)
    have hCne : C.Nonempty := zoom_nonempty bot_le (by simp) (by
      rw [hW, finrank_coordSpace]
      exact hell)
    have hAR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hAne
    have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hCne
    have hinc := card_zoom_bot_mul_card_zoom hQW Q.2 hq
    rw [← hA, ← hB, ← hC] at hinc
    have hsum : ∑ L ∈ B, uniformCoordDist ell V L = (B.card : ℝ) * (C.card : ℝ)⁻¹ := by
      calc ∑ L ∈ B, uniformCoordDist ell V L
          = ∑ _L ∈ B, (C.card : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun L hL => ?_
              rw [uniformCoordDist, ite_eq_left (mem_zoom.2 ⟨bot_le, (mem_zoom.1 hL).2⟩),
                ← hW, ← hC]
        _ = (B.card : ℝ) * (C.card : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, uniformCoordDist, ite_eq_left (by
      exact mem_zoom.2 ⟨bot_le, by simpa [hW] using hQW⟩), ← hW, ← hA]
    field_simp
    nlinarith [hinc]
  · have hBempty : B = ∅ := by
      ext L
      simp only [Finset.notMem_empty, iff_false]
      intro hL
      exact hQW (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
    rw [hBempty, Finset.sum_empty, zero_eq_mul]
    exact Or.inr (by
      rw [uniformCoordDist, ite_eq_right]
      intro hmem
      exact hQW (by simpa [hW] using (mem_zoom.1 hmem).2))

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **The fixed-component numerator identity.**  On one restriction variable set `V`, the
conditioned numerator is its containment mass times the uniform average on
`Zoom[Q,X_V]`.  Combined with `sum_zoom_uniformCoordDist_eq` this expresses that mass in the outer
game's `q`-space normalization. -/
theorem sum_zoom_uniformCoordDist_mul_eq {V : Finset ι} {Q : GrVertex q (Space ι)}
    (hq : q ≤ ell) (hell : ell ≤ V.card) (f : GrVertex ell (Space ι) → ℝ) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V),
        uniformCoordDist ell V L * f L
      = grCard ell q * uniformCoordDist q V Q *
          Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V)) f := by
  classical
  set B := zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V) with hB
  set C := zoom ell (⊥ : Submodule F2 (Space ι)) (coordSpace V) with hC
  have hCne : C.Nonempty := zoom_nonempty bot_le (by simp) (by rw [finrank_coordSpace]; exact hell)
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hCne
  have hmass := sum_zoom_uniformCoordDist_eq (V := V) (Q := Q) hq hell
  rw [← hB] at hmass
  have hfactor : ∑ L ∈ B, uniformCoordDist ell V L * f L
      = (∑ L ∈ B, uniformCoordDist ell V L) * Probability.avgOn B f := by
    by_cases hBne : B.Nonempty
    · have hBR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hBne
      have hweight : ∀ L ∈ B, uniformCoordDist ell V L = (C.card : ℝ)⁻¹ := by
        intro L hL
        rw [uniformCoordDist, ite_eq_left (mem_zoom.2 ⟨bot_le, (mem_zoom.1 hL).2⟩), ← hC]
      have hnum : ∑ L ∈ B, uniformCoordDist ell V L * f L
          = (C.card : ℝ)⁻¹ * ∑ L ∈ B, f L := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun L hL => by rw [hweight L hL]
      have hmassC : ∑ L ∈ B, uniformCoordDist ell V L
          = (B.card : ℝ) * (C.card : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl (fun L hL => by rw [hweight L hL]),
          Finset.sum_const, nsmul_eq_mul]
      rw [avgOn_eq_sum_inv, ← Finset.mul_sum, hnum, hmassC]
      field_simp
    · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      simp [hBe]
  rw [hfactor, hmass]

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- The same component mass read on the ambient conditioning event `Zoom[Q,W]`.  If
`X_V ≤ W`, `uniformCoordDist` vanishes on every member of that event lying outside `X_V`. -/
theorem sum_zoom_uniformCoordDist_eq_of_le {V : Finset ι} {Q : GrVertex q (Space ι)}
    {W : Submodule F2 (Space ι)} (hVW : coordSpace V ≤ W) (hq : q ≤ ell)
    (hell : ell ≤ V.card) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) W, uniformCoordDist ell V L
      = grCard ell q * uniformCoordDist q V Q := by
  classical
  have hsub : zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V)
      ⊆ zoom ell (Q : Submodule F2 (Space ι)) W := by
    intro L hL
    exact mem_zoom.2 ⟨(mem_zoom.1 hL).1, le_trans (mem_zoom.1 hL).2 hVW⟩
  calc ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) W, uniformCoordDist ell V L
      = ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V),
          uniformCoordDist ell V L :=
        (Finset.sum_subset hsub fun L hLW hnot => by
          rw [uniformCoordDist, ite_eq_right]
          intro hLV
          exact hnot (mem_zoom.2 ⟨(mem_zoom.1 hLW).1, (mem_zoom.1 hLV).2⟩)).symm
    _ = grCard ell q * uniformCoordDist q V Q := sum_zoom_uniformCoordDist_eq hq hell

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- The fixed-component numerator identity on the ambient conditioning event `Zoom[Q,W]`. -/
theorem sum_zoom_uniformCoordDist_mul_eq_of_le {V : Finset ι} {Q : GrVertex q (Space ι)}
    {W : Submodule F2 (Space ι)} (hVW : coordSpace V ≤ W) (hq : q ≤ ell)
    (hell : ell ≤ V.card) (f : GrVertex ell (Space ι) → ℝ) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) W, uniformCoordDist ell V L * f L
      = grCard ell q * uniformCoordDist q V Q *
          Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V)) f := by
  classical
  have hsub : zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V)
      ⊆ zoom ell (Q : Submodule F2 (Space ι)) W := by
    intro L hL
    exact mem_zoom.2 ⟨(mem_zoom.1 hL).1, le_trans (mem_zoom.1 hL).2 hVW⟩
  calc ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) W, uniformCoordDist ell V L * f L
      = ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (coordSpace V),
          uniformCoordDist ell V L * f L :=
        (Finset.sum_subset hsub fun L hLW hnot => by
          rw [uniformCoordDist, ite_eq_right, zero_mul]
          intro hLV
          exact hnot (mem_zoom.2 ⟨(mem_zoom.1 hLW).1, (mem_zoom.1 hLV).2⟩)).symm
    _ = _ := sum_zoom_uniformCoordDist_mul_eq hq hell f

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **Changing one restricted equation back to a whole equation costs at most
`2^{2(q+1)}` in its `Q`-likelihood.**  The paired variable set gains exactly two coordinates. -/
theorem uniformCoordDist_le_of_subset_card_add_two {V V' : Finset ι}
    {Q : GrVertex q (Space ι)} (hVV' : V ⊆ V') (hcard : V'.card = V.card + 2)
    (hqV : q ≤ V.card) :
    uniformCoordDist q V Q ≤ 2 ^ (2 * (q + 1)) * uniformCoordDist q V' Q := by
  classical
  have hcoord : coordSpace V ≤ coordSpace V' := by
    intro x hx i hi
    exact (mem_coordSpace.1 hx) i fun hiV => hi (hVV' hiV)
  by_cases hQV : Q ∈ zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)
  · have hQV' : Q ∈ zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V') :=
      mem_zoom.2 ⟨bot_le, (mem_zoom.1 hQV).2.trans hcoord⟩
    rw [uniformCoordDist, ite_eq_left hQV, uniformCoordDist, ite_eq_left hQV']
    have hcount := grCard_le_pow_mul_grCard_sub q 2 V'.card (by omega)
    have hshift : V'.card - 2 = V.card := by omega
    rw [hshift] at hcount
    have hzoomV : (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card
        = grCard V.card q := by rw [card_zoom_bot, finrank_coordSpace]
    have hzoomV' : (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card
        = grCard V'.card q := by rw [card_zoom_bot, finrank_coordSpace]
    rw [← hzoomV, ← hzoomV'] at hcount
    have hVne : (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).Nonempty :=
      zoom_nonempty bot_le (by simp) (by rw [finrank_coordSpace]; exact hqV)
    have hV'ne : (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).Nonempty :=
      zoom_nonempty bot_le (by simp) (by rw [finrank_coordSpace]; omega)
    have hVpos : (0 : ℝ) <
        ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hVne
    have hV'pos : (0 : ℝ) <
        ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hV'ne
    have hcountR :
        ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ)
          ≤ 2 ^ (2 * (q + 1)) *
            ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ) := by
      exact_mod_cast hcount
    calc
      (((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ))⁻¹
          = ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ) *
              (((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ) *
                ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ))⁻¹ := by
            field_simp
      _ ≤ (2 ^ (2 * (q + 1)) *
              ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ)) *
              (((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ) *
                ((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hcountR (by positivity)
      _ = 2 ^ (2 * (q + 1)) *
            (((zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V')).card : ℝ))⁻¹ := by
            field_simp
  · rw [uniformCoordDist, ite_eq_right hQV]
    exact mul_nonneg (by positivity) (uniformCoordDist_nonneg q V' Q)

open Grassmann Boolean
omit [Fintype E] in
omit [Fintype (Space ι)] in
open Classical in
/-- **Conditional hyperplane estimate, in cleared form.**  If `H` does not contain `X_U`, the
restrictions `V` with `X_V ≤ H`, weighted by `restrictionWeight β U V · uniformCoordDist q V Q`,
have total mass at most `2^{3q+2}β · coveringDist β q U Q`: conditioning the restriction on the
revealed `q`-space `Q` costs at most a factor `2^{3q+2}`.  The paper has `2^{3q+1}`; the extra
factor `2` also covers `q = 0`. -/
theorem sum_restrictionWeight_uniformCoordDist_coordSpace_le_le {β : ℝ}
    (h0 : 0 ≤ β) (hβ : β ≤ 1 / 3) {U : Finset E} (hU : inst.Legit U)
    (hqU : q ≤ U.card) (Q : GrVertex q (Space ι))
    {H : Submodule F2 (Space ι)} (hH : ¬ inst.varSpace U ≤ H) :
    ∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
          (if coordSpace (restrVars inst U p) ≤ H then (1 : ℝ) else 0)
      ≤ 2 ^ (3 * q + 2) * β * coveringDist inst β q U Q := by
  classical
  rw [inst.varSpace_eq_coordSpace U] at hH
  obtain ⟨a, haS, haH⟩ := exists_unitVec_notMem hH
  obtain ⟨e₀, he₀, ha⟩ := Finset.mem_biUnion.1 haS
  let a₀ : {e // e ∈ U} := ⟨e₀, he₀⟩
  let setChoice (p : ∀ e ∈ U, Option ι) (o : Option ι) : ∀ e ∈ U, Option ι :=
    fun e he => if e = e₀ then o else p e he
  let restWeight (p : ∀ e ∈ U, Option ι) : ℝ :=
    ∏ x ∈ U.attach.erase a₀, stepWeight inst β x.1 (p x.1 x.2)
  have hset_at (p : ∀ e ∈ U, Option ι) (o : Option ι) :
      setChoice p o e₀ he₀ = o := by simp [setChoice]
  have hweight (p : ∀ e ∈ U, Option ι) :
      restrictionWeight inst β U p = stepWeight inst β e₀ (p e₀ he₀) * restWeight p := by
    rw [restrictionWeight]
    dsimp only [restWeight]
    exact (Finset.mul_prod_erase U.attach
      (fun x => stepWeight inst β x.1 (p x.1 x.2)) (Finset.mem_attach U a₀)).symm
  have hrest (p : ∀ e ∈ U, Option ι) (o : Option ι) :
      restWeight (setChoice p o) = restWeight p := by
    dsimp only [restWeight]
    exact Finset.prod_congr rfl fun x hx => by
      have hne : x.1 ≠ e₀ := by
        intro heq
        apply (Finset.mem_erase.1 hx).1
        exact Subtype.ext heq
      simp [setChoice, hne]
  let R := restrictionFinset inst U
  let fiber (o : Option ι) := R.filter fun p => p e₀ he₀ = o
  let base (p : ∀ e ∈ U, Option ι) :=
    restWeight p * uniformCoordDist q (restrVars inst U p) Q
  let C : ℝ := 2 ^ (2 * (q + 1))
  have hβ1 : β ≤ 1 := by linarith
  have hrest_nonneg (p : ∀ e ∈ U, Option ι) : 0 ≤ restWeight p := by
    dsimp only [restWeight]
    exact Finset.prod_nonneg fun x _ => stepWeight_nonneg h0 hβ1 x.1 (p x.1 x.2)
  have hvalid_away (p : ∀ e ∈ U, Option ι) (hr : restWeight p ≠ 0)
      {e : E} (he : e ∈ U) (hne : e ≠ e₀) {i : ι} (hpi : p e he = some i) :
      i ∈ inst.vars e := by
    have hx : (⟨e, he⟩ : {x // x ∈ U}) ∈ U.attach.erase a₀ := by
      rw [Finset.mem_erase]
      exact ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_attach U _⟩
    have hstep : stepWeight inst β e (p e he) ≠ 0 := by
      intro hz
      apply hr
      dsimp only [restWeight]
      exact Finset.prod_eq_zero hx (by simpa using hz)
    rw [hpi, stepWeight_some] at hstep
    by_contra hi
    simp [hi] at hstep
  have hfiberComp (i : ι) (hi : i ∈ inst.vars e₀) :
      ∑ p ∈ fiber (some i), base p ≤ C * ∑ p ∈ fiber none, base p := by
    have hpoint : ∀ p ∈ fiber (some i), base p ≤ C * base (setChoice p none) := by
      intro p hp
      by_cases hr : restWeight p = 0
      · simp [base, hr, hrest]
      · have hp_at : p e₀ he₀ = some i := (Finset.mem_filter.1 hp).2
        have hpvalid : inst.ValidRestriction U (toRestriction U p) := by
          apply validRestriction_toRestriction
          intro e he j hpj
          by_cases heq : e = e₀
          · subst e
            have : some j = some i := by rw [← hpj, hp_at]
            simpa using (Option.some.inj this ▸ hi)
          · exact hvalid_away p hr he heq hpj
        let p₀ := setChoice p none
        have hp₀valid : inst.ValidRestriction U (toRestriction U p₀) := by
          apply validRestriction_toRestriction
          intro e he j hpj
          by_cases heq : e = e₀
          · subst e
            simp [p₀, hset_at] at hpj
          · apply hpvalid e he j
            rw [toRestriction_mem he]
            simpa [p₀, setChoice, heq] using hpj
        have hsub : restrVars inst U p ⊆ restrVars inst U p₀ := by
          intro x hx
          obtain ⟨e, he, hxe⟩ := mem_restrictVars.1 hx
          refine mem_restrictVars.2 ⟨e, he, ?_⟩
          by_cases heq : e = e₀
          · subst e
            have hc : toRestriction U p e₀ = some i := by
              rw [toRestriction_mem he₀]
              exact hp_at
            have hc₀ : toRestriction U p₀ e₀ = none := by
              rw [toRestriction_mem he₀]
              exact hset_at p none
            rw [keptVars_some hc] at hxe
            rw [keptVars_none hc₀]
            have hxi : x = i := by simpa using hxe
            exact hxi ▸ hi
          · have hc : toRestriction U p₀ e = toRestriction U p e := by
              simp [toRestriction_mem he, p₀, setChoice, heq]
            rw [keptVars, hc]
            exact hxe
        have hwhole : wholeSet U (toRestriction U p₀)
            = insert e₀ (wholeSet U (toRestriction U p)) := by
          ext e
          by_cases he : e ∈ U
          · by_cases heq : e = e₀
            · subst e
              simp [mem_wholeSet, he₀, p₀, hset_at]
            · simp [mem_wholeSet, he, p₀, setChoice, heq, toRestriction_mem]
          · have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
            simp [mem_wholeSet, he, hne]
        have hnot : e₀ ∉ wholeSet U (toRestriction U p) := by
          simp [mem_wholeSet, he₀, hp_at]
        have hcardPair : (restrVars inst U p₀).card = (restrVars inst U p).card + 2 := by
          change (restrictVars inst U (toRestriction U p₀)).card =
            (restrictVars inst U (toRestriction U p)).card + 2
          rw [card_restrictVars_eq hU hp₀valid, card_restrictVars_eq hU hpvalid,
            hwhole, Finset.card_insert_of_notMem hnot]
          omega
        have hlike := uniformCoordDist_le_of_subset_card_add_two hsub hcardPair
          (hqU.trans (le_card_restrictVars hU hpvalid)) (Q := Q)
        have hr0 : restWeight p₀ = restWeight p := hrest p none
        dsimp only [base, C]
        rw [hr0]
        calc
          restWeight p * uniformCoordDist q (restrVars inst U p) Q
              ≤ restWeight p *
                  (2 ^ (2 * (q + 1)) * uniformCoordDist q (restrVars inst U p₀) Q) :=
                mul_le_mul_of_nonneg_left hlike (hrest_nonneg p)
          _ = 2 ^ (2 * (q + 1)) *
                (restWeight p * uniformCoordDist q (restrVars inst U (setChoice p none)) Q) := by
              simp only [p₀]
              ring
    calc
      ∑ p ∈ fiber (some i), base p
          ≤ ∑ p ∈ fiber (some i), C * base (setChoice p none) :=
            Finset.sum_le_sum hpoint
      _ = ∑ p ∈ fiber none, C * base p := by
        apply Finset.sum_bij (fun p _ => setChoice p none)
        · intro p hp
          rw [Finset.mem_filter]
          exact ⟨mem_restrictionFinset, hset_at p none⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          funext e he
          by_cases h : e = e₀
          · subst e
            have h₁ := (Finset.mem_filter.1 hp₁).2
            have h₂ := (Finset.mem_filter.1 hp₂).2
            simp [h₁, h₂]
          · have := congrFun (congrFun heq e) he
            simpa [setChoice, h] using this
        · intro p hp
          let pᵢ := setChoice p (some i)
          refine ⟨pᵢ, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨mem_restrictionFinset, by simp [pᵢ, hset_at]⟩
          · funext e he
            by_cases h : e = e₀
            · subst e
              simpa [pᵢ, setChoice] using (Finset.mem_filter.1 hp).2.symm
            · simp [pᵢ, setChoice, h]
        · intro p _
          rfl
      _ = C * ∑ p ∈ fiber none, base p := by rw [Finset.mul_sum]
  let dropped : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    if a ∈ restrVars inst U p then 0 else 1
  have hsource :
      (∑ p ∈ R, restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
          (if coordSpace (restrVars inst U p) ≤ H then (1 : ℝ) else 0))
        ≤ ∑ p ∈ R, restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q * dropped p := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hpH : coordSpace (restrVars inst U p) ≤ H
    · have hdrop : a ∉ restrVars inst U p := by
        intro hamem
        exact haH (hpH (unitVec_mem_coordSpace hamem))
      simp [hpH, dropped, hdrop]
    · rw [ite_eq_right hpH, mul_zero]
      exact mul_nonneg
        (mul_nonneg (restrictionWeight_nonneg h0 hβ1 U p)
          (uniformCoordDist_nonneg q (restrVars inst U p) Q)) (by
            by_cases hamem : a ∈ restrVars inst U p <;> simp [dropped, hamem])
  have hbase_nonneg (p : ∀ e ∈ U, Option ι) : 0 ≤ base p := by
    exact mul_nonneg (hrest_nonneg p) (uniformCoordDist_nonneg q (restrVars inst U p) Q)
  let J := (inst.vars e₀).erase a
  have hJcard : J.card = 2 := by
    dsimp only [J]
    rw [Finset.card_erase_of_mem ha, inst.card_vars]
  have hfiberDrop (i : ι) :
      (∑ p ∈ fiber (some i), restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * dropped p)
        ≤ if i ∈ J then β / 3 * ∑ p ∈ fiber (some i), base p else 0 := by
    by_cases hi : i ∈ inst.vars e₀
    · by_cases hia : i = a
      · subst i
        have hzero : ∀ p ∈ fiber (some a), dropped p = 0 := by
          intro p hp
          have hp_at : p e₀ he₀ = some a := (Finset.mem_filter.1 hp).2
          change (if a ∈ restrVars inst U p then 0 else 1) = 0
          rw [ite_eq_left]
          exact mem_restrictVars.2 ⟨e₀, he₀, by
            have hc : toRestriction U p e₀ = some a := by
              rw [toRestriction_mem he₀]
              exact hp_at
            rw [keptVars_some hc]
            simp⟩
        rw [ite_eq_right (by simp [J])]
        exact le_of_eq (Finset.sum_eq_zero fun p hp => by rw [hzero p hp, mul_zero])
      · rw [ite_eq_left (by simp [J, hi, hia])]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_at : p e₀ he₀ = some i := (Finset.mem_filter.1 hp).2
        rw [hweight p, hp_at, stepWeight_some, ite_eq_left hi]
        dsimp only [base]
        have hd : dropped p ≤ 1 := by
          dsimp only [dropped]
          split <;> norm_num
        have hnonneg := mul_nonneg (hrest_nonneg p)
          (uniformCoordDist_nonneg q (restrVars inst U p) Q)
        have hcoef : 0 ≤ β / 3 *
            (restWeight p * uniformCoordDist q (restrVars inst U p) Q) :=
          mul_nonneg (div_nonneg h0 (by norm_num)) hnonneg
        calc
          β / 3 * restWeight p * uniformCoordDist q (restrVars inst U p) Q * dropped p
              = (β / 3 * (restWeight p *
                  uniformCoordDist q (restrVars inst U p) Q)) * dropped p := by ring
          _ ≤ (β / 3 * (restWeight p *
                  uniformCoordDist q (restrVars inst U p) Q)) * 1 :=
            mul_le_mul_of_nonneg_left hd hcoef
          _ = β / 3 * (restWeight p *
                  uniformCoordDist q (restrVars inst U p) Q) := by ring
    · rw [ite_eq_right (by simp [J, hi])]
      refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
      have hp_at : p e₀ he₀ = some i := (Finset.mem_filter.1 hp).2
      rw [hweight p, hp_at, stepWeight_some, ite_eq_right hi, zero_mul, zero_mul]
      ring
  have hsplit :
      (∑ p ∈ R, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * dropped p)
        = ∑ o : Option ι, ∑ p ∈ fiber o, restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q * dropped p := by
    exact (Finset.sum_fiberwise R (fun p => p e₀ he₀)
      (fun p => restrictionWeight inst β U p *
        uniformCoordDist q (restrVars inst U p) Q * dropped p)).symm
  have hnone : ∑ p ∈ fiber none, restrictionWeight inst β U p *
      uniformCoordDist q (restrVars inst U p) Q * dropped p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_at : p e₀ he₀ = none := (Finset.mem_filter.1 hp).2
    have hamem : a ∈ restrVars inst U p := mem_restrictVars.2 ⟨e₀, he₀, by
      have hc : toRestriction U p e₀ = none := by
        rw [toRestriction_mem he₀]
        exact hp_at
      rw [keptVars_none hc]
      exact ha⟩
    have hd : dropped p = 0 := by simp [dropped, hamem]
    rw [hd, mul_zero]
  have hdropSum :
      (∑ p ∈ R, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * dropped p)
        ≤ β * C * ((1 - β) * ∑ p ∈ fiber none, base p) := by
    rw [hsplit, Fintype.sum_option, hnone, zero_add]
    calc
      (∑ i : ι, ∑ p ∈ fiber (some i), restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * dropped p)
          ≤ ∑ i : ι, if i ∈ J then β / 3 * ∑ p ∈ fiber (some i), base p else 0 :=
            Finset.sum_le_sum fun i _ => hfiberDrop i
      _ = ∑ i ∈ J, β / 3 * ∑ p ∈ fiber (some i), base p := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ _i ∈ J, β / 3 * (C * ∑ p ∈ fiber none, base p) := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_left (hfiberComp i (Finset.mem_of_mem_erase hi))
              (div_nonneg h0 (by norm_num))
      _ = 2 * (β / 3 * (C * ∑ p ∈ fiber none, base p)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hJcard]
            norm_num
      _ ≤ β * C * ((1 - β) * ∑ p ∈ fiber none, base p) := by
            have hS0 : 0 ≤ ∑ p ∈ fiber none, base p :=
              Finset.sum_nonneg fun p _ => hbase_nonneg p
            have hC0 : 0 ≤ C := by positivity
            have hcoef : 2 * (β / 3) ≤ β * (1 - β) := by
              nlinarith [mul_nonneg h0 (sub_nonneg.mpr hβ)]
            calc
              2 * (β / 3 * (C * ∑ p ∈ fiber none, base p))
                  = (2 * (β / 3)) * (C * ∑ p ∈ fiber none, base p) := by ring
              _ ≤ (β * (1 - β)) * (C * ∑ p ∈ fiber none, base p) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC0 hS0)
              _ = β * C * ((1 - β) * ∑ p ∈ fiber none, base p) := by ring
  have hgood :
      ∑ p ∈ fiber none, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q
        = (1 - β) * ∑ p ∈ fiber none, base p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by
      have hp_at : p e₀ he₀ = none := (Finset.mem_filter.1 hp).2
      rw [hweight p, hp_at, stepWeight_none]
      simp only [base]
      ring
  have hgood_le :
      ∑ p ∈ fiber none, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q
        ≤ ∑ p ∈ R, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => mul_nonneg (restrictionWeight_nonneg h0 hβ1 U p)
        (uniformCoordDist_nonneg q (restrVars inst U p) Q)
  have hC : C ≤ (2 : ℝ) ^ (3 * q + 2) := by
    dsimp only [C]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  change (∑ p ∈ R, restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
      (if coordSpace (restrVars inst U p) ≤ H then (1 : ℝ) else 0))
    ≤ 2 ^ (3 * q + 2) * β *
      (∑ p ∈ R, restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q)
  rw [← hgood] at hdropSum
  calc
    _ ≤ ∑ p ∈ R, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q * dropped p := hsource
    _ ≤ β * C * ∑ p ∈ fiber none, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q := hdropSum
    _ ≤ β * C * ∑ p ∈ R, restrictionWeight inst β U p *
          uniformCoordDist q (restrVars inst U p) Q :=
        mul_le_mul_of_nonneg_left hgood_le (mul_nonneg h0 (by positivity))
    _ ≤ (2 : ℝ) ^ (3 * q + 2) * β *
          ∑ p ∈ R, restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q := by
        have hsum0 : 0 ≤ ∑ p ∈ R, restrictionWeight inst β U p *
            uniformCoordDist q (restrVars inst U p) Q :=
          Finset.sum_nonneg fun p _ => mul_nonneg (restrictionWeight_nonneg h0 hβ1 U p)
            (uniformCoordDist_nonneg q (restrVars inst U p) Q)
        have hCβ : β * C ≤ (2 : ℝ) ^ (3 * q + 2) * β := by
          calc
            β * C ≤ β * (2 : ℝ) ^ (3 * q + 2) := mul_le_mul_of_nonneg_left hC h0
            _ = (2 : ℝ) ^ (3 * q + 2) * β := by ring
        exact mul_le_mul_of_nonneg_right hCβ hsum0

open Grassmann Boolean
omit [Fintype (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **The auxiliary lemma of Section 5.2, conditioned on `Q`, in cleared form.**  For
`0 ≤ β ≤ 1/3` and a subspace `W ⊆ X_U` of codimension `r`, the restrictions `V` with
`dim(W ∩ X_V) = |V| - r`, weighted by `restrictionWeight β U V · uniformCoordDist q V Q`, have
total mass at least `(1 - 2^{3q+r+2}β)` times the conditioning mass `coveringDist β q U Q`.
Dividing by that mass gives the paper's conditional probability bound. -/
theorem lem_aux_conditional {β : ℝ} (h0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    {U : Finset E} (hU : inst.Legit U) (hqU : q ≤ U.card)
    (Q : GrVertex q (Space ι)) (r : ℕ) (Wsub : Submodule F2 (Space ι))
    (hW : Wsub ≤ inst.varSpace U)
    (hcodim : Module.finrank F2 Wsub + r = Module.finrank F2 (inst.varSpace U)) :
    (1 - 2 ^ (3 * q + r + 2) * β) * coveringDist inst β q U Q
      ≤ ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            (if Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
                Submodule F2 (Space ι))) + r = (restrVars inst U p).card
              then (1 : ℝ) else 0) := by
  classical
  set A := inst.varSpace U with hA
  set n := Module.finrank F2 A with hn
  set Hs := (zoom (n - 1) Wsub A).filter
    fun H : GrVertex (n - 1) (Space ι) => ¬ A ≤ (H : Submodule F2 (Space ι)) with hHs
  set good : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    if Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
        Submodule F2 (Space ι))) + r = (restrVars inst U p).card then (1 : ℝ) else 0
    with hgood
  set ind : GrVertex (n - 1) (Space ι) → (∀ e ∈ U, Option ι) → ℝ := fun H p =>
    if coordSpace (restrVars inst U p) ≤ (H : Submodule F2 (Space ι)) then (1 : ℝ) else 0
    with hind
  set joint : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q with hjoint
  let R := restrictionFinset inst U
  have hβ1 : β ≤ 1 := by linarith
  have hjoint_nonneg (p : ∀ e ∈ U, Option ι) : 0 ≤ joint p := by
    rw [hjoint]
    exact mul_nonneg (restrictionWeight_nonneg h0 hβ1 U p)
      (uniformCoordDist_nonneg q (restrVars inst U p) Q)
  have hpt : ∀ p ∈ R, joint p ≠ 0 → 1 - good p ≤ ∑ H ∈ Hs, ind H p := by
    intro p _ hj
    have hwp : restrictionWeight inst β U p ≠ 0 := by
      intro hp
      apply hj
      simp [joint, hp]
    have hvalid := validRestriction_of_restrictionWeight_ne_zero hwp
    have hYA : coordSpace (restrVars inst U p) ≤ A := by
      rw [hA]
      exact coordSpace_restrictVars_le hvalid
    have hnn : ∀ H ∈ Hs, (0 : ℝ) ≤ ind H p := by
      intro H _
      rw [hind]
      dsimp only
      split <;> norm_num
    by_cases hev : Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
        Submodule F2 (Space ι))) + r = (restrVars inst U p).card
    · rw [hgood]
      dsimp only
      rw [ite_eq_left hev, sub_self]
      exact Finset.sum_nonneg hnn
    · rw [hgood]
      dsimp only
      rw [ite_eq_right hev, sub_zero]
      have hrk : Module.finrank F2 ↥(coordSpace (restrVars inst U p))
          = (restrVars inst U p).card := finrank_coordSpace _
      have hne : Wsub ⊔ coordSpace (restrVars inst U p) ≠ A := by
        intro hsup
        exact hev (((finrank_inf_add_eq_iff hW hYA hcodim).2 hsup).trans hrk)
      obtain ⟨H, hHmem, hYH⟩ := exists_hyperplane_of_sup_ne hW hYA hne
      refine le_trans ?_ (Finset.single_le_sum hnn hHmem)
      rw [hind]
      dsimp only
      rw [ite_eq_left hYH]
  have hmain :
      (∑ p ∈ R, joint p * (1 - good p))
        ≤ ∑ H ∈ Hs, ∑ p ∈ R, joint p * ind H p := by
    calc
      (∑ p ∈ R, joint p * (1 - good p))
          ≤ ∑ p ∈ R, joint p * (∑ H ∈ Hs, ind H p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            by_cases hj : joint p = 0
            · simp [hj]
            · exact mul_le_mul_of_nonneg_left (hpt p hp hj) (hjoint_nonneg p)
      _ = ∑ p ∈ R, ∑ H ∈ Hs, joint p * ind H p := by
            exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ H ∈ Hs, ∑ p ∈ R, joint p * ind H p := by rw [Finset.sum_comm]
  have hterm : ∀ H ∈ Hs, (∑ p ∈ R, joint p * ind H p)
      ≤ 2 ^ (3 * q + 2) * β * coveringDist inst β q U Q := by
    intro H hH
    change (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
          (if coordSpace (restrVars inst U p) ≤ (H : Submodule F2 (Space ι))
            then (1 : ℝ) else 0))
      ≤ 2 ^ (3 * q + 2) * β * coveringDist inst β q U Q
    apply sum_restrictionWeight_uniformCoordDist_coordSpace_le_le h0 hβ hU hqU Q
    exact (Finset.mem_filter.1 hH).2
  have hcard : (Hs.card : ℝ) ≤ 2 ^ r := by
    have hsub : Hs ⊆ zoom (n - 1) Wsub A := by
      rw [hHs]
      exact Finset.filter_subset _ _
    have h := le_trans (Finset.card_le_card hsub) (card_hyperplanes_le hW hcodim)
    exact_mod_cast h
  have hcover_nonneg : 0 ≤ coveringDist inst β q U Q := by
    exact coveringDist_nonneg h0 hβ1 q U Q
  have hbound_nonneg : 0 ≤ 2 ^ (3 * q + 2) * β * coveringDist inst β q U Q :=
    mul_nonneg (mul_nonneg (by positivity) h0) hcover_nonneg
  have hsum : (∑ H ∈ Hs, ∑ p ∈ R, joint p * ind H p)
      ≤ 2 ^ (3 * q + r + 2) * β * coveringDist inst β q U Q := by
    calc
      (∑ H ∈ Hs, ∑ p ∈ R, joint p * ind H p)
          ≤ ∑ _H ∈ Hs, 2 ^ (3 * q + 2) * β * coveringDist inst β q U Q :=
            Finset.sum_le_sum hterm
      _ = (Hs.card : ℝ) *
            (2 ^ (3 * q + 2) * β * coveringDist inst β q U Q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ r * (2 ^ (3 * q + 2) * β * coveringDist inst β q U Q) :=
            mul_le_mul_of_nonneg_right hcard hbound_nonneg
      _ = 2 ^ (3 * q + r + 2) * β * coveringDist inst β q U Q := by
            have hexp : 3 * q + r + 2 = r + (3 * q + 2) := by omega
            rw [hexp, pow_add]
            ring
  have hbad : (∑ p ∈ R, joint p * (1 - good p))
      ≤ 2 ^ (3 * q + r + 2) * β * coveringDist inst β q U Q :=
    hmain.trans hsum
  have hmass : ∑ p ∈ R, joint p = coveringDist inst β q U Q := by
    simp [R, joint, coveringDist, wexp, restrVars]
  have hbalance :
      (∑ p ∈ R, joint p * (1 - good p))
        = coveringDist inst β q U Q - ∑ p ∈ R, joint p * good p := by
    calc
      (∑ p ∈ R, joint p * (1 - good p))
          = ∑ p ∈ R, (joint p - joint p * good p) := by
            exact Finset.sum_congr rfl fun p _ => by ring
      _ = (∑ p ∈ R, joint p) - ∑ p ∈ R, joint p * good p := by
            rw [Finset.sum_sub_distrib]
      _ = coveringDist inst β q U Q - ∑ p ∈ R, joint p * good p := by rw [hmass]
  change (1 - 2 ^ (3 * q + r + 2) * β) * coveringDist inst β q U Q
    ≤ ∑ p ∈ R, joint p * good p
  calc
    (1 - 2 ^ (3 * q + r + 2) * β) * coveringDist inst β q U Q
        = coveringDist inst β q U Q -
            2 ^ (3 * q + r + 2) * β * coveringDist inst β q U Q := by ring
    _ ≤ coveringDist inst β q U Q - ∑ p ∈ R, joint p * (1 - good p) :=
      sub_le_sub_left hbad _
    _ = ∑ p ∈ R, joint p * good p := by linarith [hbalance]

open Grassmann Boolean
omit [Fintype (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **The conditioning mass of `coveringDist`.**  Summing the `ell`-space mixture over
`Zoom[Q,X_U]` gives `grCard ell q` times the mixture's mass at the particular `q`-space `Q`.
This is the denominator identity for the conditioned covering disintegration. -/
theorem sum_zoom_coveringDist_eq {β : ℝ} {U : Finset E} {Q : GrVertex q (Space ι)} {k : ℕ}
    (hU : inst.Legit U) (hk : U.card = k) (hq : q ≤ ell) (hell : ell ≤ k) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
        coveringDist inst β ell U L
      = grCard ell q * coveringDist inst β q U Q := by
  classical
  calc ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
        coveringDist inst β ell U L
      = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
            uniformCoordDist ell (restrVars inst U p) L) := by
              simp only [coveringDist, wexp]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (grCard ell q * uniformCoordDist q (restrVars inst U p) Q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpw : restrictionWeight inst β U p = 0
            · simp [hpw]
            · have hp := validRestriction_of_restrictionWeight_ne_zero hpw
              congr 1
              simpa only [restrVars] using sum_zoom_uniformCoordDist_eq_of_le
                (coordSpace_restrictVars_le hp) hq (le_trans hell (hk ▸ le_card_restrictVars hU hp))
    _ = grCard ell q * coveringDist inst β q U Q := by
          rw [coveringDist, wexp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by simp only [restrVars]; ring

open Boolean Grassmann
omit [Fintype (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **The numerator of the conditioned covering disintegration.**  The restriction index stays
outside its `Zoom[Q,X_V]` average; this is the joint `(V,L)` expression used in the proof of the
soundness lemma. -/
theorem sum_zoom_coveringDist_mul_eq {β : ℝ} {U : Finset E} {Q : GrVertex q (Space ι)} {k : ℕ}
    (hU : inst.Legit U) (hk : U.card = k) (hq : q ≤ ell) (hell : ell ≤ k)
    (f : GrVertex ell (Space ι) → ℝ) :
    ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
        coveringDist inst β ell U L * f L
      = grCard ell q * ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) f := by
  classical
  calc ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
        coveringDist inst β ell U L * f L
      = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U),
            uniformCoordDist ell (restrVars inst U p) L * f L) := by
              simp only [coveringDist, wexp, restrVars, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun L _ => by ring
    _ = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (grCard ell q * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) f) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpw : restrictionWeight inst β U p = 0
            · simp [hpw]
            · have hp := validRestriction_of_restrictionWeight_ne_zero hpw
              congr 1
              simpa only [restrVars] using sum_zoom_uniformCoordDist_mul_eq_of_le
                (coordSpace_restrictVars_le hp) hq
                (le_trans hell (hk ▸ le_card_restrictVars hU hp)) f
    _ = grCard ell q * ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) f := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **Conditioned covering disintegration.**  Conditioning the covering mixture on `Q ≤ L`
exposes the restriction index while retaining the uniform average over its complete
`Zoom[Q,X_V]` fiber. -/
theorem wexp_condDist_covering_eq {β : ℝ} {U : Finset E} {Q : GrVertex q (Space ι)} {k : ℕ}
    (hU : inst.Legit U) (hk : U.card = k) (hq : q ≤ ell) (hell : ell ≤ k)
    (hQmass : coveringDist inst β q U Q ≠ 0) (f : GrVertex ell (Space ι) → ℝ) :
    wexp Finset.univ
        (condDist (coveringDist inst β ell U)
          (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))) f
      = (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) f) /
          coveringDist inst β q U Q := by
  classical
  set S := zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U) with hS
  have hnum := sum_zoom_coveringDist_mul_eq (inst := inst) (β := β) (Q := Q)
    hU hk hq hell f
  have hden := sum_zoom_coveringDist_eq (inst := inst) (β := β) (Q := Q) hU hk hq hell
  rw [← hS] at hnum hden
  have hgr : (grCard ell q : ℝ) ≠ 0 := by
    have hne : Nonempty (GrVertex q (Fin ell → F2)) := by
      refine grVertex_nonempty ?_
      rw [Module.finrank_fin_fun]
      exact hq
    exact_mod_cast (Nat.ne_of_gt (by rw [grCard]; exact Nat.card_pos))
  have hmass : ∑ L ∈ S, coveringDist inst β ell U L ≠ 0 := by
    rw [hden]
    exact mul_ne_zero hgr hQmass
  rw [wexp]
  simp only [condDist, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ L ∈ S, coveringDist inst β ell U L /
          (∑ y ∈ S, coveringDist inst β ell U y) * f L
      = (∑ L ∈ S, coveringDist inst β ell U L * f L) /
          (∑ y ∈ S, coveringDist inst β ell U y) := by
            calc
              _ = ∑ L ∈ S, (coveringDist inst β ell U L * f L) /
                  (∑ y ∈ S, coveringDist inst β ell U y) := by
                    exact Finset.sum_congr rfl fun L _ => by ring
              _ = _ := by rw [Finset.sum_div]
    _ = _ := by
      rw [hnum, hden]
      field_simp

open Grassmann Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
omit [Fintype E] in
open Classical in
/-- `𝓛'`-weighted sums are the `β`-mixture of the uniform averages on the `Gr(X_V, m)` (Fubini
for the defining mixture). -/
theorem wexp_coveringDist (β : ℝ) (m : ℕ) (U : Finset E) (f : GrVertex m (Space ι) → ℝ) :
    wexp Finset.univ (coveringDist inst β m U) f
      = wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
          Probability.avgOn (zoom m (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))) f := by
  classical
  have hL : ∀ L : GrVertex m (Space ι), coveringDist inst β m U L * f L
      = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
          (uniformCoordDist m (restrVars inst U p) L * f L) := by
    intro L
    rw [coveringDist, wexp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_assoc]; rfl
  rw [wexp, Finset.sum_congr rfl (fun L _ => hL L), Finset.sum_comm, wexp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, ← wexp_uniformCoordDist, wexp]

open Grassmann Boolean
omit [Module.Finite F2 (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **`p(U)` is at most the `𝓛'`-average of the best conditional success probability.**

`p(U)` draws `L'` from `𝓛'` — the `β`-mixture over the restricted variable sets `V` — and asks
that `A[L]` restrict on `L'` to the *`V`-dependent* answer `B(V)[L']`.  Replacing that answer by
the best local function on `L'` can only increase the average, and removes the dependence on `V`,
leaving a plain `𝓛'`-expectation of `pAt`.

This is how the paper's *randomized* second table `F'_U[L']` — "select a random `V ⊆ U`
conditioned on `L' ⊆ X_V` and answer `B(V,L')`" — is realized: a randomization over `V` is an
average of the `pAt`s at the various `B(V)[L']`, hence at most the maximum. -/
theorem pOfTuple_le_wexp_coveringDist {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    (σ : ∀ Lp : GrVertex (ell - 1) (Space ι), LocalFun (Lp : Submodule F2 (Space ι)))
    (hσ : ∀ (Lp : GrVertex (ell - 1) (Space ι)) (τ : LocalFun (Lp : Submodule F2 (Space ι))),
        Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) τ
          ≤ Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp)) :
    pOfTuple inst β ell U A B
      ≤ wexp Finset.univ (coveringDist inst β (ell - 1) U) fun Lp =>
          Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp) := by
  classical
  rw [wexp_coveringDist]
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp fun p _ => ?_
  show Probability.avgOn (zoomB inst ell U p) _ ≤ _
  rw [zoomB]
  refine ThreeLin.avgOn_le_avgOn _ fun Lp _ => ?_
  have hEq : (Probability.avgOn (zoomA inst ell U Lp) fun L =>
      if ∃ h : (Lp : Submodule F2 (Space ι)) ≤ (L : Submodule F2 (Space ι)),
          resLE h (A U L) = B (restrVars inst U p) Lp then (1 : ℝ) else 0)
      = Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι))
          (B (restrVars inst U p) Lp) := by
    show _ = Probability.avgOn (zoomA inst ell U Lp)
      (Soundness.agreesAt (A U) (Lp : Submodule F2 (Space ι)) (B (restrVars inst U p) Lp))
    -- `convert … using 2` rather than `exact`: the `Decidable` instance for the equality test in
    -- `indicator_eq_agreesAt` need not be syntactically the one resolved here.
    exact avgOn_congr _ fun L _ => by
      convert Soundness.indicator_eq_agreesAt (A U) _ _ L using 2
  rw [hEq]
  exact hσ Lp (B (restrVars inst U p) Lp)

/-! ## The arithmetic of the error term in (eq1)

Write `s = √β·k^{1/4}` and `P = 2^ℓ`, so that `s² = β√k` is exactly the quantity the covering
lemma (`ThreeLin.statDist_coveringDist_le`) produces and `6sP` is the allowance in (eq1).  Two
regimes have to be separated, because the covering bound is not below the allowance uniformly:
`β√k·2^{ℓ+4}` exceeds `√β k^{1/4} 2^ℓ` as soon as `√β k^{1/4}` is large.  The split is at
`16 s² P ≤ 1`. -/

/-- Covering regime `16 s²P ≤ 1`: there `s ≤ 1/8`, so the covering error `16 s²P` is below the
allowance `6sP`. -/
theorem eq1_arith_small {s P t : ℝ} (hs : 0 ≤ s) (hP : 4 ≤ P) (hst : s ^ 2 = t)
    (hcase : 16 * t * P ≤ 1) : 16 * t * P ≤ 6 * s * P := by
  subst hst
  have hP0 : (0 : ℝ) < P := by linarith
  have hs8 : s ≤ 1 / 8 := by
    nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (by linarith : (0 : ℝ) ≤ P - 4)]
  nlinarith [mul_nonneg hs hP0.le]

/-- Outside the covering regime the allowance already exceeds `1`, so (eq1) is trivial there:
`(sP)² = (s²P)·P > P/16 ≥ 1/4`, hence `sP > 1/2`. -/
theorem eq1_arith_large {s P t : ℝ} (hs : 0 ≤ s) (hP : 4 ≤ P) (hst : s ^ 2 = t)
    (hcase : 1 < 16 * t * P) : 1 ≤ 6 * s * P := by
  subst hst
  have hP0 : (0 : ℝ) < P := by linarith
  have hsp : 0 ≤ s * P := mul_nonneg hs hP0.le
  have hkey : 1 / 4 < (s * P) ^ 2 := by nlinarith
  nlinarith

/-- `(√β·k^{1/4})² = β·√k`: the identity that lets the covering bound and the allowance in (eq1)
be compared as polynomials. -/
theorem sq_sqrt_mul_rpow {β : ℝ} (h0 : 0 ≤ β) (k : ℕ) :
    (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = β * Real.sqrt k := by
  rw [mul_pow, Real.sq_sqrt h0]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 4)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num

/-! ## Equation (eq1) and the high-agreement claim -/

open Grassmann Boolean
open Classical in
/-- **(eq1) with the constant made explicit.**  `C = 6` works, and it is an absolute constant:
it does not depend on the ambient types, on the instance, or on any of `β, ℓ, k, U, A, B`.

`eq1` below is this statement with the constant hidden behind an existential.  The explicit form
is what the proof of `lem_s` needs: `lem_s` quantifies the instance, hence the ambient types,
after `k`, so a constant produced by an existential inside the ambient-type binders would come
too late to constrain the choice of `β`. -/
theorem eq1_six (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hell : 2 ≤ ell) (hellk : ell ≤ k)
    (hU : U ∈ legitTuples inst k) :
    ∃ σ : ∀ Lp : GrVertex (ell - 1) (Space ι), LocalFun (Lp : Submodule F2 (Space ι)),
      pOfTuple inst β ell U A B - 6 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell
        ≤ Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)) fun Lp =>
            Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp) := by
  classical
  -- the deterministic stand-in for the paper's randomized `F'_U`
  choose σ hσ using fun Lp : GrVertex (ell - 1) (Space ι) =>
    Soundness.exists_max_pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι))
  refine ⟨σ, ?_⟩
  set F : GrVertex (ell - 1) (Space ι) → ℝ := fun Lp =>
    Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp) with hF
  have hF0 : ∀ Lp, 0 ≤ F Lp := fun Lp => Soundness.pAt_nonneg _ _ _ _
  have hF1 : ∀ Lp, F Lp ≤ 1 := fun Lp => Soundness.pAt_le_one _ _ _ _
  have hR0 : 0 ≤ Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)) F :=
    Probability.avgOn_nonneg_of_nonneg _ _ fun Lp _ => hF0 Lp
  have hp1 : pOfTuple inst β ell U A B ≤ 1 := pOfTuple_le_one h0 h1 U A B
  set s : ℝ := Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) with hsdef
  have hs0 : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hst : s ^ 2 = β * Real.sqrt k := sq_sqrt_mul_rpow h0 k
  have hP : (4 : ℝ) ≤ 2 ^ ell := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ell := pow_le_pow_right₀ (by norm_num) hell
  have hgoal : 6 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell = 6 * s * 2 ^ ell := by
    rw [hsdef]; ring
  rw [hgoal]
  rcases le_or_gt (16 * (β * Real.sqrt k) * 2 ^ ell) 1 with hcase | hcase
  · -- Covering regime.  `2^{ℓ-1}β ≤ 1/8`, so the covering lemma applies at dimension `ℓ-1`.
    have hk1 : (1 : ℝ) ≤ Real.sqrt k := by
      have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk
    have hpow : (2 : ℝ) ^ (ell - 1) * 2 = 2 ^ ell := by
      rw [← pow_succ]
      congr 1
      omega
    have hβ8 : (2 : ℝ) ^ (ell - 1) * β ≤ 1 / 8 := by
      have hmono : β ≤ β * Real.sqrt k := by nlinarith
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (ell - 1)]
    have hSD := statDist_coveringDist_le (inst := inst) (ell := ell - 1) (β := β) h0 hU
      (by omega) (by omega) hβ8
    have htrans := abs_wexp_sub_wexp_le (uniformVarDist inst (ell - 1) U)
      (coveringDist inst β (ell - 1) U) F (M := 1)
      (fun Lp => by rw [abs_of_nonneg (hF0 Lp)]; exact hF1 Lp)
    have hlow := pOfTuple_le_wexp_coveringDist h0 h1 U A B σ hσ
    rw [wexp_uniformVarDist] at htrans
    -- `2^{(ℓ-1)+4} = 8·2^ℓ`
    have hexp : (2 : ℝ) ^ (ell - 1 + 4) = 8 * 2 ^ ell := by
      have he : ell - 1 + 4 = ell + 3 := by omega
      rw [he, pow_add]
      norm_num
      ring
    rw [hexp] at hSD
    have harith : 16 * (β * Real.sqrt k) * 2 ^ ell ≤ 6 * s * 2 ^ ell :=
      eq1_arith_small hs0 hP hst hcase
    have hgap := (abs_le.1 htrans).1
    linarith
  · -- Outside the covering regime the allowance already exceeds `1`.
    have hbig : (1 : ℝ) ≤ 6 * s * 2 ^ ell := eq1_arith_large hs0 hP hst hcase
    linarith


open Grassmann Boolean
open Classical in
/-- **Equation (eq1) of the proof of the high-agreement claim.**  Replacing the two-stage draw
of `(L, L')` by "draw `L ∈ Gr(X_U,ℓ)` uniformly, then `L' ⊂ L`" costs `O(√β k^{1/4} 2^ℓ)`, by
the covering property.

## How the statement is read

1. **The window and the fibre are fixed.**  They are `Gr(X_U, ℓ-1)` and `Zoom[L', X_U]`, which
   is what the paper means.  If they were existentially quantified subject only to nesting,
   taking the window empty would make the right-hand side `0`, and the statement could not
   give `claim_high_agr`, whose conclusion is about `agrOn (A U) (X_U)` specifically.  Only
   `σ` (the randomized `B`-side answer `F'_U[L']`) is existential.
2. **`C` is existential and comes first.**  `O(√β k^{1/4} 2^ℓ)` is `∃C`, not `∀C`.
3. **`U` is tied to `k` by `U ∈ 𝒰 = legitTuples inst k`.**  Without it `k` would be a free
   variable occurring only in the error term, so `k := 0` would make the error `0` and the
   statement would assert `p(U) ≤ E_{L'}[p(L')]` outright, which is false (take a single
   equation on three variables, `ℓ = 2`, `β = 1`: `p(U)` can be `1` while the right-hand side is
   `≤ 17/21`).  The paper's `U` is a `k`-tuple, and this is what makes the error term scale
   with `|U|`.  `claim_high_agr`, proved from `eq1`, assumes `U ∈ 𝒰` for the same reason.
4. **`2 ≤ ℓ` and `ℓ ≤ k` are deviations from the paper.**  They are not in the paper's (eq1),
   which is stated inside a proof where `ℓ` is already large enough and `ℓ ≪ k`.  They are
   needed because the covering lemma is stated for a dimension `≥ 1` and `≤ k`, and `eq1` uses it
   at dimension `ℓ-1`.  Both are weaker than the regime of the soundness lemma.

The derivation, with `C = 6`, uses `statDist_coveringDist_le` (the covering lemma of DKKMS
Section 4.4; Khot–Minzer–Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs*,
Lemma 4.6):

* the paper's randomized second table `F'_U[L']` is realized by the best local answer at `L'`
  (`Soundness.exists_max_pAt`), which dominates every randomization (see
  `pOfTuple_le_wexp_coveringDist`, which also identifies `p(U)` with an `𝓛'`-expectation);
* `abs_wexp_sub_wexp_le` transfers that expectation from `𝓛'` to `𝓛` at a cost of `2·SD`;
* `wexp_uniformVarDist` says the `𝓛`-expectation is the right-hand side;
* `statDist_coveringDist_le` bounds `SD` by `β√k·2^{ℓ+3}` when `2^{ℓ-1}β ≤ 1/8`, and
  `eq1_arith_small` / `eq1_arith_large` show `6√β k^{1/4} 2^ℓ` dominates; in the second regime
  the allowance already exceeds `1`, so the statement is trivial there. -/
theorem eq1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E)
      (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
      (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp),
      0 ≤ β → β ≤ 1 → 2 ≤ ell → ell ≤ k → U ∈ legitTuples inst k →
      ∃ σ : ∀ Lp : GrVertex (ell - 1) (Space ι), LocalFun (Lp : Submodule F2 (Space ι)),
        pOfTuple inst β ell U A B - C * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell
          ≤ Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)) fun Lp =>
              Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp) := by
  classical
  exact ⟨6, by norm_num, fun inst β ell k U A B h0 h1 hell hellk hU =>
    eq1_six inst β ell k U A B h0 h1 hell hellk hU⟩

open Grassmann Boolean
open Classical in
/-- **The high-agreement claim with the constant made explicit.**  `C = 18 = 3·6`, the factor
`3` being what the squaring step `sq_sub_le_sq_of_sub_le` costs on top of `eq1_six`'s `6`.  As
there, the constant is absolute; see `eq1_six` for why the explicit form is needed. -/
theorem claim_high_agr_eighteen (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hell : 2 ≤ ell) (hellk : ell ≤ k)
    (hU : U ∈ legitTuples inst k) :
    (pOfTuple inst β ell U A B) ^ 2
      - 18 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell
        ≤ Soundness.agrOn (A U) (inst.varSpace U) := by
  classical
  obtain ⟨σ, hσ⟩ := eq1_six inst β ell k U A B h0 h1 hell hellk hU
  set e : ℝ := 6 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell with he
  have hepos : 0 ≤ e := by
    have h1' : (0 : ℝ) ≤ Real.sqrt β := Real.sqrt_nonneg β
    have h2' : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have h3' : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
    rw [he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1') h2') h3'.le
  -- the averaged conditional success probability
  have hb0 : 0 ≤ Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      fun Lp => Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp) :=
    Probability.avgOn_nonneg_of_nonneg _ _ fun Lp _ => Soundness.pAt_nonneg _ _ _ _
  have hb1 : (Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      fun Lp => Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp))
      ≤ 1 := Soundness.avgOn_le_one fun Lp _ => Soundness.pAt_le_one _ _ _ _
  -- Cauchy–Schwarz plus the pointwise step, transported to `agrOn` (which is definitionally the
  -- average of `qAt` over the zoom-out, by `agrOn_eq_avgOn_qAt`)
  have hCS : (Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      fun Lp => Soundness.pAt (A U) (zoomA inst ell U Lp) (Lp : Submodule F2 (Space ι)) (σ Lp))
      ^ 2 ≤ Soundness.agrOn (A U) (inst.varSpace U) :=
    Soundness.sq_pAvg_le_qAvg (A U) (fun Lp => zoomA inst ell U Lp) σ
      fun Lp _ L hL => (mem_zoom.1 hL).1
  have harith := sq_sub_le_sq_of_sub_le (pOfTuple_nonneg h0 h1 U A B)
    (pOfTuple_le_one h0 h1 U A B) hb0 hb1 hepos hσ
  have hrw : 18 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell = 3 * e := by
    rw [he]; ring
  rw [hrw]
  linarith


open Grassmann
open Classical in
/-- **The high-agreement claim of Section 5.2.**  `agr(F_U) ≥ p(U)² - O(√β k^{1/4} 2^ℓ)`: there
is an absolute `C > 0` such that, for `0 ≤ β ≤ 1`, `2 ≤ ℓ ≤ k` and `U ∈ legitTuples inst k`,
`p(U)² - C√β k^{1/4} 2^ℓ ≤ agr(F_U)`.

The derivation is `eq1`, then the squaring step `sq_sub_le_sq_of_sub_le` (which costs a factor
`3` in the constant), then Cauchy–Schwarz and the pointwise step `q ≥ p²` in the combined form
`Soundness.sq_pAvg_le_qAvg`, transported to `agr` by `Soundness.agrOn_eq_avgOn_qAt`, the
identification of `E_{L'}[q(L')]` with `agr(F_U)`, which is definitional once `agr` is read on
the zoom-out `Gr(X_U,ℓ)`.  The covering theorem used by `eq1` is proved in
`UniqueGames.DKKMS.Reduction.Covering`.

`2 ≤ ℓ` and `ℓ ≤ k` are inherited from `eq1` and are discussed there; they are weaker than the
regime in which the paper's proof of the soundness lemma operates.

`C` is quantified first.  If `∃ C, 0 < C ∧ …` sat inside the binders for `inst`, `β`, `ell`,
`k`, `U`, `A`, `B`, the statement would be vacuous whenever `β > 0`: `agrOn` is an average of
`{0,1}`-indicators, hence `≥ 0`, so taking `C` large enough (after `β`, `k`, `ell` are known)
drives the left-hand side negative.  Quantifying `C` first is the reading `O(·)` has.

The hypotheses `0 ≤ β ≤ 1` are needed: without them `restrictionWeight` is not a probability
weight, `p(U)` can exceed `1`, and the conclusion is false (the error term is bounded while
`p(U)²` is not). -/
theorem claim_high_agr :
    ∃ C : ℝ, 0 < C ∧ ∀ (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E)
      (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
      (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp),
      0 ≤ β → β ≤ 1 → 2 ≤ ell → ell ≤ k → U ∈ legitTuples inst k →
      (pOfTuple inst β ell U A B) ^ 2
        - C * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell
          ≤ Soundness.agrOn (A U) (inst.varSpace U) := by
  classical
  exact ⟨18, by norm_num, fun inst β ell k U A B h0 h1 hell hellk hU =>
    claim_high_agr_eighteen inst β ell k U A B h0 h1 hell hellk hU⟩

/-! ## Item 1 of the soundness proof: the event `E₁` -/

open Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The event `E₁` (item 1 of the soundness proof) with the constant made explicit**,
`C = 18`; see `eq1_six` for why the proof of `lem_s` uses the explicit form. -/
theorem event_one_eighteen (inst : ThreeLin ι E) (β δ : ℝ) (ell k : ℕ)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hell : 2 ≤ ell) (hellk : ell ≤ k) (hδ : 0 ≤ δ)
    (herr : 18 * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell ≤ δ ^ 2 / 8)
    (hval : δ ≤ unfoldedValue inst β ell k A B) :
    δ / 2 * ((legitTuples inst k).card : ℝ)
      ≤ (((legitTuples inst k).filter fun U =>
          δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U)).card : ℝ) := by
  classical
  have havg : δ ≤ Probability.avgOn (legitTuples inst k) fun U => pOfTuple inst β ell U A B := by
    rwa [unfoldedValue_eq_avgOn_pOfTuple] at hval
  have hstep := card_filter_le_of_le_avgOn (f := fun U => pOfTuple inst β ell U A B) hδ
    (fun U _ => pOfTuple_le_one h0 h1 U A B) havg
  refine le_trans hstep ?_
  refine Nat.cast_le.2 (Finset.card_le_card fun U hU => ?_)
  rw [Finset.mem_filter] at hU ⊢
  refine ⟨hU.1, ?_⟩
  have hcl := claim_high_agr_eighteen inst β ell k U A B h0 h1 hell hellk hU.1
  have hsq : δ ^ 2 / 4 ≤ (pOfTuple inst β ell U A B) ^ 2 := by
    have hp := hU.2
    nlinarith
  linarith


open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **Item 1 of the soundness proof: the event `E₁`.**

> Let `p(U)` denote the fraction of constraints satisfied by `A, B` after picking `U`.  So
> `E_U[p(U)] ≥ δ`.  By an averaging argument, for at least a `δ/2` fraction of the tuples `U`, we
> have `p(U) ≥ δ/2`. … So with probability `≥ δ/2` over the choice of `U` we have `p(U) ≥ δ/2`,
> which implies that `E₁` holds.  This implies item 1.

`E₁` is the event `agr(F_U) ≥ δ²/8`, and the chain is: `unfoldedValue_eq_avgOn_pOfTuple` turns
the hypothesis into `δ ≤ E_U[p(U)]`; `card_filter_le_of_le_avgOn` is the averaging argument;
`claim_high_agr` turns `p(U) ≥ δ/2` into `agr(F_U) ≥ δ²/4 - C√β k^{1/4} 2^ℓ`.

The error hypothesis `C√β k^{1/4} 2^ℓ ≤ δ²/8` is explicit here, where the paper leaves it to its
choice of regime (`β = log log k / k`, `ℓ` fixed before `k`), under which the error tends to `0`
while `δ` and `ℓ` are fixed.  It is not vacuous (`β = 0` satisfies it for every `δ > 0`), and
it is exactly the quantitative content of the paper's "`Pr[E₁] ≥ δ/2`", whose `δ²/8` threshold is
`δ²/4` minus this allowance.

`2 ≤ ℓ` and `ℓ ≤ k` are inherited from `claim_high_agr`, hence from `eq1`; see the deviations
discussed there. -/
theorem event_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (inst : ThreeLin ι E) (β δ : ℝ) (ell k : ℕ)
      (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
      (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp),
      0 ≤ β → β ≤ 1 → 2 ≤ ell → ell ≤ k → 0 ≤ δ →
      C * Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell ≤ δ ^ 2 / 8 →
      δ ≤ unfoldedValue inst β ell k A B →
        δ / 2 * ((legitTuples inst k).card : ℝ)
          ≤ (((legitTuples inst k).filter fun U =>
              δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U)).card : ℝ) := by
  classical
  exact ⟨18, by norm_num, fun inst β δ ell k A B h0 h1 hell hellk hδ herr hval =>
    event_one_eighteen inst β δ ell k A B h0 h1 hell hellk hδ herr hval⟩

/-! ## Item 2 of the soundness proof: the zoom-in is smooth

The outer game sends the two players a `Q ∈ Gr(X_V, q)`, so `Q` is drawn from `𝓛'` at dimension
`q`, the covering distribution `coveringDist` of Section 4.4 that the covering lemma compares
with the uniform one.  Item 2 is therefore the conditional covering lemma (which bounds the
fraction of uniform `Q` that are smooth) plus one application of the covering lemma at dimension
`q` to move the bound onto the game's distribution.  These are `ThreeLin.card_smooth_ge` and
`ThreeLin.statDist_coveringDist_le`, proved in `UniqueGames.DKKMS.Reduction.Covering`; this
section combines them. -/

/-- The uniform average of an indicator is the fraction of the set satisfying the predicate.  (At
`s = ∅` both sides are `0`, by the junk-value conventions of `avgOn` and of division.) -/
theorem avgOn_indicator {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    Probability.avgOn s (fun x => if P x then (1 : ℝ) else 0)
      = ((s.filter P).card : ℝ) / (s.card : ℝ) := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
    have hs : s = ∅ := Finset.card_eq_zero.1 hc
    subst hs
    simp
  · rw [dite_eq_right hc]
    congr 1
    simp [Finset.sum_boole]

open Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The outer game's question distribution, when the integrand does not read `V`.**  It is then
the covering distribution `𝓛'` (`coveringDist`) at dimension `q`, averaged over the tuples.

This is what makes item 2 an instance of the covering property: the paper's "`Q` is sampled by
taking `V ⊆ U` as in the outer PCP game and then sampling `Q ∈ Gr(X_V,q)` uniformly" is the
definition of `coveringDist` at dimension `q`. -/
theorem outerExp_eq_avgOn_wexp_coveringDist (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (f : Finset E → GrVertex q (Space ι) → ℝ) :
    outerExp inst β q k (fun U _ Q => f U Q)
      = Probability.avgOn (legitTuples inst k) fun U =>
          wexp Finset.univ (coveringDist inst β q U) (f U) := by
  rw [outerExp]
  exact avgOn_congr _ fun U _ => (wexp_coveringDist β q U (f U)).symm

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **Item 2 of the soundness proof: the event `E₂`, from the two covering lemmas.**  Under the
game's `Q`-distribution, `Q` is smooth with probability at least
`1 - √β k^{1/4} - 2β√k·2^{q+4}`.

> Let `E₂` be the event that `Q ∈ Gr(X_U,q)` is smooth. …  Then for every `U`, sampling
> `Q ∈ Gr(X_U,q)` uniformly we have `Pr[E₂] ≥ 1-√β k^{1/4}`.  Recall that `Q` is sampled by taking
> `V ⊆ U` as in the outer PCP game and then sampling `Q ∈ Gr(X_V,q)` uniformly.  Applying
> [the covering lemma] (with `ℓ` there being `q`) this distribution is `β√k 2^{q+4}`-close to
> uniform over `Q ∈ Gr(X_U,q)`, hence `Pr[E₂] ≥ 1-√β k^{1/4}-β√k 2^{q+4}`.

The transfer costs `2·SD` rather than the paper's `SD` because `abs_wexp_sub_wexp_le` is stated
for integrands bounded by `M` in absolute value; for a `{0,1}`-indicator the sharp constant is
`SD`, so the `2` here is slack, not a deviation.

The covering lemma needs positive dimension.  The paper permits `q = 0`, where both distributions
are supported on the unique zero-dimensional subspace; that case is evaluated exactly in the
proof.  `q ≤ ℓ-1` and `1 ≤ ℓ ≤ k` are the hypotheses of the conditional covering lemma. -/
theorem event_two {β : ℝ} (h0 : 0 ≤ β) {k q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hqell : q ≤ ell - 1) (hell1 : 1 ≤ ell)
    (hellk : ell ≤ k) (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8) :
    1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U)
          fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0 := by
  have hqk : q ≤ k := le_trans (le_trans hqell (Nat.sub_le _ _)) hellk
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (le_trans hqell (Nat.sub_le _ _))) h0) hβ
  -- the uniform average of the smoothness indicator is the smooth fraction, and
  -- the conditional covering lemma bounds it below
  have hzoom : (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty := by
    rw [inst.varSpace_eq_coordSpace U]
    refine zoom_coordSpace_nonempty ?_
    have hcard : (U.biUnion inst.vars).card = 3 * U.card :=
      card_biUnion_vars (legit_of_mem_legitTuples hU)
    have hk : U.card = k := card_of_mem_legitTuples hU
    omega
  have hcardpos : (0 : ℝ) < ((zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hzoom
  have huni : 1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)
      ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
          fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0 := by
    rw [avgOn_indicator, le_div_iff₀ hcardpos]
    exact card_smooth_ge h0 hU hqell hell1 hellk hβ
  -- The covering lemma at dimension `q` moves the bound to the game's distribution.  At `q = 0`
  -- both distributions are supported on the unique zero-dimensional subspace, so no
  -- transfer estimate is needed.
  by_cases hq0 : q = 0
  · subst q
    let Q0 : GrVertex 0 (Space ι) := ⟨⊥, by simp⟩
    have hQeq : ∀ Q : GrVertex 0 (Space ι), Q = Q0 := by
      intro Q
      apply Subtype.ext
      exact (Submodule.finrank_eq_zero.mp Q.2).trans
        (Submodule.finrank_eq_zero.mp Q0.2).symm
    have huniQ : 1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤
        if Smooth inst β ell k U Q0 then (1 : ℝ) else 0 := by
      refine huni.trans_eq ?_
      calc
        Probability.avgOn (zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
            (fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0) =
            Probability.avgOn (zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
              (fun _ => if Smooth inst β ell k U Q0 then (1 : ℝ) else 0) :=
          avgOn_congr _ fun Q _ => by rw [hQeq Q]
        _ = _ := avgOn_const hzoom _
    have hw : IsProbWeight (Finset.univ : Finset (GrVertex 0 (Space ι)))
        (coveringDist inst β 0 U) := by
      constructor
      · intro Q _
        exact coveringDist_nonneg h0 (by linarith) 0 U Q
      · simpa using sum_coveringDist (inst := inst) h0 (by linarith) hU hqk
    have hcover : wexp Finset.univ (coveringDist inst β 0 U)
        (fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0) =
          if Smooth inst β ell k U Q0 then (1 : ℝ) else 0 := by
      calc
        _ = wexp Finset.univ (coveringDist inst β 0 U)
            (fun _ => if Smooth inst β ell k U Q0 then (1 : ℝ) else 0) := by
          unfold wexp
          exact Finset.sum_congr rfl fun Q _ => by rw [hQeq Q]
        _ = _ := hw.wexp_const _
    rw [hcover]
    have : 0 ≤ 2 * (β * Real.sqrt k * 2 ^ (0 + 4)) := by positivity
    exact (sub_le_self _ this).trans huniQ
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
    have hSD := statDist_coveringDist_le (inst := inst) (ell := q) (β := β)
      h0 hU hq1 hqk hβq
    have htrans := abs_wexp_sub_wexp_le (uniformVarDist inst q U) (coveringDist inst β q U)
      (fun Q => if Smooth inst β ell k U Q then (1 : ℝ) else 0) (M := 1)
      (fun Q => by split <;> norm_num)
    rw [wexp_uniformVarDist] at htrans
    have hgap := (abs_le.1 htrans).2
    linarith

/-! ## Moving an event onto the game's `Q`-distribution

The last step of `event_two` is not about smoothness: any event whose uniform probability over
`Zoom[⊥, X_U]` is bounded below transfers to the game's own `Q`-distribution, at a cost of the
statistical distance between them.  `wexp_coveringDist_ge_of_avgOn` states this for an arbitrary
event; `event_three` uses it as well.
-/

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **Transfer to the covering distribution.**  An event with uniform probability at least `a` over
`Zoom[⊥, X_U]` has probability at least `a - 2β√k·2^{q+4}` under the game's `Q`-distribution
`coveringDist β q U`.  The factor `2` comes from `abs_wexp_sub_wexp_le`, which is stated for
integrands bounded by `1` in absolute value; for an indicator it is slack.

This is the last step of `event_two`, stated for an arbitrary event.  Its inputs are
`ThreeLin.statDist_coveringDist_le` and `abs_wexp_sub_wexp_le`. -/
theorem wexp_coveringDist_ge_of_avgOn {β : ℝ} (h0 : 0 ≤ β) {k q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hqk : q ≤ k)
    (hβq : (2 : ℝ) ^ q * β ≤ 1 / 8) (P : GrVertex q (Space ι) → Prop) {a : ℝ}
    (huni : a ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
      fun Q => if P Q then (1 : ℝ) else 0) :
    a - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U) fun Q => if P Q then (1 : ℝ) else 0 := by
  classical
  by_cases hq0 : q = 0
  · subst q
    let Q0 : GrVertex 0 (Space ι) := ⟨⊥, by simp⟩
    have hQeq : ∀ Q : GrVertex 0 (Space ι), Q = Q0 := by
      intro Q
      apply Subtype.ext
      exact (Submodule.finrank_eq_zero.mp Q.2).trans
        (Submodule.finrank_eq_zero.mp Q0.2).symm
    have hZne : (zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty :=
      ⟨Q0, mem_zoom.2 ⟨bot_le, bot_le⟩⟩
    have huniQ : a ≤ if P Q0 then (1 : ℝ) else 0 := by
      refine huni.trans_eq ?_
      calc
        Probability.avgOn (zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
            (fun Q => if P Q then (1 : ℝ) else 0) =
            Probability.avgOn (zoom 0 (⊥ : Submodule F2 (Space ι)) (inst.varSpace U))
              (fun _ => if P Q0 then (1 : ℝ) else 0) :=
          avgOn_congr _ fun Q _ => by rw [hQeq Q]
        _ = _ := avgOn_const hZne _
    have hβ1 : β ≤ 1 := by simpa using hβq.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)
    have hw : IsProbWeight (Finset.univ : Finset (GrVertex 0 (Space ι)))
        (coveringDist inst β 0 U) := by
      constructor
      · intro Q _
        exact coveringDist_nonneg h0 hβ1 0 U Q
      · simpa using sum_coveringDist (inst := inst) h0 hβ1 hU hqk
    have hcover : wexp Finset.univ (coveringDist inst β 0 U)
        (fun Q => if P Q then (1 : ℝ) else 0) = if P Q0 then (1 : ℝ) else 0 := by
      calc
        _ = wexp Finset.univ (coveringDist inst β 0 U)
            (fun _ => if P Q0 then (1 : ℝ) else 0) := by
          unfold wexp
          exact Finset.sum_congr rfl fun Q _ => by rw [hQeq Q]
        _ = _ := hw.wexp_const _
    rw [hcover]
    have herr : 0 ≤ 2 * (β * Real.sqrt k * 2 ^ (0 + 4)) := by positivity
    exact (sub_le_self _ herr).trans huniQ
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
    have hSD := statDist_coveringDist_le (inst := inst) (ell := q) (β := β)
      h0 hU hq1 hqk hβq
    have htrans := abs_wexp_sub_wexp_le (uniformVarDist inst q U) (coveringDist inst β q U)
      (fun Q => if P Q then (1 : ℝ) else 0) (M := 1) (fun Q => by split <;> norm_num)
    rw [wexp_uniformVarDist] at htrans
    have hgap := (abs_le.1 htrans).2
    linarith

open Boolean Grassmann
open Classical in
/-- The genericity hypothesis `Q ∩ H_U = 0` of the test-side lemma (Section 3.5) holds for
almost every zoom-in under the game's covering distribution.  (The test-side lemma is false
without it; see `not_testSideNoGenericity` in `UniqueGames.DKKMS.TestSide.Counterexample`.) -/
theorem event_generic_Q {β : ℝ} (h0 : 0 ≤ β) {k q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hqk : q ≤ k)
    (hβq : (2 : ℝ) ^ q * β ≤ 1 / 8) :
    1 - 2 ^ (k + q + 1) / 2 ^ (3 * k) - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U) fun Q =>
          if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then (1 : ℝ) else 0 := by
  classical
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hk : U.card = k := card_of_mem_legitTuples hU
  have hHrank : Module.finrank F2 ↥(inst.eqSpace U ⊓ inst.varSpace U) = k := by
    rw [inf_eq_left.2 (inst.eqSpace_le_varSpace U), finrank_eqSpace hlegit, hk]
  have hWrank : Module.finrank F2 (inst.varSpace U) = 3 * k := by
    rw [finrank_varSpace hlegit, hk]
  have hqW : q ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [hWrank]
    omega
  let Z := zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
  have hZne : Z.Nonempty := zoom_nonempty bot_le (by simp) hqW
  have huni : 1 - 2 ^ (k + q + 1) / 2 ^ (3 * k) ≤
      Probability.avgOn Z fun Q =>
        if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then (1 : ℝ) else 0 := by
    by_cases hq0 : q = 0
    · subst q
      have hzero : ∀ Q : GrVertex 0 (Space ι),
          (Q : Submodule F2 (Space ι)) = ⊥ := fun Q => Submodule.finrank_eq_zero.mp Q.2
      calc
        1 - 2 ^ (k + 0 + 1) / 2 ^ (3 * k) ≤ 1 := sub_le_self _ (by positivity)
        _ = Probability.avgOn Z (fun _ => (1 : ℝ)) := (avgOn_const hZne 1).symm
        _ = Probability.avgOn Z (fun Q =>
            if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then (1 : ℝ) else 0) := by
          apply avgOn_congr
          intro Q _
          rw [hzero Q]
          simp
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
      have hbad : Probability.avgOn Z (fun Q =>
          if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0)
          ≤ 2 ^ (k + q + 1) / 2 ^ (3 * k) := by
        rw [avgOn_indicator]
        have hdensity := density_meetsWithin_le (ell := q) (h := k)
          (W := inst.varSpace U) (H := inst.eqSpace U) hHrank hq1 hqW
        simpa [Z, meetsWithin, hWrank] using hdensity
      have hcomplement : Probability.avgOn Z (fun Q =>
            if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then (1 : ℝ) else 0) +
          Probability.avgOn Z (fun Q =>
            if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0) = 1 := by
        rw [← avgOn_add]
        calc
          Probability.avgOn Z (fun Q =>
              (if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ then (1 : ℝ) else 0) +
              if (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U ≠ ⊥ then (1 : ℝ) else 0) =
              Probability.avgOn Z (fun _ => (1 : ℝ)) := by
                apply avgOn_congr
                intro Q _
                split <;> simp_all
          _ = 1 := avgOn_const hZne 1
      linarith
  exact wexp_coveringDist_ge_of_avgOn h0 hU hqk hβq _ huni

open Grassmann
open Classical in
/-- **Averaging a conditional bound against a density.**  If `P` has density at least `c` in `s`,
`f` is nonnegative, and `f ≥ a` wherever `P` holds, then the average of `f` is at least `a·c`.

This is the outer half of the bound `Pr[E₁ ∧ E₂ ∧ E₃] ≥ δα(ℓ)/4`: `E₁` is a density statement
about tuples, so it combines with the per-tuple bound by averaging, not by a union bound, which
would mix different measures. -/
theorem mul_le_avgOn_of_density {γ : Type*} [DecidableEq γ] {s : Finset γ} (hs : s.Nonempty)
    (P : γ → Prop) {f : γ → ℝ} {c a : ℝ} (ha : 0 ≤ a)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfa : ∀ x ∈ s, P x → a ≤ f x)
    (hc : c * (s.card : ℝ) ≤ ((s.filter P).card : ℝ)) :
    a * c ≤ Probability.avgOn s f := by
  classical
  have hspos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hs
  have hsub : ∑ x ∈ s.filter P, f x ≤ ∑ x ∈ s, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x hx _ => hf0 x hx
  have hlow : a * ((s.filter P).card : ℝ) ≤ ∑ x ∈ s.filter P, f x := by
    rw [mul_comm]
    calc ((s.filter P).card : ℝ) * a = ∑ _x ∈ s.filter P, a := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s.filter P, f x := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hxs, hxP⟩ := Finset.mem_filter.1 hx
          exact hfa x hxs hxP
  have hchain : a * (c * (s.card : ℝ)) ≤ ∑ x ∈ s, f x := by
    have : a * (c * (s.card : ℝ)) ≤ a * ((s.filter P).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc ha
    linarith
  have hne : s.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.2 hs)
  rw [Probability.avgOn, dite_eq_right hne, le_div_iff₀ hspos]
  nlinarith

omit [Fintype (Space ι)] in
/-- The game's `Q`-distribution is a probability weight. -/
theorem isProbWeight_coveringDist {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hqk : q ≤ k) :
    IsProbWeight (Finset.univ : Finset (GrVertex q (Space ι))) (coveringDist inst β q U) :=
  ⟨fun L _ => coveringDist_nonneg h0 h1 q U L, sum_coveringDist h0 h1 hU hqk⟩

section StepThree

/-! `qList_nonempty_and_small` quantifies over `V : Type`, so this step is stated at universe
zero.  That is where it is used: `lem_s` runs over `BundledThreeLin`, whose ambient types are
`Fin n` and `Fin m`. -/

variable {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}

open Boolean
open Classical in
/-- **Item 3 of the soundness proof: the event `E₃`.**  There are `q, r`, a constant
`0 < C ≤ 1`, a function `0 < α(ℓ) < 1` and a threshold `ℓ₀` such that, for `ℓ ≥ ℓ₀` and
`dim X_U = n` large enough: if a table `F` on `X_U` has agreement at least `δ`, and `τ` is the
threshold vector with `τ_r = C` and `τ_i = 10⁻⁹ τ_{i+1}¹²`, then under the game's
`Q`-distribution `coveringDist β q U` (with `2^q β ≤ 1/8`) the `Q`-list of `F` (pairs of
codimension at most `r`) is nonempty with probability at least `α(ℓ) - 2β√k·2^{q+4}`.

The proof composes `Soundness.qList_event_of_agrOn` (the bound for uniform `Q`, from
`qList_nonempty_and_small`), `Soundness.avg_window_eq_avgOn_zoom` (onto ambient subspaces) and
`wexp_coveringDist_ge_of_avgOn` (onto the game's distribution). -/
theorem event_three (δ : ℝ) (hδ : 0 < δ) :
    ∃ q r : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ _e : ℕ → ℕ,
      ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (β : ℝ), 0 ≤ β → ∀ k : ℕ, ∀ U : Finset E, U ∈ legitTuples inst k →
          q ≤ k → (2 : ℝ) ^ q * β ≤ 1 / 8 →
          Module.finrank F2 ↥(inst.varSpace U) = n →
          ∀ τ : ℕ → ℝ, τ r = C → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ F : Assignment ell (Space ι), δ ≤ Soundness.agrOn F (inst.varSpace U) →
              α ell - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
                ≤ wexp Finset.univ (coveringDist inst β q U)
                    fun Q => if Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q
                      then (1 : ℝ) else 0 := by
  classical
  obtain ⟨q, r, C, hC, hC1, α, hα, e, ℓ₀, hmain⟩ :=
    Soundness.qList_event_of_agrOn δ hδ
  refine ⟨q, r, C, hC, hC1, α, hα, e, ℓ₀, fun ell hell => ?_⟩
  obtain ⟨n₀, hn⟩ := hmain ell hell
  refine ⟨n₀, fun n hn₀ β h0 k U hU hqk hβq hdim τ hτr hτrec F hagr => ?_⟩
  refine wexp_coveringDist_ge_of_avgOn h0 hU hqk hβq _ ?_
  rw [← Soundness.avg_window_eq_avgOn_zoom]
  exact hn n hn₀ (Space ι) (inst.varSpace U) hdim τ hτr hτrec F hagr

open Classical in
/-- **The `Q`-level events `E₂ ∧ E₃` for one tuple.**  For a fixed tuple whose window table
satisfies the bound of `event_three`, the events "`Q` is smooth" and "`Q`'s list is nonempty"
hold together with probability at least

  `α(ℓ) − √β·k^{1/4} − 4β√k·2^{q+4}` .

The two error terms are added, as a union bound gives; the `-1` of `IsProbWeight.wexp_and_ge`
cancels against the `1` in `event_two`'s bound. -/
theorem event_two_and_three {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q r k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hqell : q ≤ ell - 1) (hell1 : 1 ≤ ell)
    (hellk : ell ≤ k) (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    {F : Assignment ell (Space ι)} {τ : ℕ → ℝ} {α : ℝ}
    (h3 : α - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U)
          fun Q => if Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q
            then (1 : ℝ) else 0) :
    α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) - 4 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U)
          fun Q => if Smooth inst β ell k U Q ∧
              Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q
            then (1 : ℝ) else 0 := by
  have hqk : q ≤ k := le_trans (le_trans hqell (Nat.sub_le _ _)) hellk
  have h2 := event_two (inst := inst) (ell := ell) h0 hU hqell hell1 hellk hβ
  have hcomb := (isProbWeight_coveringDist h0 h1 hU hqk).wexp_and_ge
    (fun Q => Smooth inst β ell k U Q)
    (fun Q => Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q) h2 h3
  linarith

open Boolean Grassmann
open Classical in
/-- The `Q`-level event with genericity: smoothness, a nonempty restricted `Q`-list, and the
genericity `Q ∩ H_U = 0` required by the test-side lemma all hold simultaneously. -/
theorem event_two_three_and_generic {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q r k : ℕ} {U : Finset E} (hU : U ∈ legitTuples inst k)
    (hqell : q ≤ ell - 1) (hell1 : 1 ≤ ell) (hellk : ell ≤ k)
    (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    {F : Assignment ell (Space ι)} {τ : ℕ → ℝ} {α : ℝ}
    (h3 : α - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U)
          fun Q => if Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q
            then (1 : ℝ) else 0) :
    α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
        2 ^ (k + q + 1) / 2 ^ (3 * k) - 6 * (β * Real.sqrt k * 2 ^ (q + 4))
      ≤ wexp Finset.univ (coveringDist inst β q U) fun Q =>
          if Smooth inst β ell k U Q ∧
              Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q ∧
              (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
            then (1 : ℝ) else 0 := by
  have hqk : q ≤ k := le_trans (le_trans hqell (Nat.sub_le _ _)) hellk
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (le_trans hqell (Nat.sub_le _ _))) h0) hβ
  have h23 := event_two_and_three (inst := inst) (ell := ell) h0 h1 hU hqell
    hell1 hellk hβ h3
  have hg := event_generic_Q (inst := inst) h0 hU hqk hβq
  have hcomb := (isProbWeight_coveringDist h0 h1 hU hqk).wexp_and_ge
    (fun Q => Smooth inst β ell k U Q ∧
      Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q)
    (fun Q => (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥) h23 hg
  have hindicator : (fun Q : GrVertex q (Space ι) =>
        if (Smooth inst β ell k U Q ∧
            Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q) ∧
            (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
          then (1 : ℝ) else 0) =
      (fun Q : GrVertex q (Space ι) => if Smooth inst β ell k U Q ∧
          Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q ∧
          (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
        then (1 : ℝ) else 0) := by
    funext Q
    by_cases hs : Smooth inst β ell k U Q <;>
      by_cases hl : Soundness.QListNonemptyAmb (r := r) F (inst.varSpace U) τ Q <;>
      by_cases hg : (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ <;>
      simp [hs, hl, hg]
  rw [hindicator] at hcomb
  linarith

end StepThree

open Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The bound on `Pr[E₁ ∧ E₂ ∧ E₃]`.**  Combining the tuple-level event `E₁` with a
per-tuple bound `a` on the `Q`-level events gives the bound `a·δ/2` on the average over the outer
game's draw.

`E₁` is a density statement about tuples and the inner bound is a probability over `Q`, so these
combine by averaging, which is `mul_le_avgOn_of_density`.  The `a·δ/2` shape is the paper's
`δα(ℓ)/4` once `a` is `event_two_and_three`'s bound and `δ` is halved twice. -/
theorem avgOn_event_one_two_three {β δ a : ℝ} {q k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (ha : 0 ≤ a)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hqk : q ≤ k)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (P : Finset E → GrVertex q (Space ι) → Prop)
    (hE1 : δ / 2 * ((legitTuples inst k).card : ℝ)
      ≤ (((legitTuples inst k).filter fun U =>
          δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U)).card : ℝ))
    (hinner : ∀ U ∈ legitTuples inst k, δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U) →
      a ≤ wexp Finset.univ (coveringDist inst β q U)
        fun Q => if P U Q then (1 : ℝ) else 0) :
    a * (δ / 2)
      ≤ Probability.avgOn (legitTuples inst k) fun U =>
          wexp Finset.univ (coveringDist inst β q U)
            fun Q => if P U Q then (1 : ℝ) else 0 := by
  classical
  refine mul_le_avgOn_of_density hne
    (fun U => δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U)) ha ?_ hinner hE1
  intro U hU
  refine (isProbWeight_coveringDist h0 h1 hU hqk).wexp_nonneg fun Q _ => ?_
  split <;> norm_num

section StepFourGeneric

variable {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}

open Boolean Grassmann
open Classical in
/-- **The bound on `Pr[E₁ ∧ E₂ ∧ E₃]`, with genericity.**  Good tuples retain simultaneous
smoothness, restricted `Q`-list nonemptiness, and the genericity `Q ∩ H_U = 0` under the joint
`U,Q` average. -/
theorem avgOn_event_one_two_three_generic {β δ α : ℝ} {q r k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hqell : q ≤ ell - 1) (hell1 : 1 ≤ ell) (hellk : ell ≤ k)
    (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8)
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L) (τ : ℕ → ℝ)
    (hE1 : δ / 2 * ((legitTuples inst k).card : ℝ)
      ≤ (((legitTuples inst k).filter fun U =>
          δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U)).card : ℝ))
    (h3 : ∀ U ∈ legitTuples inst k,
      δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (inst.varSpace U) →
      α - 2 * (β * Real.sqrt k * 2 ^ (q + 4))
        ≤ wexp Finset.univ (coveringDist inst β q U)
            fun Q => if Soundness.QListNonemptyAmb (r := r) (A U) (inst.varSpace U) τ Q
              then (1 : ℝ) else 0)
    (ha : 0 ≤ α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
      2 ^ (k + q + 1) / 2 ^ (3 * k) - 6 * (β * Real.sqrt k * 2 ^ (q + 4))) :
    (α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
        2 ^ (k + q + 1) / 2 ^ (3 * k) - 6 * (β * Real.sqrt k * 2 ^ (q + 4))) *
        (δ / 2)
      ≤ Probability.avgOn (legitTuples inst k) fun U =>
          wexp Finset.univ (coveringDist inst β q U) fun Q =>
            if Smooth inst β ell k U Q ∧
                Soundness.QListNonemptyAmb (r := r) (A U) (inst.varSpace U) τ Q ∧
                (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
              then (1 : ℝ) else 0 := by
  have hqk : q ≤ k := le_trans (le_trans hqell (Nat.sub_le _ _)) hellk
  let P : Finset E → GrVertex q (Space ι) → Prop := fun U Q =>
    Smooth inst β ell k U Q ∧
    Soundness.QListNonemptyAmb (r := r) (A U) (inst.varSpace U) τ Q ∧
    (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥
  have hmain := avgOn_event_one_two_three hne ha h0 h1 hqk A P hE1 (by
    intro U hU hagr
    have h := event_two_three_and_generic h0 h1 hU hqell hell1 hellk hβ
      (h3 U hU hagr)
    refine h.trans_eq ?_
    apply congrArg (wexp Finset.univ (coveringDist inst β q U))
    funext Q
    by_cases hs : Smooth inst β ell k U Q <;>
      by_cases hl : Soundness.QListNonemptyAmb (r := r) (A U) (inst.varSpace U) τ Q <;>
      by_cases hg : (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ <;>
      simp [P, hs, hl, hg])
  refine hmain.trans_eq ?_
  apply congrArg (Probability.avgOn (legitTuples inst k))
  funext U
  apply congrArg (wexp Finset.univ (coveringDist inst β q U))
  funext Q
  by_cases hs : Smooth inst β ell k U Q <;>
    by_cases hl : Soundness.QListNonemptyAmb (r := r) (A U) (inst.varSpace U) τ Q <;>
    by_cases hg : (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ <;>
    simp [P, hs, hl, hg]

end StepFourGeneric



/-! ## The agreement conjunct, as a statement about functionals

`outerAccepts` asks that the two answers agree *coordinatewise on `V`*.  Everything else in the
analysis speaks of functionals on subspaces, so the two languages have to be reconciled.  They
are the same condition: agreeing on the coordinates of `V` is agreeing as functionals on `X_V`,
because `X_V` is spanned by those coordinates' basis vectors.
-/

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Pairing against a basis vector reads off a coordinate. -/
theorem dotFun_single (a : Space ι) (i : ι) :
    dotFun a (Pi.single i (1 : F2)) = a i := by
  classical
  rw [dotFun_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · intro hcon
    exact absurd (Finset.mem_univ i) hcon

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`outerAccepts`'s agreement conjunct, as an identity of functionals.**  Two assignments agree
on the coordinates of `V` exactly when they induce the same functional on `X_V`. -/
theorem agree_on_iff_globalRes_eq (V : Finset ι) (a b : Space ι) :
    (∀ i ∈ V, a i = b i)
      ↔ globalRes (dotFun a) (coordSpace V) = globalRes (dotFun b) (coordSpace V) := by
  classical
  constructor
  · intro hagr
    ext x
    have hx : ∀ i, i ∉ V → (x : Space ι) i = 0 := (mem_coordSpace.1 x.2)
    rw [globalRes_apply, globalRes_apply, dotFun_apply, dotFun_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ V
    · rw [hagr i hi]
    · rw [hx i hi, mul_zero, mul_zero]
  · intro heq i hi
    have hmem : Pi.single i (1 : F2) ∈ coordSpace (ι := ι) V := by
      refine mem_coordSpace.2 fun j hj => ?_
      refine Pi.single_eq_of_ne (fun hji => hj ?_) _
      rw [hji]
      exact hi
    have hval := congrArg (fun f : LocalFun (coordSpace (ι := ι) V) => f ⟨_, hmem⟩) heq
    simp only [globalRes_apply] at hval
    rw [dotFun_single, dotFun_single] at hval
    exact hval

omit [DecidableEq E] [Fintype E] in
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The verifier accepts.**  `outerAccepts` holds when the first answer satisfies `U`'s
equations and the two answers induce the same functional on `X_V`. -/
theorem outerAccepts_of {U : Finset E} {V : Finset ι} {a b : Space ι}
    (hagree : globalRes (dotFun a) (coordSpace V) = globalRes (dotFun b) (coordSpace V))
    (hsat : ∀ e ∈ U, inst.Satisfies a e) :
    outerAccepts inst U V a b :=
  ⟨(agree_on_iff_globalRes_eq V a b).2 hagree, hsat⟩

omit [DecidableEq E] [Fintype E] in
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Answers read off a common vector always agree.**  A convenience for the degenerate case.

This is not the paper's construction.  In §5.2 the two players toss independent coins (player 1
extends `f` to `X_U` with `i = codim W` bits, player 2 extends `f₁` to `X_V`), and agreement is
an event, paid for at rate `2^{-i} ≥ 2^{-r}` over player 1's coins; the `2^{-r}` in the success
probability is exactly this cost. -/
theorem outerAccepts_of_eq {U : Finset E} {V : Finset ι} {a : Space ι}
    (hsat : ∀ e ∈ U, inst.Satisfies a e) :
    outerAccepts inst U V a a :=
  outerAccepts_of rfl hsat

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- Monotonicity of the outer game's expectation in the integrand. -/
theorem outerExp_le_outerExp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q k : ℕ)
    {f g : Finset E → Finset ι → GrVertex q (Space ι) → ℝ}
    (hfg : ∀ U V Q, f U V Q ≤ g U V Q) :
    outerExp inst β q k f ≤ outerExp inst β q k g := by
  classical
  refine avgOn_le_avgOn _ fun U _ => ?_
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp fun p _ => ?_
  exact avgOn_le_avgOn _ fun Q _ => hfg _ _ _

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Lower-bounding the players' success by an event.**  If the strategies accept whenever `P`
holds, and `P` itself has mass at least `ε`, their success is at least `ε`.

In step 5 of the soundness proof the good event is the conjunction of `E₁`, `E₂`, `E₃` and the
correct choice of pair and extension; this lemma converts a bound on its mass into a bound on
`outerValue`. -/
theorem le_outerValue_of_event {β ε : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    {s₁ : Finset E → GrVertex q (Space ι) → Space ι}
    {s₂ : Finset ι → GrVertex q (Space ι) → Space ι}
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop)
    (hacc : ∀ U V Q, P U V Q → outerAccepts inst U V (s₁ U Q) (s₂ V Q))
    (hmass : ε ≤ outerExp inst β q k fun U V Q => if P U V Q then (1 : ℝ) else 0) :
    ε ≤ outerValue inst β q k s₁ s₂ := by
  classical
  refine le_trans hmass ?_
  rw [outerValue]
  refine outerExp_le_outerExp h0 h1 q k fun U V Q => ?_
  by_cases hP : P U V Q
  · rw [ite_eq_left hP, ite_eq_left (hacc U V Q hP)]
  · rw [ite_eq_right hP]
    split <;> norm_num

/-! ## Derandomization

The paper's strategies are randomized: player 1 picks a random maximal pair and random extension
bits.  The soundness lemma asks for deterministic strategies (`∃ s₁ s₂`), so the randomness has
to be fixed.  The players' independent choices are represented by a product seed, and averaging
over it yields a deterministic pair with success at least the average.  The lemma below applies
to any finite nonempty family of strategy pairs.
-/

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **An average is attained.**  If the mean of `f` over a nonempty finite type is at least `c`,
some value is. -/
theorem exists_ge_of_le_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c : ℝ}
    (h : c ≤ Probability.avg f) : ∃ ω : Ω, c ≤ f ω := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    exact_mod_cast this
  have hsum : ∑ ω : Ω, f ω < ∑ _ω : Ω, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hcon ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Probability.avg, le_div_iff₀ hcard] at h
  linarith

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A finite nonempty family of strategy pairs with average success at least `ε`
contains a deterministic pair with success at least `ε`. In the application, the index
is a product of the players' independent random choices. Fixing the selected index
leaves each strategy a function of its own question. -/
theorem exists_strategies_of_le_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] {β : ℝ} {q k : ℕ}
    (S₁ : Ω → Finset E → GrVertex q (Space ι) → Space ι)
    (S₂ : Ω → Finset ι → GrVertex q (Space ι) → Space ι) {ε : ℝ}
    (h : ε ≤ Probability.avg fun ω => outerValue inst β q k (S₁ ω) (S₂ ω)) :
    ∃ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
      (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
      ε ≤ outerValue inst β q k s₁ s₂ := by
  obtain ⟨ω, hω⟩ := exists_ge_of_le_avg h
  exact ⟨S₁ ω, S₂ ω, hω⟩

/-! ## Randomized strategies

The paper's two players toss independent coins: player 1 extends `f` to `X_U` with
`i = codim W` bits, player 2 selects a member of its own `Q`-list.  Their joint success is
therefore an average over a single seed of the game's own expectation, and the two lemmas below
exchange the two averages, so that the analysis can bound, question by question, the conditional
probability that the players win.

`outerExp` is an affine combination of point evaluations of its integrand (an `avgOn`, then a
`wexp`, then an `avgOn`), so it is linear in it, which is all the exchange needs.
-/

open Grassmann Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `outerExp` commutes with an average over a seed:
`avg_ω outerExp (f ω) = outerExp (avg_ω f ω)`. -/
theorem avg_outerExp {Ω : Type*} [Fintype Ω] (β : ℝ) (q k : ℕ)
    (f : Ω → Finset E → Finset ι → GrVertex q (Space ι) → ℝ) :
    Probability.avg (fun ω => outerExp inst β q k (f ω))
      = outerExp inst β q k fun U V Q => Probability.avg fun ω => f ω U V Q := by
  classical
  simp only [outerExp]
  rw [avg_avgOn_comm]
  refine avgOn_congr _ fun U _ => ?_
  rw [avg_wexp_comm]
  exact congrArg (wexp _ _) (funext fun p => avg_avgOn_comm _ _)

open Grassmann Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `outerExp` is homogeneous: `outerExp (c • f) = c · outerExp f`. -/
theorem outerExp_const_mul (β : ℝ) (q k : ℕ) (c : ℝ)
    (f : Finset E → Finset ι → GrVertex q (Space ι) → ℝ) :
    outerExp inst β q k (fun U V Q => c * f U V Q) = c * outerExp inst β q k f := by
  classical
  simp only [outerExp]
  rw [← avgOn_const_mul]
  refine avgOn_congr _ fun U _ => ?_
  rw [← wexp_const_mul]
  exact congrArg (wexp _ _) (funext fun p => avgOn_const_mul _ _ _)

open Grassmann Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Randomized strategies, lower-bounded by an event.**  If, whenever the good event `P` holds,
the randomized players win with conditional probability at least `c`, and `P` itself has mass at
least `m`, then the average success probability of the randomized pair is at least `c·m`.

This is the multiplication the paper performs at the end of §5.2: `2^{-r}` (the agreement event,
over player 1's coins) times `0.3τ_i·2^{-q}2^{-8r²ℓ}η_r^{exp r}` (player 2 guessing the right
pair, times the probability the good event holds at all).  The two factors have different sources
and enter here as `c` and `m` separately. -/
theorem le_avg_outerValue_of_event {Ω : Type*} [Fintype Ω] [Nonempty Ω] {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) {q k : ℕ}
    (S₁ : Ω → Finset E → GrVertex q (Space ι) → Space ι)
    (S₂ : Ω → Finset ι → GrVertex q (Space ι) → Space ι)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop) {c m : ℝ} (hc : 0 ≤ c)
    (hacc : ∀ U V Q, P U V Q →
      c ≤ Probability.avg fun ω => if outerAccepts inst U V (S₁ ω U Q) (S₂ ω V Q) then (1 : ℝ) else 0)
    (hmass : m ≤ outerExp inst β q k fun U V Q => if P U V Q then (1 : ℝ) else 0) :
    c * m ≤ Probability.avg fun ω => outerValue inst β q k (S₁ ω) (S₂ ω) := by
  classical
  have hstep : outerExp inst β q k (fun U V Q => c * (if P U V Q then (1 : ℝ) else 0))
      ≤ outerExp inst β q k (fun U V Q => Probability.avg fun ω =>
          if outerAccepts inst U V (S₁ ω U Q) (S₂ ω V Q) then (1 : ℝ) else 0) := by
    refine outerExp_le_outerExp h0 h1 q k fun U V Q => ?_
    by_cases hP : P U V Q
    · rw [ite_eq_left hP, mul_one]
      exact hacc U V Q hP
    · rw [ite_eq_right hP, mul_zero]
      exact Probability.avg_nonneg fun ω => by split <;> norm_num
  rw [outerExp_const_mul] at hstep
  have hval : Probability.avg (fun ω => outerValue inst β q k (S₁ ω) (S₂ ω))
      = outerExp inst β q k (fun U V Q => Probability.avg fun ω =>
          if outerAccepts inst U V (S₁ ω U Q) (S₂ ω V Q) then (1 : ℝ) else 0) := by
    simp only [outerValue]
    exact avg_outerExp β q k _
  rw [hval]
  exact le_trans (mul_le_mul_of_nonneg_left hmass hc) hstep

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Deterministic strategies from a good event.**  If the randomized players win with
conditional probability at least `c` on an event of mass at least `m`, some deterministic pair
of strategies has success at least `c·m` (`le_avg_outerValue_of_event` followed by
`exists_strategies_of_le_avg`). -/
theorem exists_strategies_of_event {Ω : Type*} [Fintype Ω] [Nonempty Ω] {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) {q k : ℕ}
    (S₁ : Ω → Finset E → GrVertex q (Space ι) → Space ι)
    (S₂ : Ω → Finset ι → GrVertex q (Space ι) → Space ι)
    (P : Finset E → Finset ι → GrVertex q (Space ι) → Prop) {c m : ℝ} (hc : 0 ≤ c)
    (hacc : ∀ U V Q, P U V Q →
      c ≤ Probability.avg fun ω => if outerAccepts inst U V (S₁ ω U Q) (S₂ ω V Q) then (1 : ℝ) else 0)
    (hmass : m ≤ outerExp inst β q k fun U V Q => if P U V Q then (1 : ℝ) else 0) :
    ∃ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
      (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
      c * m ≤ outerValue inst β q k s₁ s₂ :=
  exists_strategies_of_le_avg S₁ S₂
    (le_avg_outerValue_of_event h0 h1 S₁ S₂ P hc hacc hmass)

/-! ## Reading a functional as an assignment

The outer game's answers are vectors in `Space ι`, while a `Q`-list pair carries a functional
on a subspace.  Over `F₂` with the standard basis these are the same data: `dotFun` is a bijection
onto the dual, so a functional on `W` extends to the whole space and is then `⟪a, ·⟫` for some
`a`.  That `a` is the answer.
-/

omit [DecidableEq E] [Fintype E] in
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Every global functional is a pairing.**  Over `F₂` with the standard basis, `dotFun` hits
every element of the dual: the coefficient at `i` is the value at the `i`-th basis vector. -/
theorem exists_dotFun_eq (g : Space ι →ₗ[F2] F2) :
    ∃ a : Space ι, dotFun a = g := by
  classical
  refine ⟨fun i => g (Pi.single i 1), LinearMap.ext fun v => ?_⟩
  rw [dotFun_apply]
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : F2) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_apply, ite_eq_right (Ne.symm hij), smul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  calc ∑ i : ι, g (Pi.single i 1) * v i
      = ∑ i : ι, g (v i • Pi.single i (1 : F2)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = g (∑ i : ι, v i • Pi.single i (1 : F2)) := (map_sum g _ _).symm
    _ = g v := by rw [← hv]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
omit [DecidableEq E] [Fintype E] in
/-- **A functional on a subspace is induced by a vector.**  Extend it to the whole space
(`LinearMap.exists_extend`), then read off its coefficients. -/
theorem exists_dotFun_globalRes (W : Submodule F2 (Space ι)) (f : LocalFun W) :
    ∃ a : Space ι, globalRes (dotFun a) W = f := by
  obtain ⟨g, hg⟩ := f.exists_extend
  obtain ⟨a, ha⟩ := exists_dotFun_eq (ι := ι) g
  exact ⟨a, by rw [globalRes, ha, hg]⟩

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
omit [DecidableEq E] [Fintype E] in
/-- **A functional on a subspace of a window is induced by an ambient vector.**  The `Q`-list of
`F_U` lives on the window `↥X_U`, so a maximal pair's `g` is a functional on a submodule of the
window, while the outer game's answer is a vector of the ambient space.  The proof pushes the
subspace forward by `W.subtype`, carries the functional along the induced isomorphism, and
extends.

`WindowGrassmann.windowFunPull` does the `ℓ`-dimensional case in the opposite direction. -/
theorem exists_dotFun_of_window (W : Submodule F2 (Space ι)) (K : Submodule F2 ↥W)
    (f : LocalFun K) :
    ∃ a : Space ι, ∀ x : K, dotFun a ((W.subtype : ↥W →ₗ[F2] Space ι) (x : ↥W)) = f x := by
  classical
  -- transport `f` to the image
  set g : LocalFun (K.map W.subtype) :=
    f.comp (Submodule.equivSubtypeMap W K).symm.toLinearMap with hg
  obtain ⟨a, ha⟩ := exists_dotFun_globalRes (ι := ι) (K.map W.subtype) g
  refine ⟨a, fun x => ?_⟩
  have hmem : ((W.subtype : ↥W →ₗ[F2] Space ι) (x : ↥W)) ∈ K.map W.subtype :=
    ⟨(x : ↥W), x.2, rfl⟩
  have hval : dotFun a ((W.subtype : ↥W →ₗ[F2] Space ι) (x : ↥W))
      = g ⟨_, hmem⟩ := by
    rw [← ha]
    rfl
  rw [hval, hg]
  show f ((Submodule.equivSubtypeMap W K).symm ⟨_, hmem⟩) = f x
  congr 1

/-! ## The first player's answer

In step 5 of the soundness proof player 1 answers with a global assignment read off a maximal
pair `(f, W)` of the `Q`-list.  That answer is legal (it satisfies every equation of `U`, as
`outerAccepts` demands) because `f` respects the side condition `(H_U, h_U)`, which is
the conclusion of `maximal_respects_sideCondition`.

`satisfies_of_respects_sideCondition` isolates that implication: any vector inducing `f` on `W`
satisfies `U`.  It needs `H_U ≤ W`; otherwise `x_e` need not lie in `W` and nothing is known
about the equation `e`.
-/

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **A side-condition-respecting functional gives a legal answer.**  If `a` induces `f` on `W`
and `f` respects `(H_U, h_U)`, then `a` satisfies every equation of `U`. -/
theorem satisfies_of_respects_sideCondition {U : Finset E} (hU : inst.Legit U)
    {W : Submodule F2 (Space ι)} (hHW : inst.eqSpace U ≤ W) (f : LocalFun W)
    (hf : (inst.sideCondition U).Respects (by simpa using hHW) f)
    {a : Space ι} (ha : globalRes (dotFun a) W = f) :
    ∀ e ∈ U, inst.Satisfies a e := by
  intro e he
  have hmem : inst.eqVec e ∈ inst.eqSpace U := inst.eqVec_mem_eqSpace he
  have hresp := (SideCondition.respects_iff _ _ _).1 hf ⟨inst.eqVec e, by simpa using hmem⟩
  have hleft : dotFun a (inst.eqVec e) = f ⟨inst.eqVec e, hHW hmem⟩ := by
    rw [← ha]
    rfl
  rw [Satisfies, hleft]
  refine hresp.trans ?_
  show inst.eqFun U ⟨inst.eqVec e, hmem⟩ = inst.rhs e
  rw [eqFun, globalRes_apply, inst.dotFun_rhsWitness_eqVec hU he]

/-! ## The second player's table

The paper's second player reads `F_V[L] := A(U, L)` for an arbitrary `U ⊇ V`, which is well
defined only because its `A` is the unfolding of a folded assignment.  In `lemS_goodEvent`,
`lemS_strategies` and `lem_s` this table is the hypothesis `FV`: a table of `ell`-spaces for each
variable set `V`, agreeing with `A U` on every `ell`-space `L ≤ X_V` with `L ∩ H_U = 0`.  The
`(ell-1)`-space table `B` cannot serve as the second player's table, since `M_Q^η` is defined for
tables of `ell`-spaces.

`unfoldedAccepts` is the statement that `B V` is the restriction of `A U` on one edge:

    `resLE h (A U L) = B (restrVars U p) L'` .

`resLE_eq_of_unfoldedAccepts` records this reading.
-/

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The second player's table is the first player's restriction, on accepted edges.**  On an
edge where `unfoldedAccepts` holds, `B V` at `L'` is the restriction of `A U` at `L`. -/
theorem resLE_eq_of_unfoldedAccepts
    (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
    (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp)
    {x : EdgeIndex ι E ell} (h : unfoldedAccepts inst ell A B x) :
    ∃ hle : (x.2.1 : Submodule F2 (Space ι)) ≤ (x.2.2 : Submodule F2 (Space ι)),
      resLE hle (A x.1.1 x.2.2) = B (restrVars inst x.1.1 x.1.2) x.2.1 := h

/-! ## The players' randomized answers, and their conditional success probability

This section composes the three ingredients of `UniqueGames.DKKMS.Soundness.Players` into the
paper's

> If this happens, then with probability at least `2^{-i} ≥ 2^{-r}` over the `i` random choices of
> the first player, the players win.

Both players answer by realizing a pair: `pairVec p` is an ambient vector inducing `p.g` on
`p.W`.  Player 1 then tosses its coins, which move the answer inside the coset
`pairVec p + {v : ⟪v,·⟫ annihilates p.W}`, the `i = codim W` free bits of the paper, and player 2
selects its pair by a uniform index into an enumeration of its `Q`-list.  The coins are
independent, so the seed is a product and the two costs multiply.
-/

/-- **The vector realizing a pair.**  Over `F₂` the standard basis makes `dotFun` onto the dual,
so a functional on a subspace is induced by an ambient vector (`exists_dotFun_globalRes`); this is
that vector, and it is a player's answer before any coins are tossed. -/
def pairVec (p : Pair (Space ι)) : Space ι :=
  Classical.choose (exists_dotFun_globalRes p.W p.g)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem globalRes_pairVec (p : Pair (Space ι)) :
    globalRes (dotFun (pairVec (ι := ι) p)) p.W = p.g :=
  Classical.choose_spec (exists_dotFun_globalRes p.W p.g)

/-- The pairing `w ↦ dotFun w` as a linear map into the dual; its linearity in `w` makes the coset
of answers realizing a pair a linear image. -/
def dotHom : Space ι →ₗ[F2] (Space ι →ₗ[F2] F2) where
  toFun := dotFun
  map_add' w w' := by
    refine LinearMap.ext fun v => ?_
    simp [dotFun_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    refine LinearMap.ext fun v => ?_
    simp only [dotFun_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
@[simp] theorem dotHom_apply (w : Space ι) : dotHom w = dotFun w := rfl

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The first player's coins.**  There is a linear map whose image is exactly the vectors
annihilating `W`; adding `π z` for a uniform `z` therefore runs `pairVec p` uniformly over all
the answers inducing `p.g` on `W`, which is the paper's "the player chooses `i` bits to randomly
extend `f` to a linear function on all of `X_U`". -/
theorem exists_coinMap (W : Submodule F2 (Space ι)) :
    ∃ π : Space ι →ₗ[F2] Space ι, (∀ z, dotFun (π z) ∈ annih W) ∧
      ∀ u ∈ annih W, ∃ z, dotFun (π z) = u := by
  classical
  obtain ⟨π₀, hπ₀⟩ := exists_surjective_proj (Submodule.comap (dotHom (ι := ι)) (annih W))
  refine ⟨(Submodule.comap (dotHom (ι := ι)) (annih W)).subtype.comp π₀, fun z => ?_, ?_⟩
  · exact (π₀ z).2
  · intro u hu
    obtain ⟨v, hv⟩ := exists_dotFun_eq u
    have hvmem : v ∈ Submodule.comap (dotHom (ι := ι)) (annih W) := by
      rw [Submodule.mem_comap, dotHom_apply, hv]
      exact hu
    obtain ⟨z, hz⟩ := hπ₀ ⟨v, hvmem⟩
    refine ⟨z, ?_⟩
    have : ((Submodule.comap (dotHom (ι := ι)) (annih W)).subtype.comp π₀) z = v :=
      congrArg Subtype.val hz
    rw [this, hv]

open Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- **The agreement event, at one question pair.**  Player 1 answers by realizing `p₁` and tossing
its coins; player 2 answers `b`, realizing a pair `p₂` whose function agrees with `p₁`'s on
`W ∩ X_V`.  Then the verifier accepts with probability at least `2^{-i}`, where `i` bounds
`dim X_V - dim(W ∩ X_V)` (the conclusion of the auxiliary lemma `lem_aux`).

The two conjuncts of `outerAccepts` are handled separately: the equations of `U` are satisfied
for every value of the coins, because `p₁.g` respects the side condition
(`satisfies_of_respects_sideCondition`), while agreement on `V` is the event that costs the
`2^{-i}`. -/
theorem inv_pow_le_avg_outerAccepts {U : Finset E} (hU : inst.Legit U) (V : Finset ι)
    (p₁ p₂ : Pair (Space ι)) (b : Space ι) (π : Space ι →ₗ[F2] Space ι)
    (hmem : ∀ z, dotFun (π z) ∈ annih p₁.W)
    (hsurj : ∀ u ∈ annih p₁.W, ∃ z, dotFun (π z) = u)
    (hH : inst.eqSpace U ≤ p₁.W)
    (hresp : (inst.sideCondition U).Respects (by simpa using hH) p₁.g)
    (hb : globalRes (dotFun b) p₂.W = p₂.g)
    (hle : p₁.W ⊓ coordSpace V ≤ p₂.W)
    (hext : resLE hle p₂.g = resLE (inf_le_left : p₁.W ⊓ coordSpace V ≤ p₁.W) p₁.g)
    {i : ℕ}
    (hdim : Module.finrank F2 (coordSpace (ι := ι) V)
      ≤ Module.finrank F2 (p₁.W ⊓ coordSpace V : Submodule F2 (Space ι)) + i) :
    (((2 : ℝ) ^ i))⁻¹ ≤ Probability.avg fun z : Space ι =>
      if outerAccepts inst U V (pairVec p₁ + π z) b then (1 : ℝ) else 0 := by
  classical
  set ga : Space ι →ₗ[F2] F2 := dotFun (pairVec p₁) with hga
  set π' : Space ι →ₗ[F2] ↥(annih p₁.W) :=
    LinearMap.codRestrict (annih p₁.W) ((dotHom (ι := ι)).comp π) hmem with hπ'
  have hcoe : ∀ z, ((π' z : Space ι →ₗ[F2] F2)) = dotFun (π z) := fun _ => rfl
  have hπ'surj : Function.Surjective π' := by
    intro u
    obtain ⟨z, hz⟩ := hsurj (u : Space ι →ₗ[F2] F2) u.2
    exact ⟨z, Subtype.ext hz⟩
  -- the two answers already agree on `W ⊓ X_V`
  have hagr : ∀ x ∈ p₁.W ⊓ coordSpace (ι := ι) V, ga x = dotFun b x := by
    intro x hx
    obtain ⟨hx1, _⟩ := Submodule.mem_inf.1 hx
    have h1 : ga x = p₁.g ⟨x, hx1⟩ := by
      rw [hga, ← globalRes_pairVec p₁]
      rfl
    have h2 : dotFun b x = p₂.g ⟨x, hle hx⟩ := by
      rw [← hb]
      rfl
    have h3 := congrArg (fun f : LocalFun (p₁.W ⊓ coordSpace (ι := ι) V) => f ⟨x, hx⟩) hext
    simp only [resLE_apply] at h3
    rw [h1, h2, h3]
  have hkey := inv_pow_le_avg_agree p₁.W (coordSpace V) π' hπ'surj ga (dotFun b) hagr hdim
  refine le_trans hkey (le_of_eq (congrArg Probability.avg (funext fun z => ?_)))
  -- the two indicators agree: the equations are satisfied whatever the coins
  have hdot : dotFun (pairVec p₁ + π z) = ga + (π' z : Space ι →ₗ[F2] F2) := by
    rw [hga, hcoe z]
    exact map_add (dotHom (ι := ι)) _ _
  have hker : globalRes ((π' z : Space ι →ₗ[F2] F2)) p₁.W = 0 :=
    (LinearMap.mem_ker).1 (π' z).2
  have hsat : ∀ e ∈ U, inst.Satisfies (pairVec p₁ + π z) e := by
    refine satisfies_of_respects_sideCondition hU hH p₁.g hresp ?_
    rw [hdot, globalRes_add, hker, add_zero, hga, globalRes_pairVec]
  by_cases hagree : globalRes (ga + (π' z : Space ι →ₗ[F2] F2)) (coordSpace V)
      = globalRes (dotFun b) (coordSpace V)
  · rw [ite_eq_left hagree, ite_eq_left (outerAccepts_of (by rw [hdot]; exact hagree) hsat)]
  · rw [ite_eq_right hagree, ite_eq_right ?_]
    intro hacc
    exact hagree (by rw [← hdot]; exact (agree_on_iff_globalRes_eq V _ b).1 hacc.1)

open Boolean
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- **The conditional success probability, both players' coins together.**  The seed is a product:
player 1's extension bits and player 2's choice of a member of its list are independent, so the
two costs multiply: `1/N` for the selection, `2^{-i}` for the agreement.

This is the display at the end of §5.2, with `N` the bound `2^q 2^{8r²ℓ} η_r^{-exp r}` on the size
of `M_Q^η(F_V)` from the first main lemma of §3.5.  Neither factor depends on `k`. -/
theorem le_avg_outerAccepts_seed {N : ℕ} {U : Finset E} (hU : inst.Legit U) (V : Finset ι)
    (p₁ : Pair (Space ι)) (π : Space ι →ₗ[F2] Space ι)
    (hmem : ∀ z, dotFun (π z) ∈ annih p₁.W)
    (hsurj : ∀ u ∈ annih p₁.W, ∃ z, dotFun (π z) = u)
    (hH : inst.eqSpace U ≤ p₁.W)
    (hresp : (inst.sideCondition U).Respects (by simpa using hH) p₁.g)
    (enum : Fin N → Pair (Space ι)) (j₀ : Fin N)
    (hle : p₁.W ⊓ coordSpace V ≤ (enum j₀).W)
    (hext : resLE hle (enum j₀).g
      = resLE (inf_le_left : p₁.W ⊓ coordSpace V ≤ p₁.W) p₁.g)
    {i : ℕ}
    (hdim : Module.finrank F2 (coordSpace (ι := ι) V)
      ≤ Module.finrank F2 (p₁.W ⊓ coordSpace V : Submodule F2 (Space ι)) + i) :
    ((N : ℝ))⁻¹ * (((2 : ℝ) ^ i))⁻¹ ≤ Probability.avg fun ω : Space ι × Fin N =>
      if outerAccepts inst U V (pairVec p₁ + π ω.1) (pairVec (enum ω.2)) then (1 : ℝ) else 0 := by
  classical
  rw [avg_prod (fun (z : Space ι) (j : Fin N) =>
    if outerAccepts inst U V (pairVec p₁ + π z) (pairVec (enum j)) then (1 : ℝ) else 0)]
  have hnn : ∀ j : Fin N, (0 : ℝ) ≤ Probability.avg fun z : Space ι =>
      if outerAccepts inst U V (pairVec p₁ + π z) (pairVec (enum j)) then (1 : ℝ) else 0 :=
    fun j => Probability.avg_nonneg fun z => by split <;> norm_num
  have hj₀ := inv_pow_le_avg_outerAccepts hU V p₁ (enum j₀) (pairVec (enum j₀)) π hmem hsurj hH
    hresp (globalRes_pairVec (enum j₀)) hle hext hdim
  have hstep := single_div_le_avg (fun j : Fin N => Probability.avg fun z : Space ι =>
    if outerAccepts inst U V (pairVec p₁ + π z) (pairVec (enum j)) then (1 : ℝ) else 0) hnn j₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fin.pos j₀
  refine le_trans ?_ hstep
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hNpos]
  exact hj₀


/-! ## The good event of step 5, and the strategies it produces

Step 5 of the soundness proof is split where the paper splits it.  Everything after "assume
`E₁ ∧ E₂ ∧ E₃` and suppose the first player chooses `(f,W) ∈ M_Q^τ(F_U)`" is proved above and
composed here; `lemS_goodEvent` shows that the good event has positive mass.

`GoodEvent` is a predicate on a question triple `(U,V,Q)` that collects the four facts the
composed lemmas use:

1. `U` is legitimate (so `h_U` is well posed);
2. player 1's pair respects the side condition `(H_U, h_U)`: this is the test-side lemma of
   §3.5, `maximal_respects_sideCondition` (in `UniqueGames.DKKMS.TestSide.Assembly`), and it
   makes player 1's answer satisfy `U`;
3. the dimension count `dim X_V ≤ dim(W ∩ X_V) + r`, from the auxiliary lemma `lem_aux`;
4. player 2's list contains, at some index, a pair extending `(f|_{W∩X_V}, W∩X_V)`: this is the
   `η`-occurrence of §5.2 together with `exists_qList_extends` and the enumeration of the list
   given by the size bound of the first main lemma of §3.5.

The section also contains the numerical lemmas of this step: the density of invalid
`ell`-spaces in a restriction window, the `0.99` subwindow estimate, the error allowances of the
restriction transfer, and the `0.8`-to-`0.3` averaging step.
-/

/-- The first player's coin map at a zoom-out `W`: a fixed choice of the map of `exists_coinMap`. -/
def coinMap (W : Submodule F2 (Space ι)) : Space ι →ₗ[F2] Space ι :=
  Classical.choose (exists_coinMap (ι := ι) W)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem coinMap_mem (W : Submodule F2 (Space ι)) (z : Space ι) :
    dotFun (coinMap (ι := ι) W z) ∈ annih W :=
  (Classical.choose_spec (exists_coinMap (ι := ι) W)).1 z

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem coinMap_surjective (W : Submodule F2 (Space ι)) :
    ∀ u ∈ annih W, ∃ z, dotFun (coinMap (ι := ι) W z) = u :=
  (Classical.choose_spec (exists_coinMap (ι := ι) W)).2

open Boolean Grassmann
omit [Fintype E] in
open Classical in
/-- **The invalid part of a restriction window has density at most `2^(ell+1-k)`, with
denominators cleared.**  Here `V` is the variable set retained by one valid restriction of a
legitimate `k`-tuple.  The whole equations contribute one dimension to `H_U ∩ X_V` and three
coordinates to `X_V`; keeping that intersection dimension in `card_zoom_bad_mul_pow_inf_le`
gives the stated uniform cancellation. -/
theorem card_restrVars_zoom_bad_mul_pow_le {U : Finset E} {p : ∀ e ∈ U, Option ι}
    {Q : Submodule F2 (Space ι)} {q ell k : ℕ} (hU : inst.Legit U) (hk : U.card = k)
    (hp : inst.ValidRestriction U (toRestriction U p))
    (hQH : Q ⊓ inst.eqSpace U = ⊥)
    (hQW : Q ≤ coordSpace (restrVars inst U p)) (hQ : Module.finrank F2 Q = q)
    (hq : q < ell) (hell : ell ≤ (restrVars inst U p).card) :
    ((zoom ell Q (coordSpace (restrVars inst U p))).filter fun L : GrVertex ell (Space ι) =>
        ((L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U : Submodule F2 (Space ι)) ≠ ⊥).card
        * 2 ^ k
      ≤ 2 ^ (ell + 1) * (zoom ell Q (coordSpace (restrVars inst U p))).card := by
  classical
  set m := (wholeSet U (toRestriction U p)).card with hm
  set bad := ((zoom ell Q (coordSpace (restrVars inst U p))).filter
    fun L : GrVertex ell (Space ι) =>
      ((L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U : Submodule F2 (Space ι)) ≠ ⊥).card
    with hbad
  set Z := (zoom ell Q (coordSpace (restrVars inst U p))).card with hZ
  have hmain := card_zoom_bad_mul_pow_inf_le (H := inst.eqSpace U) hQH hQW hQ hq
    (by rw [finrank_coordSpace]; exact hell)
  have hVrank : Module.finrank F2 (coordSpace (restrVars inst U p)) = 2 * m + k := by
    rw [finrank_coordSpace, restrVars, card_restrictVars_eq hU hp, hk, hm]
  have hinfrank : Module.finrank F2
      (inst.eqSpace U ⊓ coordSpace (restrVars inst U p) : Submodule F2 (Space ι)) = m := by
    rw [restrVars, hm]
    exact finrank_eqSpace_inf_coordSpace hU hp
  rw [← hbad, ← hZ, hVrank, hinfrank] at hmain
  have hcancel : bad * 2 ^ (m + k) ≤ 2 ^ (ell + 1) * Z := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ m) ?_ (Nat.two_pow_pos m)
    calc 2 ^ m * (bad * 2 ^ (m + k))
        = bad * 2 ^ (2 * m + k) := by rw [show 2 * m + k = m + (m + k) by omega, pow_add]; ring
      _ ≤ 2 ^ (m + ell + 1) * Z := hmain
      _ = 2 ^ m * (2 ^ (ell + 1) * Z) := by
        rw [show m + ell + 1 = m + (ell + 1) by omega, pow_add]
        ring
  exact le_trans (Nat.mul_le_mul_left bad (Nat.pow_le_pow_right (by norm_num) (by omega))) hcancel

open Boolean
omit [Fintype E] in
open Classical in
/-- **Conditional density of invalid `ell`-spaces for the paper's `F_V`.**  Once `Q` is generic
for `H_U`, at most a `2^(ell+1)/2^k` share of the `ell`-spaces through `Q` inside `X_V` meet
`H_U` nontrivially, i.e. fail to be a valid parent for the folded-window evaluation law. -/
theorem avgOn_restrVars_zoom_bad_le {U : Finset E} {p : ∀ e ∈ U, Option ι}
    {Q : Submodule F2 (Space ι)} {q ell k : ℕ} (hU : inst.Legit U) (hk : U.card = k)
    (hp : inst.ValidRestriction U (toRestriction U p))
    (hQH : Q ⊓ inst.eqSpace U = ⊥)
    (hQW : Q ≤ coordSpace (restrVars inst U p)) (hQ : Module.finrank F2 Q = q)
    (hq : q < ell) (hell : ell ≤ (restrVars inst U p).card) :
    Probability.avgOn (zoom ell Q (coordSpace (restrVars inst U p)))
        (fun L => if ((L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U
            : Submodule F2 (Space ι)) ≠ ⊥ then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (ell + 1) / 2 ^ k := by
  classical
  have hZne : (zoom ell Q (coordSpace (restrVars inst U p))).Nonempty :=
    zoom_nonempty hQW (by rw [hQ]; omega) (by rw [finrank_coordSpace]; exact hell)
  have hZpos : (0 : ℝ) < ((zoom ell Q (coordSpace (restrVars inst U p))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hZne
  have hcount := card_restrVars_zoom_bad_mul_pow_le hU hk hp hQH hQW hQ hq hell
  rw [avgOn_indicator, div_le_div_iff₀ hZpos (by positivity)]
  exact_mod_cast hcount

open Boolean Grassmann
omit [Fintype E] in
open Classical in
/-- **Replacing `F_U` by `F_V` in one conditioned restriction fiber.**  Replacing `F_U` by the
folded table `F_V` and restricting `(f,W)` to `W ∩ X_V` costs at most the density of invalid
`ell`-spaces. -/
theorem avgOn_agreesWith_restrict_inf_lower {U : Finset E} {p : ∀ e ∈ U, Option ι}
    {Q : Submodule F2 (Space ι)} {q ell k : ℕ} (hU : inst.Legit U) (hk : U.card = k)
    (hp : inst.ValidRestriction U (toRestriction U p))
    (hQH : Q ⊓ inst.eqSpace U = ⊥)
    (hQW : Q ≤ coordSpace (restrVars inst U p)) (hQ : Module.finrank F2 Q = q)
    (hq : q < ell) (hell : ell ≤ (restrVars inst U p).card)
    (FU FV : Assignment ell (Space ι)) (a : Pair (Space ι))
    (hfold : ∀ L : GrVertex ell (Space ι),
      (L : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst U p) →
      (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ → FV L = FU L) :
    Probability.avgOn (zoom ell Q (coordSpace (restrVars inst U p))) (agreesWith FU a) -
        (2 : ℝ) ^ (ell + 1) / 2 ^ k
      ≤ Probability.avgOn (zoom ell Q (coordSpace (restrVars inst U p)))
          (agreesWith FV
            { W := a.W ⊓ coordSpace (restrVars inst U p)
              g := resLE inf_le_left a.g }) := by
  classical
  let Z := zoom ell Q (coordSpace (restrVars inst U p))
  let aV : Pair (Space ι) :=
    { W := a.W ⊓ coordSpace (restrVars inst U p)
      g := resLE inf_le_left a.g }
  let bad : GrVertex ell (Space ι) → ℝ := fun L =>
    if ((L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U
        : Submodule F2 (Space ι)) ≠ ⊥ then 1 else 0
  have hpoint : ∀ L ∈ Z, agreesWith FU a L ≤ agreesWith FV aV L + bad L := by
    intro L hL
    have hLX : (L : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst U p) :=
      (mem_zoom.1 hL).2
    by_cases hbad : ((L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U
        : Submodule F2 (Space ι)) ≠ ⊥
    · have hleft := agreesWith_le_one FU a L
      have hright := agreesWith_nonneg FV aV L
      simp only [bad, ite_eq_left hbad]
      linarith
    · have hgood : (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ := not_ne_iff.mp hbad
      have hbad0 : bad L = 0 := by simp [bad, hgood]
      by_cases hLW : (L : Submodule F2 (Space ι)) ≤ a.W
      · have hLV : (L : Submodule F2 (Space ι)) ≤ aV.W := le_inf hLW hLX
        by_cases hag : FU L = resLE hLW a.g
        · have hagrV : FV L = resLE hLV aV.g := by
            rw [hfold L hLX hgood, hag]
            exact (resLE_trans hLV inf_le_left a.g).symm
          simp [agreesWith, hLW, hLV, hag, hagrV, hbad0]
        · rw [show agreesWith FU a L = 0 by simp [agreesWith, hLW, hag], hbad0, add_zero]
          exact agreesWith_nonneg FV aV L
      · rw [show agreesWith FU a L = 0 by simp [agreesWith, hLW], hbad0, add_zero]
        exact agreesWith_nonneg FV aV L
  have havg : Probability.avgOn Z (agreesWith FU a)
      ≤ Probability.avgOn Z (fun L => agreesWith FV aV L + bad L) := by
    unfold Probability.avgOn
    by_cases hZ : Z.card = 0
    · simp [hZ]
    · rw [dite_eq_right hZ, dite_eq_right hZ]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (by positivity)
  have hbadBound : Probability.avgOn Z bad ≤ (2 : ℝ) ^ (ell + 1) / 2 ^ k := by
    simpa only [Z, bad] using
      avgOn_restrVars_zoom_bad_le hU hk hp hQH hQW hQ hq hell
  rw [avgOn_add] at havg
  have hfinal : Probability.avgOn Z (agreesWith FU a) - (2 : ℝ) ^ (ell + 1) / 2 ^ k
      ≤ Probability.avgOn Z (agreesWith FV aV) := by
    linarith
  simpa only [Z, aV] using hfinal

open Boolean
omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Condition an agreement event onto its supporting subwindow.**  When `a.W ≤ X`, its
agreement indicator vanishes off `Zoom[Q,a.W]`, so its average on `Zoom[Q,X]` is the subwindow
density times `agrWith`. -/
theorem avgOn_agreesWith_eq_card_ratio_mul_agrWith {Q X : Submodule F2 (Space ι)}
    {ell : ℕ} (F : Assignment ell (Space ι)) (a : Pair (Space ι)) (haX : a.W ≤ X)
    (hZne : (zoom ell Q X).Nonempty) :
    Probability.avgOn (zoom ell Q X) (agreesWith F a)
      = ((zoom ell Q a.W).card : ℝ) / ((zoom ell Q X).card : ℝ) * agrWith F Q a := by
  classical
  let Z := zoom ell Q X
  let T := zoom ell Q a.W
  have hTZ : T ⊆ Z := by
    intro L hL
    exact mem_zoom.2 ⟨(mem_zoom.1 hL).1, (mem_zoom.1 hL).2.trans haX⟩
  have hsum : ∑ L ∈ Z, agreesWith F a L = ∑ L ∈ T, agreesWith F a L := by
    exact (Finset.sum_subset hTZ fun L hL hnot => by
      rw [agreesWith, dite_eq_right]
      intro hLa
      exact hnot (mem_zoom.2 ⟨(mem_zoom.1 hL).1, hLa⟩)).symm
  have hZcard : Z.card ≠ 0 := Finset.card_ne_zero.2 (by simpa only [Z] using hZne)
  change Probability.avgOn Z (agreesWith F a) = (T.card : ℝ) / (Z.card : ℝ) * agrWith F Q a
  rw [agrWith]
  change Probability.avgOn Z (agreesWith F a) =
    (T.card : ℝ) / (Z.card : ℝ) * Probability.avgOn T (agreesWith F a)
  unfold Probability.avgOn
  rw [dite_eq_right hZcard]
  by_cases hTcard : T.card = 0
  · have hTe : T = ∅ := Finset.card_eq_zero.mp hTcard
    rw [dite_eq_left hTcard, hsum, hTe]
    simp
  · rw [dite_eq_right hTcard, hsum]
    field_simp

/-- For `0 ≤ x ≤ 1`, the binomial expansion is bounded by replacing every positive power of
`x` by `x` and summing the remaining coefficients. -/
theorem one_add_pow_le_one_add_two_pow_sub_one_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x
  | 0 => by simp
  | n + 1 => by
      have hA : 0 ≤ (2 : ℝ) ^ n - 1 := by
        have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        linarith
      have hxx : x * x ≤ x := by nlinarith
      have hmul : ((2 : ℝ) ^ n - 1) * (x * x) ≤ ((2 : ℝ) ^ n - 1) * x :=
        mul_le_mul_of_nonneg_left hxx hA
      calc
        (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := by rw [pow_succ]
        _ ≤ (1 + ((2 : ℝ) ^ n - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right
            (one_add_pow_le_one_add_two_pow_sub_one_mul hx0 hx1 n) (by linarith)
        _ ≤ 1 + ((2 : ℝ) ^ (n + 1) - 1) * x := by
          rw [pow_succ]
          nlinarith

/-- `2^{ell-q+1} / 2^{d-q+1} ≤ 1 / 2^g` whenever `q ≤ ell ≤ d` and `g ≤ d - ell`. -/
theorem pow_ratio_le_inv_pow_of_gap {q ell d g : ℕ} (hqell : q ≤ ell)
    (helld : ell ≤ d) (hgap : g ≤ d - ell) :
    (2 : ℝ) ^ (ell - q + 1) / 2 ^ (d - q + 1) ≤ 1 / 2 ^ g := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The finite-dimensional correction in the paper's `0.99` subwindow estimate is absorbed once
the ambient rank exceeds `ell` by the margin `2r + 7` (hypothesis `hlarge`). -/
theorem restriction_ratio_close {q ell c r d : ℕ} (hqell : q ≤ ell) (hcr : c ≤ r)
    (hlarge : ell + 2 * r + 7 ≤ d + c) :
    (99 : ℝ) / 100 *
      (1 + (2 : ℝ) ^ (ell - q + 1) / 2 ^ (d - q + 1)) ^ c ≤ 1 := by
  have helld : ell ≤ d := by omega
  have hgap : r + 7 ≤ d - ell := by omega
  let x : ℝ := (2 : ℝ) ^ (ell - q + 1) / 2 ^ (d - q + 1)
  have hx0 : 0 ≤ x := by positivity
  have hxsmall : x ≤ 1 / 2 ^ (r + 7) :=
    pow_ratio_le_inv_pow_of_gap hqell helld hgap
  have hx1 : x ≤ 1 := by
    refine hxsmall.trans ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hpow := one_add_pow_le_one_add_two_pow_sub_one_mul hx0 hx1 c
  have hcPow : (2 : ℝ) ^ c - 1 ≤ 2 ^ r := by
    have hmono : (2 : ℝ) ^ c ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hcr
    linarith
  have hprod : ((2 : ℝ) ^ c - 1) * x ≤ 1 / 128 := by
    calc
      ((2 : ℝ) ^ c - 1) * x ≤ 2 ^ r * (1 / 2 ^ (r + 7)) :=
        mul_le_mul hcPow hxsmall hx0 (by positivity)
      _ = 1 / 128 := by
        rw [show r + 7 = r + 7 from rfl, pow_add]
        norm_num
        field_simp
  dsimp only [x] at hpow ⊢
  calc
    (99 : ℝ) / 100 *
        (1 + (2 : ℝ) ^ (ell - q + 1) / 2 ^ (d - q + 1)) ^ c
        ≤ (99 : ℝ) / 100 * (1 + 1 / 128) := by nlinarith
    _ ≤ 1 := by norm_num

/-- A fixed numerator divided by `2^k` is eventually below any positive real threshold. -/
theorem exists_pow_div_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (2 : ℝ) ^ A / 2 ^ k ≤ ε := by
  refine ⟨Nat.ceil ((2 : ℝ) ^ A / ε), ?_⟩
  intro k hk
  have hbase : (2 : ℝ) ^ A / ε ≤ (k : ℝ) := by
    calc
      (2 : ℝ) ^ A / ε ≤ (Nat.ceil ((2 : ℝ) ^ A / ε) : ℕ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast hk
  have hsucc : k + 1 ≤ 2 ^ k := by
    simpa using Nat.choose_succ_le_two_pow k 1
  have hkpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.le_succ k |>.trans hsucc)
  have hcleared : (2 : ℝ) ^ A ≤ 2 ^ k * ε := by
    rw [div_le_iff₀ hε] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hkpow hε.le)
  rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using hcleared

/-- The square of the covering error scale: `(√β·k^{1/4})² = β·√k`. -/
theorem sqrt_mul_rpow_sq {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = β * Real.sqrt k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrpow : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk0]
    norm_num
  rw [mul_pow, Real.sq_sqrt hβ, hrpow]

/-- An arithmetic step of `exists_goodEvent_numeric_regime`, kept in its own lemma so that
`nlinarith` runs in a small context. -/
private lemma le_div_three_of_mul_six_le {θ ρ p : ℝ} (hc : θ * (6 * p) ≤ ρ) :
    2 * (θ * p) ≤ ρ / 3 := by nlinarith

/-- An arithmetic step of `exists_goodEvent_numeric_regime`; see
`le_div_three_of_mul_six_le`. -/
private lemma le_div_three_of_mul_three_le {θ ρ p : ℝ} (hc : θ * (3 * p) ≤ ρ) :
    p * θ ≤ ρ / 3 := by nlinarith

/-- One positive error allowance `θ` and one lower bound `k₀` on `k` together make the bound on
the outer event with genericity nonnegative and discharge all numerical hypotheses of the
restriction transfer. -/
theorem exists_goodEvent_numeric_regime {α τmin : ℝ} (hα : 0 < α) (hτmin : 0 < τmin)
    (q r ell : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ β : ℝ,
      0 ≤ β → β ≤ 1 →
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
      α / 4 ≤ α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
          2 ^ (k + q + 1) / 2 ^ (3 * k) - 6 * (β * Real.sqrt k * 2 ^ (q + 4)) ∧
      ell + 2 * r + 7 ≤ 3 * k ∧
      2 * (θ * 2 ^ (ell + 5)) ≤
        ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3 ∧
      (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤
        ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3 ∧
      (2 : ℝ) ^ (3 * q + r + 2) * θ ≤
        ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3 := by
  let ρ : ℝ := (19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  let θ : ℝ := min 1 (min (α / 4) (min (α / (24 * 2 ^ (q + 4)))
    (min (ρ / (6 * 2 ^ (ell + 5))) (ρ / (3 * 2 ^ (3 * q + r + 2))))))
  have hθ : 0 < θ := by
    dsimp only [θ]
    positivity
  have hθone : θ ≤ 1 := by simp [θ]
  have hθα : θ ≤ α / 4 := by simp [θ]
  have hθαquad : θ ≤ α / (24 * 2 ^ (q + 4)) := by simp [θ]
  have hθfirst : θ ≤ ρ / (6 * 2 ^ (ell + 5)) := by simp [θ]
  have hθthird : θ ≤ ρ / (3 * 2 ^ (3 * q + r + 2)) := by simp [θ]
  obtain ⟨kA, hkA⟩ := exists_pow_div_le (q + 1) (ε := α / 4) (by positivity)
  obtain ⟨kB, hkB⟩ := exists_pow_div_le (ell + 1) (ε := ρ / 3) (by positivity)
  refine ⟨θ, hθ, max 1 (max (ell + 2 * r + 7) (max kA kB)), ?_⟩
  intro k hk β hβ0 hβ1 hscale
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hlarge : ell + 2 * r + 7 ≤ 3 * k := by
    have : ell + 2 * r + 7 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    omega
  have hkA' : kA ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hkB' : kB ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hgenericBase := hkA k hkA'
  have hgeneric : (2 : ℝ) ^ (k + q + 1) / 2 ^ (3 * k) ≤ α / 4 := by
    have hden : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ (k + q + 1) / 2 ^ (3 * k) = 2 ^ (q + 1) / 2 ^ (2 * k) := by
        rw [show k + q + 1 = k + (q + 1) by omega, show 3 * k = k + 2 * k by omega,
          pow_add, pow_add]
        field_simp
        rw [pow_add]
      _ ≤ 2 ^ (q + 1) / 2 ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ α / 4 := hgenericBase
  have hscale0 : 0 ≤ Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hscaleSq :
      (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ θ ^ 2 :=
    pow_le_pow_left₀ hscale0 hscale 2
  have hθsq : θ ^ 2 ≤ θ := by nlinarith
  have hquadClear : θ * 2 ^ (q + 4) ≤ α / 24 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * 2 ^ (q + 4))).1 hθαquad
    nlinarith
  have hquad : 6 * (β * Real.sqrt k * 2 ^ (q + 4)) ≤ α / 4 := by
    rw [← sqrt_mul_rpow_sq hβ0 hk1]
    have hs := mul_le_mul_of_nonneg_right (hscaleSq.trans hθsq) (by positivity :
      (0 : ℝ) ≤ 2 ^ (q + 4))
    nlinarith
  have houter : α / 4 ≤ α - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) -
      2 ^ (k + q + 1) / 2 ^ (3 * k) - 6 * (β * Real.sqrt k * 2 ^ (q + 4)) := by
    have hscaleα : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ α / 4 :=
      hscale.trans hθα
    linarith
  have hfirst : 2 * (θ * 2 ^ (ell + 5)) ≤ ρ / 3 :=
    le_div_three_of_mul_six_le
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 6 * 2 ^ (ell + 5))).1 hθfirst)
  have hsecond := hkB k hkB'
  have hthird : (2 : ℝ) ^ (3 * q + r + 2) * θ ≤ ρ / 3 :=
    le_div_three_of_mul_three_le
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 3 * 2 ^ (3 * q + r + 2))).1 hθthird)
  exact ⟨houter, hlarge, by simpa only [ρ] using hfirst,
    by simpa only [ρ] using hsecond, by simpa only [ρ] using hthird⟩

/-- The three errors in the restriction transfer fit the paper's `0.19` margin once each is
allotted one third of the allowance. -/
theorem restriction_error_budget {β τmin τ θ : ℝ} {q ell c r k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hk : 1 ≤ k) (hcr : c ≤ r)
    (hτmin0 : 0 < τmin) (hτ : τmin ≤ τ)
    (hscale : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ)
    (hfirst : 2 * (θ * 2 ^ (ell + 5)) ≤
      ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3)
    (hsecond : (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤
      ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3)
    (hthird : (2 : ℝ) ^ (3 * q + r + 2) * θ ≤
      ((19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))) / 3) :
    2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) +
        (2 : ℝ) ^ (ell + 1) / 2 ^ k + 2 ^ (3 * q + c + 2) * β
      ≤ (19 : ℝ) / 100 * τ * (1 / 2 ^ (c * (ell - q))) := by
  let ρ : ℝ := (19 : ℝ) / 100 * τmin * (1 / 2 ^ (r * (ell - q)))
  have hsqrt0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
  have hsqrtSq : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt hβ0
  have hsqrt1 : Real.sqrt β ≤ 1 := by nlinarith
  have hβsqrt : β ≤ Real.sqrt β := by nlinarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkrpow : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hkR (by norm_num)
  have hsqrtScale : Real.sqrt β ≤ Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) :=
    le_mul_of_one_le_right hsqrt0 hkrpow
  have hβθ : β ≤ θ := hβsqrt.trans (hsqrtScale.trans hscale)
  have hfirst' :
      2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) ≤ ρ / 3 := by
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hscale (by positivity)) (by norm_num)).trans hfirst
  have hcoeff : (2 : ℝ) ^ (3 * q + c + 2) ≤ 2 ^ (3 * q + r + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hthird' : (2 : ℝ) ^ (3 * q + c + 2) * β ≤ ρ / 3 := by
    exact (mul_le_mul hcoeff hβθ hβ0 (by positivity)).trans hthird
  have hsum :
      2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) +
          (2 : ℝ) ^ (ell + 1) / 2 ^ k + 2 ^ (3 * q + c + 2) * β ≤ ρ := by
    dsimp only [ρ] at hfirst hsecond hthird hfirst' hthird' ⊢
    linarith
  have hexp : c * (ell - q) ≤ r * (ell - q) := Nat.mul_le_mul_right _ hcr
  have hpow : (2 : ℝ) ^ (c * (ell - q)) ≤ 2 ^ (r * (ell - q)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hfactor : (1 : ℝ) / 2 ^ (r * (ell - q)) ≤ 1 / 2 ^ (c * (ell - q)) := by
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
  have hrhs : ρ ≤ (19 : ℝ) / 100 * τ * (1 / 2 ^ (c * (ell - q))) := by
    dsimp only [ρ]
    have hτ0 : 0 ≤ τ := hτmin0.le.trans hτ
    exact mul_le_mul (mul_le_mul_of_nonneg_left hτ (by norm_num)) hfactor
      (by positivity) (mul_nonneg (by norm_num) hτ0)
  exact hsum.trans hrhs

open Boolean
omit [DecidableEq ι] [Fintype (Space ι)] in
open Classical in
/-- **The paper's `0.99` subwindow density.**  The only finite-dimensional correction to
`2^{-c(ell-q)}` is the one displayed in `hclose`; in the soundness lemma's order of quantifiers it
tends to one as the outer tuple size grows. -/
theorem ratio_card_zoom_below_ge_99 {Q Y X : Submodule F2 (Space ι)}
    {q ell c : ℕ} (hQY : Q ≤ Y) (hYX : Y ≤ X) (hQ : Module.finrank F2 Q = q)
    (hq : q ≤ ell) (hcodim : Module.finrank F2 Y + c = Module.finrank F2 X)
    (hdim : ell ≤ Module.finrank F2 Y)
    (hclose : (99 : ℝ) / 100 *
      (1 + (2 : ℝ) ^ (ell - q + 1) /
        2 ^ (Module.finrank F2 Y - q + 1)) ^ c ≤ 1) :
    (99 : ℝ) / 100 / 2 ^ (c * (ell - q))
      ≤ ((zoom ell Q Y).card : ℝ) / (zoom ell Q X).card := by
  have hQX : Q ≤ X := hQY.trans hYX
  have hshift : Module.finrank F2 Y - q = Module.finrank F2 X - q - c := by
    have hqY := Submodule.finrank_mono hQY
    omega
  have hmain := grCard_le_sharp (Module.finrank F2 X - q) (ell - q) c (by omega)
  rw [← hshift] at hmain
  have hcardY := card_zoom_eq_grCard (ell := ell) hQY hQ hq
  have hcardX := card_zoom_eq_grCard (ell := ell) hQX hQ hq
  rw [← hcardY, ← hcardX] at hmain
  have hpow : (0 : ℝ) < 2 ^ (c * (ell - q)) := by positivity
  have hXne : (zoom ell Q X).Nonempty :=
    zoom_nonempty hQX (by rw [hQ]; exact hq) (by omega)
  have hXpos : (0 : ℝ) < ((zoom ell Q X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hXne
  have hYnn : (0 : ℝ) ≤ ((zoom ell Q Y).card : ℝ) := by positivity
  have hfactor : (0 : ℝ) ≤ 2 ^ (c * (ell - q)) := le_of_lt hpow
  have hcleared : (99 : ℝ) / 100 * ((zoom ell Q X).card : ℝ)
      ≤ ((zoom ell Q Y).card : ℝ) * 2 ^ (c * (ell - q)) := by
    calc
      (99 : ℝ) / 100 * ((zoom ell Q X).card : ℝ)
          ≤ (99 : ℝ) / 100 *
              (2 ^ (c * (ell - q)) *
                (1 + (2 : ℝ) ^ (ell - q + 1) /
                  2 ^ (Module.finrank F2 Y - q + 1)) ^ c *
                ((zoom ell Q Y).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = 2 ^ (c * (ell - q)) *
            ((99 : ℝ) / 100 *
              (1 + (2 : ℝ) ^ (ell - q + 1) /
                2 ^ (Module.finrank F2 Y - q + 1)) ^ c) *
            ((zoom ell Q Y).card : ℝ) := by ring
      _ ≤ 2 ^ (c * (ell - q)) * 1 * ((zoom ell Q Y).card : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hclose hfactor) hYnn
      _ = ((zoom ell Q Y).card : ℝ) * 2 ^ (c * (ell - q)) := by ring
  rw [div_le_div_iff₀ hpow hXpos]
  exact hcleared

open Grassmann Boolean
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- A subspace carrying nonzero covering mass lies in the tuple's variable space. -/
theorem le_varSpace_of_coveringDist_ne_zero {β : ℝ} {U : Finset E}
    {Q : GrVertex q (Space ι)} (hQ : coveringDist inst β q U Q ≠ 0) :
    (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U := by
  by_contra hnot
  apply hQ
  rw [coveringDist, wexp, Finset.sum_eq_zero]
  intro p hp
  by_cases hw : restrictionWeight inst β U p = 0
  · simp [hw]
  · have hvalid := validRestriction_of_restrictionWeight_ne_zero hw
    have hcoord : coordSpace (restrVars inst U p) ≤ inst.varSpace U :=
      coordSpace_restrictVars_le hvalid
    have hQcoord : ¬(Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst U p) :=
      fun h => hnot (h.trans hcoord)
    rw [uniformCoordDist, ite_eq_right]
    · simp
    · intro hmem
      exact hQcoord (mem_zoom.1 hmem).2

open Grassmann Boolean
omit [Fintype (Space ι)] in
omit [Fintype E] in
open Classical in
/-- **Occurrence transferred to the restriction-fiber mixture.**  This is the first use of
conditional smoothness after the bound on `Pr[E₁ ∧ E₂ ∧ E₃]` in the paper's proof; it keeps the
occurring pair and every restriction fiber. -/
theorem occurrence_sub_le_restriction_fiber_average {β τ : ℝ} {U : Finset E}
    {Q : GrVertex q (Space ι)} {k c : ℕ} (hU : inst.Legit U) (hk : U.card = k)
    (hq : q ≤ ell) (hellk : ell ≤ k)
    (hQX : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hsmooth : Smooth inst β ell k U Q) (hQmass : coveringDist inst β q U Q ≠ 0)
    (FU : Assignment ell (Space ι)) (a : Pair (Space ι))
    (hQa : (Q : Submodule F2 (Space ι)) ≤ a.W) (haX : a.W ≤ inst.varSpace U)
    (hcodim : Module.finrank F2 a.W + c = Module.finrank F2 (inst.varSpace U))
    (hdim : ell ≤ Module.finrank F2 a.W)
    (hclose : (99 : ℝ) / 100 *
      (1 + (2 : ℝ) ^ (ell - q + 1) /
        2 ^ (Module.finrank F2 a.W - q + 1)) ^ c ≤ 1)
    (_hτ0 : 0 ≤ τ) (hocc : τ ≤ agrWith FU (Q : Submodule F2 (Space ι)) a) :
    τ * ((99 : ℝ) / 100 / 2 ^ (c * (ell - q))) -
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5))
      ≤ (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) (agreesWith FU a)) /
          coveringDist inst β q U Q := by
  have hratio := ratio_card_zoom_below_ge_99 hQa haX Q.2 hq hcodim hdim hclose
  have hXne : (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)).Nonempty :=
    zoom_nonempty hQX (by rw [Q.2]; exact hq) (hdim.trans (Submodule.finrank_mono haX))
  have hfactor := avgOn_agreesWith_eq_card_ratio_mul_agrWith
    FU a haX hXne
  have hbase : τ * ((99 : ℝ) / 100 / 2 ^ (c * (ell - q)))
      ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))
          (agreesWith FU a) := by
    rw [hfactor]
    have hmul := mul_le_mul hocc hratio (by positivity) (agrWith_nonneg FU _ a)
    nlinarith
  have htransfer := avgOn_sub_le_wexp_condDist_covering (inst := inst) Q hQX hq
    (hdim.trans (Submodule.finrank_mono haX)) hsmooth (agreesWith FU a) (fun L => by
      rw [abs_of_nonneg (agreesWith_nonneg FU a L)]
      exact agreesWith_le_one FU a L)
  rw [wexp_condDist_covering_eq (inst := inst) hU hk hq hellk hQmass] at htransfer
  linarith

open Classical in
/-- **The `0.8`-to-`0.3` averaging step of the soundness proof.**  If a nonnegative-density fiber
has mean at least `0.8 * τ * d`, while every bad fiber has mass at most `d * τ/2` and every good
fiber has mass at most `d`, then the good fibers have probability at least `0.3 * τ`. -/
theorem three_tenths_mul_le_wexp_indicator_of_scaled_mean {α : Type*} [DecidableEq α]
    {s : Finset α} {w f : α → ℝ} (hw : IsProbWeight s w) (P : α → Prop)
    [DecidablePred P] {τ d : ℝ} (hτ0 : 0 ≤ τ) (hd : 0 < d)
    (hcap : ∀ x ∈ s, w x ≠ 0 → f x ≤ d * if P x then 1 else τ / 2)
    (hmean : (4 : ℝ) / 5 * τ * d ≤ wexp s w f) :
    (3 : ℝ) / 10 * τ
      ≤ wexp s w fun x => if P x then (1 : ℝ) else 0 := by
  let event : α → ℝ := fun x => if P x then 1 else 0
  have hupper : wexp s w f ≤ wexp s w (fun x => d * (event x + τ / 2)) := by
    unfold wexp
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hwx : w x = 0
    · simp [hwx]
    · refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg x hx)
      refine (hcap x hx hwx).trans ?_
      by_cases hP : P x
      · simp only [event, hP, ite_eq_left]
        nlinarith [mul_nonneg hd.le (div_nonneg hτ0 (by norm_num : (0 : ℝ) ≤ 2))]
      · simp [event, hP]
  have hlinear : wexp s w (fun x => d * (event x + τ / 2))
      = d * (wexp s w event + τ / 2) := by
    rw [wexp, wexp]
    calc
      (∑ x ∈ s, w x * (d * (event x + τ / 2)))
          = d * ((∑ x ∈ s, w x * event x) + τ / 2 * ∑ x ∈ s, w x) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = d * ((∑ x ∈ s, w x * event x) + τ / 2) := by rw [hw.total, mul_one]
  rw [hlinear] at hupper
  change (3 : ℝ) / 10 * τ ≤ wexp s w event
  nlinarith

open Grassmann Boolean
open Classical in
/-- **The joint restriction threshold of the soundness proof.**  A pair occurring for player 1
stays `τ/2`-occurring after restriction on at least a `0.3τ` posterior share of restrictions,
provided the three error terms of the paper fit in the `0.99 - 0.8` margin. -/
theorem restriction_occurrence_event_of_occurs {β τ : ℝ} {U : Finset E}
    {Q : GrVertex q (Space ι)} {k c : ℕ} (h0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hU : inst.Legit U) (hk : U.card = k) (hqell : q < ell)
    (hellk : ell ≤ k) (hQX : (Q : Submodule F2 (Space ι)) ≤ inst.varSpace U)
    (hQH : (Q : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥)
    (hsmooth : Smooth inst β ell k U Q) (hQmass : coveringDist inst β q U Q ≠ 0)
    (FU : Assignment ell (Space ι)) (FV : Finset ι → Assignment ell (Space ι))
    (a : Pair (Space ι)) (hQa : (Q : Submodule F2 (Space ι)) ≤ a.W)
    (haX : a.W ≤ inst.varSpace U)
    (hcodim : Module.finrank F2 a.W + c = Module.finrank F2 (inst.varSpace U))
    (hdim : ell ≤ Module.finrank F2 a.W)
    (hclose : (99 : ℝ) / 100 *
      (1 + (2 : ℝ) ^ (ell - q + 1) /
        2 ^ (Module.finrank F2 a.W - q + 1)) ^ c ≤ 1)
    (hτ0 : 0 ≤ τ) (hocc : τ ≤ agrWith FU (Q : Submodule F2 (Space ι)) a)
    (hfold : ∀ p, restrictionWeight inst β U p ≠ 0 →
      ∀ L : GrVertex ell (Space ι),
        (L : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst U p) →
        (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥ →
        FV (restrVars inst U p) L = FU L)
    (herror :
      2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) +
          (2 : ℝ) ^ (ell + 1) / 2 ^ k + 2 ^ (3 * q + c + 2) * β
        ≤ (19 : ℝ) / 100 * τ * (1 / 2 ^ (c * (ell - q)))) :
    (3 : ℝ) / 10 * τ ≤
      (∑ p ∈ restrictionFinset inst U,
        restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
          (if Module.finrank F2
                (a.W ⊓ coordSpace (restrVars inst U p) : Submodule F2 (Space ι)) + c
                = (restrVars inst U p).card ∧
              τ / 2 ≤ agrWith (FV (restrVars inst U p)) (Q : Submodule F2 (Space ι))
                { W := a.W ⊓ coordSpace (restrVars inst U p)
                  g := resLE inf_le_left a.g }
            then (1 : ℝ) else 0)) / coveringDist inst β q U Q := by
  classical
  let R := restrictionFinset inst U
  let joint (p : ∀ e ∈ U, Option ι) :=
    restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q
  let mass := coveringDist inst β q U Q
  let w (p : ∀ e ∈ U, Option ι) := joint p / mass
  let d : ℝ := 1 / 2 ^ (c * (ell - q))
  let aV (p : ∀ e ∈ U, Option ι) : Pair (Space ι) :=
    { W := a.W ⊓ coordSpace (restrVars inst U p)
      g := resLE inf_le_left a.g }
  let A (p : ∀ e ∈ U, Option ι) :=
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
      (coordSpace (restrVars inst U p))) (agreesWith FU a)
  let B (p : ∀ e ∈ U, Option ι) :=
    Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
      (coordSpace (restrVars inst U p))) (agreesWith (FV (restrVars inst U p)) (aV p))
  let D (p : ∀ e ∈ U, Option ι) : Prop :=
    Module.finrank F2
      (a.W ⊓ coordSpace (restrVars inst U p) : Submodule F2 (Space ι)) + c
        = (restrVars inst U p).card
  let P (p : ∀ e ∈ U, Option ι) : Prop :=
    D p ∧ τ / 2 ≤ agrWith (FV (restrVars inst U p)) (Q : Submodule F2 (Space ι)) (aV p)
  let f (p : ∀ e ∈ U, Option ι) := if D p then B p else 0
  have hβ1 : β ≤ 1 := by linarith
  have hmass_nonneg : 0 ≤ mass := coveringDist_nonneg h0 hβ1 q U Q
  have hmass_pos : 0 < mass := lt_of_le_of_ne hmass_nonneg (Ne.symm hQmass)
  have hmass_sum : ∑ p ∈ R, joint p = mass := by
    simp [R, joint, mass, coveringDist, wexp, restrVars]
  have hw : IsProbWeight R w := by
    constructor
    · intro p _
      exact div_nonneg
        (mul_nonneg (restrictionWeight_nonneg h0 hβ1 U p)
          (uniformCoordDist_nonneg q (restrVars inst U p) Q)) hmass_nonneg
    · dsimp only [w]
      rw [← Finset.sum_div, hmass_sum, div_self hQmass]
  have hd : 0 < d := by positivity
  have hoccMean : τ * ((99 : ℝ) / 100 * d) -
      2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5))
        ≤ wexp R w A := by
    have hmain := occurrence_sub_le_restriction_fiber_average hU hk hqell.le hellk hQX
      hsmooth hQmass FU a hQa haX hcodim hdim hclose hτ0 hocc
    have hleft : τ * ((99 : ℝ) / 100 * d) =
        τ * ((99 : ℝ) / 100 / 2 ^ (c * (ell - q))) := by
      dsimp only [d]
      rw [one_div]
      ring
    have hright : wexp R w A =
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            Probability.avgOn (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))) (agreesWith FU a)) /
          coveringDist inst β q U Q := by
      rw [wexp, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by
        dsimp only [R, w, joint, mass, A]
        ring
    rw [hleft, hright]
    exact hmain
  have hsupport (p : ∀ e ∈ U, Option ι) (hpw : w p ≠ 0) :
      restrictionWeight inst β U p ≠ 0 ∧ uniformCoordDist q (restrVars inst U p) Q ≠ 0 := by
    have hj : joint p ≠ 0 := by
      intro hz
      apply hpw
      simp [w, hz]
    exact mul_ne_zero_iff.mp hj
  have hreplaceWeighted : ∀ p ∈ R, w p * (A p - (2 : ℝ) ^ (ell + 1) / 2 ^ k)
      ≤ w p * B p := by
    intro p _
    by_cases hpw : w p = 0
    · simp [hpw]
    · obtain ⟨hwp, hu⟩ := hsupport p hpw
      have hp := validRestriction_of_restrictionWeight_ne_zero hwp
      have hQmem : Q ∈ zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrVars inst U p)) := by
        by_contra hnot
        rw [uniformCoordDist, ite_eq_right hnot] at hu
        exact hu rfl
      have hQW := (mem_zoom.1 hQmem).2
      have hbase : A p - (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤ B p := by
        by_cases hellV : ell ≤ (restrVars inst U p).card
        · exact avgOn_agreesWith_restrict_inf_lower hU hk hp hQH hQW Q.2 hqell hellV
            FU (FV (restrVars inst U p)) a (hfold p hwp)
        · have hzcard : (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))).card = 0 := by
            by_contra hz
            obtain ⟨L, hL⟩ := Finset.card_ne_zero.mp hz
            have hrank := Submodule.finrank_mono (mem_zoom.1 hL).2
            rw [L.2, finrank_coordSpace] at hrank
            omega
          have hA0 : A p = 0 := by
            dsimp only [A]
            rw [Probability.avgOn, dite_eq_left hzcard]
          have hB0 : 0 ≤ B p := DKKMS.avgOn_nonneg fun L _ => agreesWith_nonneg _ _ L
          rw [hA0]
          exact le_trans (sub_nonpos.mpr (by positivity)) hB0
      exact mul_le_mul_of_nonneg_left hbase (hw.nonneg p (by simp [R]))
  have hreplaceMean : wexp R w A - (2 : ℝ) ^ (ell + 1) / 2 ^ k ≤ wexp R w B := by
    have hsum := Finset.sum_le_sum hreplaceWeighted
    rw [wexp, wexp]
    rw [show (∑ p ∈ R, w p * (A p - (2 : ℝ) ^ (ell + 1) / 2 ^ k))
        = (∑ p ∈ R, w p * A p) - (2 : ℝ) ^ (ell + 1) / 2 ^ k by
      calc
        _ = (∑ p ∈ R, w p * A p) -
              (∑ p ∈ R, w p) * ((2 : ℝ) ^ (ell + 1) / 2 ^ k) := by
            calc
              _ = ∑ p ∈ R, (w p * A p -
                    w p * ((2 : ℝ) ^ (ell + 1) / 2 ^ k)) :=
                Finset.sum_congr rfl fun p _ => by ring
              _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = _ := by rw [hw.total, one_mul]] at hsum
    exact hsum
  have hBMean : τ * ((99 : ℝ) / 100 * d) -
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) -
        (2 : ℝ) ^ (ell + 1) / 2 ^ k
      ≤ wexp R w B := by linarith
  have hdimProb : 1 - 2 ^ (3 * q + c + 2) * β
      ≤ wexp R w fun p => if D p then (1 : ℝ) else 0 := by
    have haux := lem_aux_conditional h0 hβ hU (by omega) Q c a.W haX hcodim
    have haux' := (le_div_iff₀ hmass_pos).2 haux
    have heq : wexp R w (fun p => if D p then (1 : ℝ) else 0) =
        (∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p * uniformCoordDist q (restrVars inst U p) Q *
            (if Module.finrank F2
                (a.W ⊓ coordSpace (restrVars inst U p) : Submodule F2 (Space ι)) + c
                  = (restrVars inst U p).card then (1 : ℝ) else 0)) / mass := by
      rw [wexp, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by
        dsimp only [R, w, joint, mass, D]
        split <;> ring
    rw [heq]
    exact haux'
  have hB0 (p : ∀ e ∈ U, Option ι) : 0 ≤ B p :=
    DKKMS.avgOn_nonneg fun L _ => agreesWith_nonneg _ _ L
  have hB1 (p : ∀ e ∈ U, Option ι) : B p ≤ 1 :=
    Soundness.avgOn_le_one fun L _ => agreesWith_le_one _ _ L
  have hintersect : wexp R w B - 2 ^ (3 * q + c + 2) * β ≤ wexp R w f := by
    have hpoint : ∀ p ∈ R,
        B p + (if D p then (1 : ℝ) else 0) - 1 ≤ f p := by
      intro p _
      by_cases hp : D p <;> simp [f, hp, hB1 p]
    have hmono := hw.wexp_le_wexp hpoint
    have hlinear : wexp R w (fun p => B p + (if D p then (1 : ℝ) else 0) - 1)
        = wexp R w B + wexp R w (fun p => if D p then (1 : ℝ) else 0) - 1 := by
      rw [wexp, wexp, wexp]
      rw [show (∑ p ∈ R, w p * (B p + (if D p then (1 : ℝ) else 0) - 1))
          = (∑ p ∈ R, w p * B p) +
              (∑ p ∈ R, w p * (if D p then (1 : ℝ) else 0)) - ∑ p ∈ R, w p by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring]
      rw [hw.total]
    rw [hlinear] at hmono
    linarith
  have hfMean : (4 : ℝ) / 5 * τ * d ≤ wexp R w f := by
    have hjointMean : τ * ((99 : ℝ) / 100 * d) -
          2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) -
          (2 : ℝ) ^ (ell + 1) / 2 ^ k - 2 ^ (3 * q + c + 2) * β
        ≤ wexp R w f := by
      exact le_trans (by linarith [hBMean]) hintersect
    nlinarith [herror]
  have hcap : ∀ p ∈ R, w p ≠ 0 → f p ≤ d * if P p then 1 else τ / 2 := by
    intro p _ hpw
    obtain ⟨_, hu⟩ := hsupport p hpw
    by_cases hD : D p
    · have hQmem : Q ∈ zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrVars inst U p)) := by
        by_contra hnot
        rw [uniformCoordDist, ite_eq_right hnot] at hu
        exact hu rfl
      have hQW : (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst U p) :=
        (mem_zoom.1 hQmem).2
      have hQaV : (Q : Submodule F2 (Space ι)) ≤ (aV p).W := le_inf hQa hQW
      have hcodimV : Module.finrank F2 (aV p).W + c =
          Module.finrank F2 (coordSpace (restrVars inst U p)) := by
        simpa [aV, D, finrank_coordSpace] using hD
      by_cases hellV : ell ≤ (restrVars inst U p).card
      · have hZne : (zoom ell (Q : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))).Nonempty :=
          zoom_nonempty hQW (by rw [Q.2]; omega) (by rw [finrank_coordSpace]; exact hellV)
        have hfactor := avgOn_agreesWith_eq_card_ratio_mul_agrWith
          (FV (restrVars inst U p)) (aV p) inf_le_right hZne
        have hcount := pow_mul_card_zoom_below_le hQaV inf_le_right Q.2 hqell.le hcodimV
        have hZpos : (0 : ℝ) < ((zoom ell (Q : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 hZne
        have hratio' : ((zoom ell (Q : Submodule F2 (Space ι)) (aV p).W).card : ℝ) /
            (zoom ell (Q : Submodule F2 (Space ι))
              (coordSpace (restrVars inst U p))).card ≤ d := by
          rw [div_le_iff₀ hZpos]
          dsimp only [d]
          rw [one_div, inv_mul_eq_div,
            le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (c * (ell - q)))]
          have hcountR : ((2 ^ (c * (ell - q)) : ℕ) : ℝ) *
              ((zoom ell (Q : Submodule F2 (Space ι)) (aV p).W).card : ℝ) ≤
                ((zoom ell (Q : Submodule F2 (Space ι))
                  (coordSpace (restrVars inst U p))).card : ℝ) := by
            exact_mod_cast hcount
          simpa [mul_comm] using hcountR
        dsimp only [f]
        rw [ite_eq_left hD]
        dsimp only [B]
        rw [hfactor]
        by_cases hP : P p
        · rw [ite_eq_left hP]
          calc
            _ ≤ ((zoom ell (Q : Submodule F2 (Space ι)) (aV p).W).card : ℝ) /
                (zoom ell (Q : Submodule F2 (Space ι))
                  (coordSpace (restrVars inst U p))).card * 1 :=
              mul_le_mul_of_nonneg_left (agrWith_le_one _ _ _) (by positivity)
            _ ≤ d * 1 := mul_le_mul_of_nonneg_right hratio' (by norm_num)
        · rw [ite_eq_right hP]
          have hlt : agrWith (FV (restrVars inst U p)) (Q : Submodule F2 (Space ι)) (aV p)
              < τ / 2 := by
            exact lt_of_not_ge (fun h => hP ⟨hD, h⟩)
          exact mul_le_mul hratio' hlt.le (agrWith_nonneg _ _ _) hd.le
      · have hzcard : (zoom ell (Q : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))).card = 0 := by
          by_contra hz
          obtain ⟨L, hL⟩ := Finset.card_ne_zero.mp hz
          have hrank := Submodule.finrank_mono (mem_zoom.1 hL).2
          rw [L.2, finrank_coordSpace] at hrank
          omega
        have hBzero : B p = 0 := by
          dsimp only [B]
          rw [Probability.avgOn, dite_eq_left hzcard]
        dsimp only [f]
        rw [ite_eq_left hD, hBzero]
        positivity
    · dsimp only [f]
      rw [ite_eq_right hD]
      positivity
  have hthreshold := three_tenths_mul_le_wexp_indicator_of_scaled_mean hw P hτ0 hd hcap hfMean
  change (3 : ℝ) / 10 * τ ≤ _
  rw [wexp] at hthreshold
  rw [Finset.sum_div]
  refine hthreshold.trans_eq ?_
  exact Finset.sum_congr rfl fun p _ => by
    dsimp only [R, w, joint, mass, P, D, aV]
    split <;> simp_all

/-- **The good event of step 5.**  The four facts about a question triple `(U,V,Q)` that make the
randomized players win with probability at least `2^{-r}/N`. -/
def GoodEvent (inst : ThreeLin ι E) {q N : ℕ} (r : ℕ)
    (pair1 : Finset E → GrVertex q (Space ι) → Pair (Space ι))
    (enum : Finset ι → GrVertex q (Space ι) → Fin N → Pair (Space ι))
    (U : Finset E) (V : Finset ι) (Q : GrVertex q (Space ι)) : Prop :=
  inst.Legit U ∧
  (∃ hH : (inst.sideCondition U).H ≤ (pair1 U Q).W,
      (inst.sideCondition U).Respects hH (pair1 U Q).g) ∧
  Module.finrank F2 (coordSpace (ι := ι) V)
      ≤ Module.finrank F2 ((pair1 U Q).W ⊓ coordSpace V : Submodule F2 (Space ι)) + r ∧
  ∃ j : Fin N, ∃ hle : (pair1 U Q).W ⊓ coordSpace V ≤ (enum V Q j).W,
    resLE hle (enum V Q j).g
      = resLE (inf_le_left : (pair1 U Q).W ⊓ coordSpace V ≤ (pair1 U Q).W) (pair1 U Q).g

open Grassmann Boolean
open Classical in
/-- **The good event has positive mass**: the analytic core of step 5 of the soundness proof.
There are `q, r, ℓ₀` and, for every `ℓ ≥ ℓ₀`, a list bound `N > 0`, a mass `ε₀ > 0` and an
allowance `θ > 0` such that for all large `k` and all `β` with `2^ℓ β ≤ 1/8` and
`√β k^{1/4} ≤ θ`: given tables `A` that are `(H_U, h_U)`-invariant, tables `F_V` agreeing with
`A U` on every `ell`-space `L ≤ X_V` with `L ∩ H_U = 0` (for every restriction `V` of nonzero
weight), and the event `E₁` on a `δ/2` fraction of tuples, there are player-1 pairs `pair1` and
enumerations `enum` of player 2's lists for which `GoodEvent` has mass at least `ε₀` in the outer
game.

Unwinding §5.2, what has to be produced is:

* `pair1 U Q`: a member of `M_Q^τ(F_U)` of codimension `i ≤ r`, transported from the window
  `↥X_U` to the ambient space.  It exists on `E₁ ∧ E₃` (`event_three`, whose event is
  `QListNonemptyAmb`), and it respects `(H_U,h_U)` by `maximal_respects_sideCondition`.  That
  lemma requires four hypotheses beyond the paper's: the genericity clause `Q ⊓ H_U = ⊥` (so the
  analysis discards the `Q` that fail it, at a cost of a `2^{q + k - 3k}` fraction), the
  dimension bound `dim H_U + 2ℓ ≤ n`, the codimension bound `codim W ≤ r`, and `τ_r ≤ 1`.
* `enum V Q`: an enumeration by `Fin N` of the window-relative list `M_Q^η(F_V|_{X_V})`, pushed
  back to the ambient space.  Its size is at most `N = 2^q 2^{8r²ℓ} η_r^{-exp r}` by the first
  main lemma of §3.5.  The list must be taken in the window: the restricted pair has codimension
  at most `r` in `X_V`, not in the ambient coordinate space.
* the mass bound itself, which is the paper's chain: `Pr[E₁∧E₂∧E₃] ≥ δα(ℓ)/4`
  (`event_two_and_three` and `avgOn_event_one_two_three`, for events not reading `V`); then, for
  a fixed `(U,Q)` on that event, the conditional covering lemma, the auxiliary lemma and an
  averaging argument give that with probability `≥ 0.3τ_i` over `V` the pair
  `(f|_{W∩X_V}, W∩X_V)` `η`-occurs with respect to `Q` in `F_V`, and then `exists_qList_extends`
  produces the member of `M_Q^η(F_V)` that `j` indexes.

The transfer of `Pr_{Q ⊆ L ⊆ W}[F_U[L] = f|_L] ≥ τ_i` from the uniform window to the
distribution induced by a random `V` uses the conditional covering lemma
(`UniqueGames.DKKMS.Reduction.Covering`), followed by the averaging over `V` that turns
`0.8τ_i 2^{-i(ℓ-q)}` into "a `0.3τ_i` fraction of `V` are good".  On valid `ell`-spaces the
identity `F_U[L] = F_V[L]` is the folded-window evaluation hypothesis; the remaining
`ell`-spaces are bounded by `card_zoom_bad_mul_pow_le`.

`ε₀` and `N` are chosen before `k` and depend only on `δ` and `ℓ` (through `τ`, `η`, `α(ℓ)` and
the constants of the first main lemma of §3.5), which is what makes the final contradiction in
`lem_s` work. -/
theorem lemS_goodEvent (δ : ℝ) (hδ : 0 < δ) :
    ∃ q r ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ N : ℕ, 0 < N ∧ ∃ ε₀ θ : ℝ, 0 < ε₀ ∧ 0 < θ ∧
      ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ β : ℝ,
      0 < β → β ≤ 1 → (2 : ℝ) ^ ell * β ≤ 1 / 8 →
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
      ∀ I : BundledThreeLin, (legitTuples I.inst k).Nonempty →
        ∀ (A : Finset (Fin I.m) → ∀ L : GrVertex ell (Space (Fin I.n)), VertexFun L)
          (FV : Finset (Fin I.n) → Assignment ell (Space (Fin I.n))),
          (∀ U ∈ legitTuples I.inst k, ∀ p,
            restrictionWeight I.inst β U p ≠ 0 →
            ∀ L : GrVertex ell (Space (Fin I.n)),
              (L : Submodule F2 (Space (Fin I.n))) ≤ coordSpace (restrVars I.inst U p) →
              (L : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥ →
              FV (restrVars I.inst U p) L = A U L) →
          (∀ U ∈ legitTuples I.inst k, IsInvariant (A U) (I.inst.sideCondition U)) →
          δ / 2 * ((legitTuples I.inst k).card : ℝ)
            ≤ (((legitTuples I.inst k).filter fun U =>
                δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (I.inst.varSpace U)).card : ℝ) →
          ∃ (pair1 : Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) → Pair (Space (Fin I.n)))
            (enum : Finset (Fin I.n) → GrVertex q (Space (Fin I.n)) → Fin N →
              Pair (Space (Fin I.n))),
            ε₀ ≤ outerExp I.inst β q k fun U V Q =>
              if GoodEvent I.inst r pair1 enum U V Q then (1 : ℝ) else 0 := by
  have hδlist : 0 < δ ^ 2 / 8 := by positivity
  obtain ⟨q, r, C, hC, hC1, α, hα, eτ, ℓτ, hτmain⟩ :=
    qList_nonempty_and_small (δ ^ 2 / 8) hδlist
  obtain ⟨eη, ℓη, hηmain⟩ := card_qList_le q r (C / 2) (by positivity) (by linarith)
  obtain ⟨ℓside, hsidemain⟩ :=
    Soundness.maximal_windowPairPush_respects_sideCondition q r C hC hC1
  refine ⟨q, r, max ℓτ (max ℓη (max ℓside (q + 2))), ?_⟩
  intro ell hell
  have hellτ : ℓτ ≤ ell := le_trans (le_max_left _ _) hell
  have hellη : ℓη ≤ ell :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hell)
  have hellside : ℓside ≤ ell :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hell))
  have hqell : q ≤ ell - 1 := by
    have : q + 2 ≤ ell :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hell))
    omega
  have hell1 : 1 ≤ ell := by omega
  obtain ⟨nτ, hnτ⟩ := hτmain ell hellτ
  obtain ⟨nη, hnη⟩ := hηmain ell hellη
  obtain ⟨nside, hnside⟩ := hsidemain ell hellside
  let τ : ℕ → ℝ := fun i => tauSeq C (r - i)
  let η : ℕ → ℝ := fun i => tauSeq (C / 2) (r - i)
  have hτr : τ r = C := by simp [τ]
  have hηr : η r = C / 2 := by simp [η]
  have hτrec : ∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12 := by
    intro i hi
    dsimp only [τ]
    rw [show r - i = (r - (i + 1)) + 1 by omega, tauSeq_succ]
  have hηrec : ∀ i < r, η i = 10 ^ (-9 : ℤ) * η (i + 1) ^ 12 := by
    intro i hi
    dsimp only [η]
    rw [show r - i = (r - (i + 1)) + 1 by omega, tauSeq_succ]
  let τmin := tauSeq C r
  have hτmin : 0 < τmin := tauSeq_pos hC r
  obtain ⟨θ, hθ, knum, hnum⟩ :=
    exists_goodEvent_numeric_regime (hα ell).1 hτmin q r ell
  let B : ℝ := 2 ^ q * 2 ^ (8 * r ^ 2 * ell) / (C / 2) ^ eη r
  let N := Nat.ceil B
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  have hN : 0 < N := Nat.ceil_pos.2 hB
  let ε₀ : ℝ := α ell / 4 * (δ / 2) * ((3 : ℝ) / 10 * τmin)
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    exact mul_pos (mul_pos (div_pos (hα ell).1 (by norm_num)) (div_pos hδ (by norm_num)))
      (mul_pos (by norm_num) hτmin)
  refine ⟨N, hN, ε₀, θ, hε₀, hθ,
    max knum (max ell (max nτ (max nη nside))), ?_⟩
  intro k hk β hβ0 hβ1 hβsmall hscale I hne A FV hfold hinv hE1
  have hknum : knum ≤ k := le_trans (le_max_left _ _) hk
  have hellk : ell ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hnτk : nτ ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hk))
  have hnηk : nη ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hnsidek : nside ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hnum' := hnum k hknum β hβ0.le hβ1 hscale
  obtain ⟨U₀, hU₀⟩ := hne
  have hlegit₀ := I.inst.legit_of_mem_legitTuples hU₀
  have hcard₀ := I.inst.card_of_mem_legitTuples hU₀
  have hnI : 3 * k ≤ I.n := by
    have hmono := Submodule.finrank_le (I.inst.varSpace U₀)
    rw [I.inst.finrank_varSpace hlegit₀, hcard₀, Module.finrank_fin_fun] at hmono
    exact hmono
  have hqk : q ≤ k := by omega
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (le_trans hqell (Nat.sub_le _ _))) hβ0.le).trans hβsmall
  have hβthird : β ≤ 1 / 3 := by
    have hpow : (1 : ℝ) ≤ 2 ^ ell := one_le_pow₀ (by norm_num)
    have : β ≤ 1 / 8 := by
      exact (le_trans (by nlinarith : β ≤ (2 : ℝ) ^ ell * β) hβsmall)
    linarith
  have h3 : ∀ U ∈ legitTuples I.inst k,
      δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (I.inst.varSpace U) →
      α ell - 2 * (β * Real.sqrt k * 2 ^ (q + 4)) ≤
        wexp Finset.univ (coveringDist I.inst β q U) fun Q =>
          if Soundness.QListNonemptyAmb (r := r) (A U) (I.inst.varSpace U) τ Q
            then (1 : ℝ) else 0 := by
    intro U hU hagr
    let FU : Assignment ell (Space (Fin I.n)) := fun L => A U L
    have hagrFU : δ ^ 2 / 8 ≤ Soundness.agrOn FU (I.inst.varSpace U) := by
      simpa only [FU] using hagr
    have hlegit := I.inst.legit_of_mem_legitTuples hU
    have hcard := I.inst.card_of_mem_legitTuples hU
    have hdim : Module.finrank F2 ↥(I.inst.varSpace U) = 3 * k := by
      rw [I.inst.finrank_varSpace hlegit, hcard]
    have hnτ3k : nτ ≤ 3 * k := hnτk.trans (by omega)
    refine wexp_coveringDist_ge_of_avgOn hβ0.le hU hqk hβq _ ?_
    have hwin := (hnτ (3 * k) hnτ3k ↥(I.inst.varSpace U) hdim
      τ hτr hτrec (windowRestrict FU (I.inst.varSpace U))).1 (by
        rw [Soundness.agr_windowRestrict]
        exact hagrFU)
    have hamb := hwin.trans_eq
      (Soundness.avg_window_eq_avgOn_zoom (r := r) FU (I.inst.varSpace U) τ)
    simpa only [FU] using hamb
  have houterMass : α ell / 4 * (δ / 2) ≤
      Probability.avgOn (legitTuples I.inst k) fun U =>
        wexp Finset.univ (coveringDist I.inst β q U) fun Q =>
          if Smooth I.inst β ell k U Q ∧
              Soundness.QListNonemptyAmb (r := r) (A U) (I.inst.varSpace U) τ Q ∧
              (Q : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥
            then (1 : ℝ) else 0 := by
    have hmain := avgOn_event_one_two_three_generic (⟨U₀, hU₀⟩) hβ0.le hβ1 hqell
      hell1 hellk hβsmall A τ hE1 h3
      ((div_nonneg (hα ell).1.le (by norm_num)).trans hnum'.1)
    exact (mul_le_mul_of_nonneg_right hnum'.1 (by positivity : 0 ≤ δ / 2)).trans hmain
  let basePair : Pair (Space (Fin I.n)) := ⟨⊥, 0⟩
  let pair1 : Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) → Pair (Space (Fin I.n)) :=
    fun U Q => if hlist : Soundness.QListNonemptyAmb (r := r) (A U)
        (I.inst.varSpace U) τ Q then
      Soundness.windowPairPush (I.inst.varSpace U) hlist.choose
    else basePair
  let enum : Finset (Fin I.n) → GrVertex q (Space (Fin I.n)) → Fin N →
      Pair (Space (Fin I.n)) := fun V Q =>
    if hQX : (Q : Submodule F2 (Space (Fin I.n))) ≤ coordSpace V then
      let QX : GrVertex q ↥(coordSpace V) :=
        windowPull (coordSpace V) ⟨Q, bot_le, hQX⟩
      let S : Set (Pair ↥(coordSpace V)) := {p |
        p ∈ QList (windowRestrict (FV V) (coordSpace V)) η
          (QX : Submodule F2 ↥(coordSpace V)) ∧ submoduleCodim p.W ≤ r}
      if hdim : nη ≤ V.card then
        have hbound := hnη V.card hdim ↥(coordSpace V) (by rw [finrank_coordSpace])
          η hηr hηrec (windowRestrict (FV V) (coordSpace V)) QX
        have hcard : Nat.card S ≤ N := by
          have hboundN : (Nat.card S : ℝ) ≤ N := hbound.trans (Nat.le_ceil B)
          exact_mod_cast hboundN
        if hS : S.Nonempty then
          fun j => Soundness.windowPairPush (coordSpace V)
            ((exists_fin_family_of_card_le hS hcard).choose j)
        else fun _ => basePair
      else fun _ => basePair
    else fun _ => basePair
  refine ⟨pair1, enum, ?_⟩
  have hconditional (U : Finset (Fin I.m)) (hU : U ∈ legitTuples I.inst k)
      (Q : GrVertex q (Space (Fin I.n)))
      (hQmass : coveringDist I.inst β q U Q ≠ 0)
      (hsmooth : Smooth I.inst β ell k U Q)
      (hlist : Soundness.QListNonemptyAmb (r := r) (A U)
        (I.inst.varSpace U) τ Q)
      (hQH : (Q : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥) :
      (3 : ℝ) / 10 * τmin ≤
        (∑ p ∈ restrictionFinset I.inst U,
          restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
            (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
              then (1 : ℝ) else 0)) /
          coveringDist I.inst β q U Q := by
    have hlegit := I.inst.legit_of_mem_legitTuples hU
    have hcard := I.inst.card_of_mem_legitTuples hU
    have hdimX : Module.finrank F2 (I.inst.varSpace U) = 3 * k := by
      rw [I.inst.finrank_varSpace hlegit, hcard]
    let pw : Pair ↥(I.inst.varSpace U) := hlist.choose
    have hpwMem : pw ∈ QList (windowRestrict (A U) (I.inst.varSpace U)) τ
        (Submodule.comap (I.inst.varSpace U).subtype
          (Q : Submodule F2 (Space (Fin I.n)))) := hlist.choose_spec.1
    have hpwCodim : submoduleCodim pw.W ≤ r := hlist.choose_spec.2
    let c := submoduleCodim pw.W
    let a : Pair (Space (Fin I.n)) := Soundness.windowPairPush (I.inst.varSpace U) pw
    have hqell' : q < ell := by omega
    have hc : c ≤ r := hpwCodim
    have hQX : (Q : Submodule F2 (Space (Fin I.n))) ≤ I.inst.varSpace U :=
      le_varSpace_of_coveringDist_ne_zero hQmass
    have hoccWindow : OccursQ (windowRestrict (A U) (I.inst.varSpace U)) τ
        (Submodule.comap (I.inst.varSpace U).subtype
          (Q : Submodule F2 (Space (Fin I.n)))) pw := hpwMem.1
    have hτcpos : 0 < τ c := by
      simpa only [τ, c] using tauSeq_pos hC (r - c)
    have hQa : (Q : Submodule F2 (Space (Fin I.n))) ≤ a.W := by
      exact Soundness.le_windowPairPush_of_occurs (A U) Q hQX τ pw hτcpos hoccWindow
    have haX : a.W ≤ I.inst.varSpace U := by
      exact Soundness.windowPairPush_le (I.inst.varSpace U) pw
    have hcodim : Module.finrank F2 a.W + c =
        Module.finrank F2 (I.inst.varSpace U) := by
      simpa only [a, c] using
        Soundness.finrank_windowPairPush_add_codim (I.inst.varSpace U) pw
    have hdim : ell ≤ Module.finrank F2 a.W := by
      omega
    have hclose : (99 : ℝ) / 100 *
        (1 + (2 : ℝ) ^ (ell - q + 1) /
          2 ^ (Module.finrank F2 a.W - q + 1)) ^ c ≤ 1 := by
      apply restriction_ratio_close hqell'.le hc
      omega
    have hτminτc : τmin ≤ τ c := by
      simpa only [τmin, τ, c] using
        tauSeq_antitone hC hC1 (Nat.sub_le r c)
    have hocc : τ c ≤ agrWith (A U) (Q : Submodule F2 (Space (Fin I.n))) a := by
      exact Soundness.threshold_le_agrWith_windowPairPush_of_occurs
        (A U) Q hQX τ pw hoccWindow
    have herror :
        2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)) +
            (2 : ℝ) ^ (ell + 1) / 2 ^ k + 2 ^ (3 * q + c + 2) * β
          ≤ (19 : ℝ) / 100 * τ c * (1 / 2 ^ (c * (ell - q))) := by
      exact restriction_error_budget hβ0.le hβ1 (by omega) hc hτmin hτminτc hscale
        hnum'.2.2.1 hnum'.2.2.2.1 hnum'.2.2.2.2
    have hrestriction := restriction_occurrence_event_of_occurs
      hβ0.le hβthird hlegit hcard hqell' hellk hQX hQH hsmooth hQmass
      (A U) FV a hQa haX hcodim hdim hclose hτcpos.le hocc
      (fun p hp L hLX hLH => hfold U hU p hp L hLX hLH) herror
    have hrestrictionMin : (3 : ℝ) / 10 * τmin ≤
        (∑ p ∈ restrictionFinset I.inst U,
          restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
            (if Module.finrank F2
                  (a.W ⊓ coordSpace (restrVars I.inst U p) :
                    Submodule F2 (Space (Fin I.n))) + c = (restrVars I.inst U p).card ∧
                τ c / 2 ≤ agrWith (FV (restrVars I.inst U p))
                  (Q : Submodule F2 (Space (Fin I.n)))
                  { W := a.W ⊓ coordSpace (restrVars I.inst U p)
                    g := resLE inf_le_left a.g }
              then (1 : ℝ) else 0)) /
          coveringDist I.inst β q U Q := by
      exact (mul_le_mul_of_nonneg_left hτminτc (by norm_num)).trans hrestriction
    have hgood (p : ∀ e ∈ U, Option (Fin I.n))
        (hpw : restrictionWeight I.inst β U p ≠ 0)
        (hu : uniformCoordDist q (restrVars I.inst U p) Q ≠ 0)
        (hP : Module.finrank F2
              (a.W ⊓ coordSpace (restrVars I.inst U p) :
                Submodule F2 (Space (Fin I.n))) + c = (restrVars I.inst U p).card ∧
            τ c / 2 ≤ agrWith (FV (restrVars I.inst U p))
              (Q : Submodule F2 (Space (Fin I.n)))
              { W := a.W ⊓ coordSpace (restrVars I.inst U p)
                g := resLE inf_le_left a.g }) :
        GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q := by
      let V := restrVars I.inst U p
      let X := coordSpace V
      let aV : Pair (Space (Fin I.n)) :=
        { W := a.W ⊓ X
          g := resLE inf_le_left a.g }
      have hvalid := validRestriction_of_restrictionWeight_ne_zero hpw
      have hQmem : Q ∈ zoom q (⊥ : Submodule F2 (Space (Fin I.n))) X := by
        by_contra hnot
        rw [uniformCoordDist, ite_eq_right hnot] at hu
        exact hu rfl
      have hQXV : (Q : Submodule F2 (Space (Fin I.n))) ≤ X := (mem_zoom.1 hQmem).2
      have hdimV : nη ≤ V.card := by
        have hkV : k ≤ V.card := by
          simpa only [V, restrVars, hcard] using le_card_restrictVars hlegit hvalid
        exact hnηk.trans hkV
      have haVX : aV.W ≤ X := inf_le_right
      let pV : Pair ↥X := Soundness.windowPairPull X aV haVX
      have hpVcodim : submoduleCodim pV.W = c := by
        have hpull := Soundness.finrank_add_submoduleCodim_windowPairPull X aV haVX
        have hpull' : Module.finrank F2 aV.W + submoduleCodim pV.W =
            Module.finrank F2 X := by
          simpa only [pV] using hpull
        have hdimEq : Module.finrank F2 aV.W + c = Module.finrank F2 X := by
          simpa only [aV, X, V, finrank_coordSpace] using hP.1
        omega
      have hητ : η c ≤ τ c / 2 := by
        simpa only [η, τ, c] using tauSeq_half_le hC (r - c)
      have hagrPull : agrWith (windowRestrict (FV V) X)
          (Submodule.comap X.subtype (Q : Submodule F2 (Space (Fin I.n)))) pV =
          agrWith (FV V) (Q : Submodule F2 (Space (Fin I.n))) aV := by
        exact Soundness.agrWith_windowPairPull (FV V) Q hQXV aV haVX
      have hpVOccurs : OccursQ (windowRestrict (FV V) X) η
          (Submodule.comap X.subtype (Q : Submodule F2 (Space (Fin I.n)))) pV := by
        rw [OccursQ, hpVcodim, hagrPull]
        exact hητ.trans (by simpa only [V, aV, X] using hP.2)
      obtain ⟨p₁, hp₁List, hp₁Codim, hp₁Ext⟩ :=
        exists_qList_extends (windowRestrict (FV V) X) η
          (Submodule.comap X.subtype (Q : Submodule F2 (Space (Fin I.n))))
          pV hpVOccurs (hpVcodim.le.trans hc)
      let QX : GrVertex q ↥X := windowPull X ⟨Q, bot_le, hQXV⟩
      let S : Set (Pair ↥X) := {p |
        p ∈ QList (windowRestrict (FV V) X) η (QX : Submodule F2 ↥X) ∧
          submoduleCodim p.W ≤ r}
      have hQXcoe : (QX : Submodule F2 ↥X) =
          Submodule.comap X.subtype (Q : Submodule F2 (Space (Fin I.n))) := rfl
      have hp₁S : p₁ ∈ S := by
        change p₁ ∈ QList (windowRestrict (FV V) X) η
            (QX : Submodule F2 ↥X) ∧ submoduleCodim p₁.W ≤ r
        rw [hQXcoe]
        exact ⟨hp₁List, hp₁Codim⟩
      have hS : S.Nonempty := ⟨p₁, hp₁S⟩
      have hbound := hnη V.card hdimV ↥X (by dsimp only [X]; rw [finrank_coordSpace])
        η hηr hηrec (windowRestrict (FV V) X) QX
      have hcardS : Nat.card S ≤ N := by
        have hboundN : (Nat.card S : ℝ) ≤ N := hbound.trans (Nat.le_ceil B)
        exact_mod_cast hboundN
      obtain ⟨j, hj⟩ := (exists_fin_family_of_card_le hS hcardS).choose_spec.2 p₁ hp₁S
      have henum : enum V Q j = Soundness.windowPairPush X p₁ := by
        simp only [enum, V, X]
        rw [dite_eq_left hQXV]
        rw [dite_eq_left hdimV, dite_eq_left hS]
        congr 1
      have hpair1 : pair1 U Q = a := by
        simp only [pair1, a, pw]
        rw [dite_eq_left hlist]
      have hsideDim : Module.finrank F2 (I.inst.sideCondition U).H + 2 * ell ≤ 3 * k := by
        rw [I.inst.sideCondition_H, I.inst.finrank_eqSpace hlegit, hcard]
        omega
      obtain ⟨hsideLe, hsideResp⟩ := hnside (3 * k) (hnsidek.trans (by omega))
        (Space (Fin I.n)) (I.inst.varSpace U) hdimX τ hτr hτrec (A U)
        (I.inst.sideCondition U) (by simpa using I.inst.eqSpace_le_varSpace U)
        (hinv U hU) hsideDim (Q : Submodule F2 (Space (Fin I.n))) Q.2 hQX hQH
        pw hpwMem hpwCodim
      have hdimension : Module.finrank F2 X ≤
          Module.finrank F2 (a.W ⊓ X : Submodule F2 (Space (Fin I.n))) + r := by
        dsimp only [X]
        rw [finrank_coordSpace]
        dsimp only [V]
        omega
      have hextAmbient : Extends aV (Soundness.windowPairPush X p₁) :=
        Soundness.Extends.windowPairPush haVX hp₁Ext
      let restrictToX : Pair (Space (Fin I.n)) → Pair (Space (Fin I.n)) := fun b =>
        { W := b.W ⊓ X
          g := resLE inf_le_left b.g }
      have hrestricted : restrictToX (pair1 U Q) = restrictToX a :=
        congrArg restrictToX hpair1
      have hextRestricted : Extends (restrictToX (pair1 U Q))
          (Soundness.windowPairPush X p₁) := by
        rw [hrestricted]
        simpa only [restrictToX, aV] using hextAmbient
      have hextPair1 : Extends
          { W := (pair1 U Q).W ⊓ coordSpace V
            g := resLE inf_le_left (pair1 U Q).g }
          (Soundness.windowPairPush X p₁) := by
        simpa only [restrictToX, X] using hextRestricted
      obtain ⟨hle, hres⟩ := hextPair1
      refine ⟨hlegit, ?_, ?_, ?_⟩
      · rw [hpair1]
        exact ⟨hsideLe, hsideResp⟩
      · rw [hpair1]
        simpa only [V, X] using hdimension
      · refine ⟨j, ?_⟩
        rw [henum]
        exact ⟨hle, hres⟩
    refine hrestrictionMin.trans ?_
    apply div_le_div_of_nonneg_right
    · exact Finset.sum_le_sum fun p _ => by
        by_cases hpw : restrictionWeight I.inst β U p = 0
        · simp [hpw]
        by_cases hu : uniformCoordDist q (restrVars I.inst U p) Q = 0
        · simp [hu]
        by_cases hP : Module.finrank F2
              (a.W ⊓ coordSpace (restrVars I.inst U p) :
                Submodule F2 (Space (Fin I.n))) + c = (restrVars I.inst U p).card ∧
            τ c / 2 ≤ agrWith (FV (restrVars I.inst U p))
              (Q : Submodule F2 (Space (Fin I.n)))
              { W := a.W ⊓ coordSpace (restrVars I.inst U p)
                g := resLE inf_le_left a.g }
        · have hg := hgood p hpw hu hP
          simp [hP, hg]
        · rw [ite_eq_right hP]
          have hw0 := restrictionWeight_nonneg (inst := I.inst) hβ0.le hβ1 U p
          have hu0 := uniformCoordDist_nonneg q (restrVars I.inst U p) Q
          have hi : 0 ≤ if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
              then (1 : ℝ) else 0 := by split <;> norm_num
          simpa only [mul_zero] using mul_nonneg (mul_nonneg hw0 hu0) hi
    · exact coveringDist_nonneg (inst := I.inst) hβ0.le hβ1 q U Q
  let d : ℝ := (3 : ℝ) / 10 * τmin
  let O : Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) → ℝ := fun U Q =>
    if Smooth I.inst β ell k U Q ∧
        Soundness.QListNonemptyAmb (r := r) (A U) (I.inst.varSpace U) τ Q ∧
        (Q : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥
      then 1 else 0
  have hpoint (U : Finset (Fin I.m)) (hU : U ∈ legitTuples I.inst k)
      (Q : GrVertex q (Space (Fin I.n))) :
      coveringDist I.inst β q U Q * (d * O U Q) ≤
        ∑ p ∈ restrictionFinset I.inst U,
          restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
            (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
              then (1 : ℝ) else 0) := by
    have hrhs0 : 0 ≤ ∑ p ∈ restrictionFinset I.inst U,
        restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
          (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
            then (1 : ℝ) else 0) := by
      exact Finset.sum_nonneg fun p _ => by
        have hw0 := restrictionWeight_nonneg (inst := I.inst) hβ0.le hβ1 U p
        have hu0 := uniformCoordDist_nonneg q (restrVars I.inst U p) Q
        have hi : 0 ≤ if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
            then (1 : ℝ) else 0 := by split <;> norm_num
        exact mul_nonneg (mul_nonneg hw0 hu0) hi
    by_cases hout : Smooth I.inst β ell k U Q ∧
        Soundness.QListNonemptyAmb (r := r) (A U) (I.inst.varSpace U) τ Q ∧
        (Q : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥
    · by_cases hmass : coveringDist I.inst β q U Q = 0
      · rw [hmass, zero_mul]
        exact hrhs0
      · have hc := hconditional U hU Q hmass hout.1 hout.2.1 hout.2.2
        have hmass0 := coveringDist_nonneg (inst := I.inst) hβ0.le hβ1 q U Q
        have hmassPos : 0 < coveringDist I.inst β q U Q :=
          lt_of_le_of_ne hmass0 (Ne.symm hmass)
        have hdcond : d ≤ (∑ p ∈ restrictionFinset I.inst U,
            restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
              (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
                then (1 : ℝ) else 0)) / coveringDist I.inst β q U Q := by
          simpa only [d] using hc
        have hcleared := (le_div_iff₀ hmassPos).1 hdcond
        have hO : O U Q = 1 := by simp only [O, ite_eq_left hout]
        rw [hO, mul_one]
        simpa only [mul_comm] using hcleared
    · have hO : O U Q = 0 := by simp only [O, ite_eq_right hout]
      rw [hO, mul_zero]
      simpa only [mul_zero] using hrhs0
  have hperU (U : Finset (Fin I.m)) (hU : U ∈ legitTuples I.inst k) :
      d * wexp Finset.univ (coveringDist I.inst β q U) (O U) ≤
        wexp (restrictionFinset I.inst U) (restrictionWeight I.inst β U) fun p =>
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space (Fin I.n)))
            (coordSpace (restrVars I.inst U p))) fun Q =>
              if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
                then (1 : ℝ) else 0 := by
    calc
      d * wexp Finset.univ (coveringDist I.inst β q U) (O U) =
          ∑ Q ∈ Finset.univ, coveringDist I.inst β q U Q * (d * O U Q) := by
            rw [wexp, Finset.mul_sum]
            exact Finset.sum_congr rfl fun Q _ => by ring
      _ ≤ ∑ Q ∈ Finset.univ, ∑ p ∈ restrictionFinset I.inst U,
          restrictionWeight I.inst β U p * uniformCoordDist q (restrVars I.inst U p) Q *
            (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
              then (1 : ℝ) else 0) := Finset.sum_le_sum fun Q _ => hpoint U hU Q
      _ = ∑ p ∈ restrictionFinset I.inst U, restrictionWeight I.inst β U p *
          ∑ Q ∈ Finset.univ, uniformCoordDist q (restrVars I.inst U p) Q *
            (if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
              then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun Q _ => by ring
      _ = wexp (restrictionFinset I.inst U) (restrictionWeight I.inst β U) (fun p =>
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space (Fin I.n)))
            (coordSpace (restrVars I.inst U p))) fun Q =>
              if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
                then (1 : ℝ) else 0) := by
            rw [wexp]
            exact Finset.sum_congr rfl fun p _ => by
              rw [← wexp_uniformCoordDist]
              rw [wexp]
  have havg : Probability.avgOn (legitTuples I.inst k) (fun U =>
      d * wexp Finset.univ (coveringDist I.inst β q U) (O U)) ≤
      Probability.avgOn (legitTuples I.inst k) (fun U =>
        wexp (restrictionFinset I.inst U) (restrictionWeight I.inst β U) fun p =>
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space (Fin I.n)))
            (coordSpace (restrVars I.inst U p))) fun Q =>
              if GoodEvent I.inst r pair1 enum U (restrVars I.inst U p) Q
                then (1 : ℝ) else 0) :=
    avgOn_le_avgOn _ hperU
  have hfactor : Probability.avgOn (legitTuples I.inst k) (fun U =>
      d * wexp Finset.univ (coveringDist I.inst β q U) (O U)) =
      d * Probability.avgOn (legitTuples I.inst k) (fun U =>
        wexp Finset.univ (coveringDist I.inst β q U) (O U)) := by
    calc
      _ = Probability.avgOn (legitTuples I.inst k) (fun U =>
          wexp Finset.univ (coveringDist I.inst β q U) (O U) * d) := by
            congr 1
            funext U
            ring
      _ = Probability.avgOn (legitTuples I.inst k) (fun U =>
          wexp Finset.univ (coveringDist I.inst β q U) (O U)) * d :=
            avgOn_mul_right _ _ _
      _ = _ := by ring
  have hscaled := mul_le_mul_of_nonneg_left houterMass (by positivity : 0 ≤ d)
  calc
    ε₀ = d * (α ell / 4 * (δ / 2)) := by dsimp only [ε₀, d]; ring
    _ ≤ d * Probability.avgOn (legitTuples I.inst k) (fun U =>
        wexp Finset.univ (coveringDist I.inst β q U) (O U)) := by
      simpa only [O] using hscaled
    _ = Probability.avgOn (legitTuples I.inst k) (fun U =>
        d * wexp Finset.univ (coveringDist I.inst β q U) (O U)) := hfactor.symm
    _ ≤ _ := havg
    _ = outerExp I.inst β q k fun U V Q =>
        if GoodEvent I.inst r pair1 enum U V Q then (1 : ℝ) else 0 := rfl

open Grassmann Boolean
open Classical in
/-- **The players' strategies (steps 2–5 of the soundness proof).**  From `(H_U, h_U)`-invariant
first tables `A`, folded `ell`-space tables `F_V` agreeing with them on valid `ell`-spaces, and
the event `E₁` on a `δ/2` fraction of the tuples, the two players of the outer PCP game have
deterministic strategies winning with a probability `ε > 0` that depends on `δ` and `ℓ` (through
the constants `q, r, C, α(ℓ)` of the first main lemma of §3.5) but not on `k`, on `β`, or on the
instance.  That independence is what the outer soundness bound `exp(-cβk/exp q)` is played
against in `lem_s` below.

The two smallness hypotheses on `β` are the one the covering lemmas need (`2^ℓ β ≤ 1/8`) and an
allowance `θ`, chosen with `ε`, for the error scale `√β·k^{1/4}` that those lemmas leave
behind.  Both are met by `β = T/k` for large `k` (`exists_regime`), which is the paper's regime
`1/k ≪ β ≪ 1/√k`.

The unfolded value and the `(ell-1)`-space table `B` do not appear: `event_one_eighteen` uses
them to prove `E₁`.  Consistency across tuples is not inferred from their aggregate acceptance;
it is the hypothesis that `F_V` agrees with `A U` on valid `ell`-spaces, which
`UniqueGames.DKKMS.MainResult.Section53` proves from the paper's unfolding claim (Section 4.2)
using `ThreeLin.foldedWindowTable_eq_unfoldTable` (in `UniqueGames.DKKMS.Soundness.FoldedBridge`).
The table `B V` could not serve here: it has the wrong dimension for `M_Q^η(F_V)`.

The proof applies `lemS_goodEvent`.  Player 1 selects a maximal pair and extends its functional
using random bits; player 2 independently selects a member of its `Q`-list.
`exists_qList_extends` supplies a suitable extending member, and a list of size at most `N` gives
selection probability at least `1/N`.  The annihilator identity makes player 1's induced
extension uniform among `2^i` possibilities, where `i ≤ r`, giving agreement probability at least
`2^{-r}`, so the players win with conditional probability `2^{-r}/N` on the good event.
Averaging over its mass and then over the product seed gives the deterministic strategies.  The
side-condition lemma makes player 1's answer legal for every choice of its coins. -/
theorem lemS_strategies (δ : ℝ) (hδ : 0 < δ) :
    ∃ q ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ ε θ : ℝ, 0 < ε ∧ 0 < θ ∧ ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ β : ℝ,
      0 < β → β ≤ 1 → (2 : ℝ) ^ ell * β ≤ 1 / 8 →
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
      ∀ I : BundledThreeLin, (legitTuples I.inst k).Nonempty →
        ∀ (A : Finset (Fin I.m) → ∀ L : GrVertex ell (Space (Fin I.n)), VertexFun L)
          (FV : Finset (Fin I.n) → Assignment ell (Space (Fin I.n))),
          (∀ U ∈ legitTuples I.inst k, ∀ p,
            restrictionWeight I.inst β U p ≠ 0 →
            ∀ L : GrVertex ell (Space (Fin I.n)),
              (L : Submodule F2 (Space (Fin I.n))) ≤ coordSpace (restrVars I.inst U p) →
              (L : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥ →
              FV (restrVars I.inst U p) L = A U L) →
          (∀ U ∈ legitTuples I.inst k, IsInvariant (A U) (I.inst.sideCondition U)) →
          δ / 2 * ((legitTuples I.inst k).card : ℝ)
            ≤ (((legitTuples I.inst k).filter fun U =>
                δ ^ 2 / 8 ≤ Soundness.agrOn (A U) (I.inst.varSpace U)).card : ℝ) →
          ∃ (s₁ : Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) → Space (Fin I.n))
            (s₂ : Finset (Fin I.n) → GrVertex q (Space (Fin I.n)) → Space (Fin I.n)),
            ε ≤ outerValue I.inst β q k s₁ s₂ := by
  classical
  obtain ⟨q, r, ℓ₀, hbridge⟩ := lemS_goodEvent δ hδ
  refine ⟨q, ℓ₀, fun ell hell => ?_⟩
  obtain ⟨N, hN, ε₀, θ, hε₀, hθ, k₁, hmain⟩ := hbridge ell hell
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨(N : ℝ)⁻¹ * ((2 : ℝ) ^ r)⁻¹ * ε₀, θ, by positivity, hθ, k₁, ?_⟩
  intro k hk β hβ0 hβ1 hβcov hβerr I hne A FV hFV hinv hE₁
  obtain ⟨pair1, enum, hmass⟩ :=
    hmain k hk β hβ0 hβ1 hβcov hβerr I hne A FV hFV hinv hE₁
  -- the seed: player 1's extension bits, player 2's choice of a member of its list
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the randomized strategies
  set S₁ : Space (Fin I.n) × Fin N → Finset (Fin I.m) → GrVertex q (Space (Fin I.n)) →
      Space (Fin I.n) :=
    fun ω U Q => pairVec (pair1 U Q) + coinMap (pair1 U Q).W ω.1 with hS₁
  set S₂ : Space (Fin I.n) × Fin N → Finset (Fin I.n) → GrVertex q (Space (Fin I.n)) →
      Space (Fin I.n) := fun ω V Q => pairVec (enum V Q ω.2) with hS₂
  -- on the good event they win with probability at least `2^{-r}/N`
  have hacc : ∀ U V Q, GoodEvent I.inst r pair1 enum U V Q →
      (N : ℝ)⁻¹ * ((2 : ℝ) ^ r)⁻¹ ≤ Probability.avg fun ω : Space (Fin I.n) × Fin N =>
        if outerAccepts I.inst U V (S₁ ω U Q) (S₂ ω V Q) then (1 : ℝ) else 0 := by
    rintro U V Q ⟨hlegit, ⟨hH, hresp⟩, hdim, j, hle, hext⟩
    exact le_avg_outerAccepts_seed hlegit V (pair1 U Q) (coinMap (pair1 U Q).W)
      (coinMap_mem _) (coinMap_surjective _) hH hresp (enum V Q) j hle hext hdim
  have hres := exists_strategies_of_event hβ0.le hβ1 S₁ S₂
    (GoodEvent I.inst r pair1 enum) (by positivity) hacc hmass
  obtain ⟨s₁, s₂, hs⟩ := hres
  exact ⟨s₁, s₂, by rw [mul_assoc] at hs ⊢; exact hs⟩

/-! ## The soundness lemma -/

open Grassmann Boolean
open Classical in
/-- **The soundness lemma, with a rational restriction parameter.**

The statement of `lem_s` with one conjunct added: the `β` it produces is rational.  The target
`T` for `β·k` comes from `exists_rat_target_of_exp_lt`, so `β = T/k` is rational.  `T` enters the
argument only through `exists_regime`'s thresholds (`T ≤ k`, `8·2^ℓ·T ≤ k`, `T²/θ⁴ ≤ k`, all
reached with slack by `Nat.le_ceil`) and through the identity `(T/k)·k = T` in the closing
`linarith`.

`lem_s` below is this statement with the conjunct dropped.

Every weight the DKKMS reduction builds is a field expression in `β` and in cardinalities, so a
rational `β` makes the resulting weighted games carry only rational weights, which is what
`UniqueGames.DKKMS.TheoremB.RationalWeights` needs and what
`UniqueGames.DKKMS.TheoremB.no_multWeightedGame_irrationalWeightGame` forces of any
finitely presented game. -/
theorem lem_s_rat (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ β : ℝ,
      (∃ b : ℚ, β = (b : ℝ)) ∧ 0 < β ∧ β ≤ 1 ∧
      ∀ I : BundledThreeLin, (legitTuples I.inst k).Nonempty → k ^ 3 ≤ I.n →
        ∀ (A : Finset (Fin I.m) → ∀ L : GrVertex ell (Space (Fin I.n)), VertexFun L)
          (B : Finset (Fin I.n) → ∀ Lp : GrVertex (ell - 1) (Space (Fin I.n)), VertexFun Lp)
          (FV : Finset (Fin I.n) → Assignment ell (Space (Fin I.n))),
          (∀ U ∈ legitTuples I.inst k, ∀ p,
            restrictionWeight I.inst β U p ≠ 0 →
            ∀ L : GrVertex ell (Space (Fin I.n)),
              (L : Submodule F2 (Space (Fin I.n))) ≤ coordSpace (restrVars I.inst U p) →
              (L : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥ →
              FV (restrVars I.inst U p) L = A U L) →
          (∀ U ∈ legitTuples I.inst k, IsInvariant (A U) (I.inst.sideCondition U)) →
            δ ≤ unfoldedValue I.inst β ell k A B →
              ∃ x : Space (Fin I.n), s < I.inst.satFrac x := by
  classical
  intro δ hδ
  -- the outer game's soundness constant, and the strategies' success probability
  obtain ⟨c, hc, houter⟩ := outer_soundness_bundled s hs1
  obtain ⟨q, ℓ₀, hbridge⟩ := lemS_strategies δ hδ
  refine ⟨max ℓ₀ 2, fun ell hell => ?_⟩
  have hell2 : 2 ≤ ell := le_trans (le_max_right _ _) hell
  obtain ⟨ε, θ, hε, hθ, k₁, hstrat⟩ := hbridge ell (le_trans (le_max_left _ _) hell)
  -- `T` makes the outer bound beat `ε/8`; `θ'` is the error allowance of steps 1 and 2
  obtain ⟨T, hT, hTrat, hTexp⟩ : ∃ T : ℝ, 0 < T ∧ (∃ b : ℚ, T = (b : ℝ)) ∧
      Real.exp (-(c * T) / Real.exp q) < ε / 8 := by
    obtain ⟨Tq, hTq, hTq'⟩ := exists_rat_target_of_exp_lt hc (by linarith : (0 : ℝ) < ε / 8) q
    exact ⟨(Tq : ℝ), by exact_mod_cast hTq, ⟨Tq, rfl⟩, hTq'⟩
  have hθ' : (0 : ℝ) < min θ (δ ^ 2 / (8 * 18 * 2 ^ ell)) := lt_min hθ (by positivity)
  obtain ⟨k₂, _, hregime⟩ := exists_regime T (min θ (δ ^ 2 / (8 * 18 * 2 ^ ell))) hT hθ' ell
  -- `k₀` also clears `q`, which discharges the outer game's `q < k`
  -- (`UniqueGames/DKKMS/ERRATA.md` E2, H2):
  -- `q` is produced by `lemS_strategies` before `k₀` is chosen. It further clears
  -- `⌈482/(1-s)⌉`, which (with the hypothesis H3, `k ^ 3 ≤ I.n`, below) discharges the outer
  -- game's instance-size clause `482k ≤ (1-s)·I.m` (H4) through `size_clause_of_sq_le_card`, and
  -- `⌈964/ε⌉`, which with the same H3 makes the legitimacy loss at most `ε/8`
  -- (`legitimacyLoss_le_of_cube_le`). Both thresholds depend only on `s` and `ε`,
  -- which are fixed before `k₀` is chosen, independently of the later instance.
  refine ⟨max (max (max (max k₁ k₂) (q + 1)) ⌈(482 : ℝ) / (1 - s)⌉₊) ⌈(964 : ℝ) / ε⌉₊,
    fun k hk => ?_⟩
  have hk₄ : max (max (max k₁ k₂) (q + 1)) ⌈(482 : ℝ) / (1 - s)⌉₊ ≤ k :=
    le_trans (le_max_left _ _) hk
  have hkε : ⌈(964 : ℝ) / ε⌉₊ ≤ k := le_trans (le_max_right _ _) hk
  have hk₀ : max (max k₁ k₂) (q + 1) ≤ k := le_trans (le_max_left _ _) hk₄
  have hceil : ⌈(482 : ℝ) / (1 - s)⌉₊ ≤ k := le_trans (le_max_right _ _) hk₄
  have hqk : q < k := by
    have := le_trans (le_max_right (max k₁ k₂) (q + 1)) hk₀
    omega
  have hk1 : 1 ≤ k := by omega
  have hk' : max k₁ k₂ ≤ k := le_trans (le_max_left _ _) hk₀
  obtain ⟨hβ0, hβ1, hβcov, hβerr, hellk, hβk⟩ := hregime k (le_trans (le_max_right _ _) hk')
  -- `β = T/k` is rational because `T` is rational and `k` is a natural number.
  have hβrat : ∃ b : ℚ, T / (k : ℝ) = (b : ℝ) := by
    obtain ⟨b, hb⟩ := hTrat
    exact ⟨b / k, by rw [hb]; push_cast; ring⟩
  refine ⟨T / k, hβrat, hβ0, hβ1, fun I hne hsq A B FV hFV hinv hval => ?_⟩
  -- H4, from H3: `482k ≤ (1-s)k² ≤ (1-s)k³ ≤ (1-s)|X| ≤ (1-s)|E|`, the last step by regularity
  have hsq2 : k ^ 2 ≤ I.n := le_trans (Nat.pow_le_pow_right hk1 (by norm_num)) hsq
  have hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card (Fin I.m) :=
    size_clause_of_sq_le_card (inst := I.inst) hs1 I.regular hceil
      (by rwa [Fintype.card_fin])
  -- H3 again, this time for the legitimacy loss: `241k(k-1)/(2·I.m) ≤ 241/(2k) ≤ ε/8`
  have hnm : I.n ≤ Fintype.card (Fin I.m) := by
    have h := card_le_card_of_isRegular (inst := I.inst) I.regular
    simpa [Fintype.card_fin] using h
  have hcube : k ^ 3 ≤ Fintype.card (Fin I.m) := le_trans hsq hnm
  have hkεR : (964 : ℝ) / ε ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hkε)
  have hloss : legitimacyLoss k (Fintype.card (Fin I.m)) ≤ ε / 8 :=
    legitimacyLoss_le_of_cube_le hε hk1 hcube hkεR
  by_contra hcon
  push Not at hcon
  -- step 1: the event `E₁` holds for a `δ/2` fraction of the tuples
  have herr : 18 * Real.sqrt (T / k) * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ ell ≤ δ ^ 2 / 8 :=
    err_le_of_sqrt_le (le_trans hβerr (min_le_right _ _))
  have hE₁ := event_one_eighteen I.inst (T / k) δ ell k A B hβ0.le hβ1 hell2 hellk hδ.le herr hval
  -- steps 2–5: the players' strategies win with probability `ε`
  obtain ⟨s₁, s₂, hwin⟩ := hstrat k (le_trans (le_max_left _ _) hk') (T / k) hβ0 hβ1 hβcov
    (le_trans hβerr (min_le_left _ _)) I hne A FV hFV hinv hE₁
  -- step 6: but the outer game is sound, and `c·β·k = c·T` was chosen to beat `ε/8`
  have hbound := houter I (T / k) q k hβ0.le hβ1 hqk I.regular hcon hsize s₁ s₂
  rw [mul_assoc, hβk] at hbound
  linarith

open Grassmann Boolean
open Classical in
/-- **The soundness lemma of Section 5.2.**  The paper assumes its main hypothesis
(Section 3.3); here it is the theorem `UniqueGames.DKKMS.mainHypothesis`, so the statement has
no such hypothesis.  For every `s < 1` and `δ > 0`, all large enough `ℓ` and then `k`, there is
`0 < β ≤ 1` such that for every instance `I` with a legitimate `k`-tuple and `k³ ≤ I.n`: if the
`A`-side tables are `(H_U, h_U)`-invariant (as for an assignment that comes from a folded one),
tables `F_V` agree with `A U` on every `ell`-space `L ≤ X_V` with `L ∩ H_U = 0` (for every
restriction `V` of nonzero weight), and `(A, B)` has unfolded value at least `δ`, then some assignment satisfies more than an `s`
fraction of the equations.

See the module docstring of `UniqueGames.DKKMS.Soundness.OuterGameSetup` for why the statement is
phrased for invariant assignments rather than for `G_folded` directly.

The instance is quantified after `k` and ranges over `BundledThreeLin`, so it may grow with `k`.
Fixing a finite equation set before the large-`k` quantifier would make `legitTuples inst k`
empty once `k > |E|`, discharging the nonemptiness premise without a soundness conclusion for any
large instance.

The proof combines `event_one_eighteen`, the strategy lower bound `lemS_strategies`, and
`outer_soundness_bundled` from `UniqueGames.DKKMS.Soundness.OuterBlockGame`.  The `Q`-list
estimates use the separation of the occurrence and maximality thresholds and the bounds of
`UniqueGames.DKKMS.AgreementTest.Hypothesis` and `UniqueGames.DKKMS.AgreementTest.QListBound`;
the outer game is compared with the block game of `OuterBlockGame`, not identified with it.

The parameter regime is `β = T/k`, with `T` fixed before `k`.  The strategies' success lower
bound `ε` is independent of `k`, so `T` can make the exponential term less than `ε/8`.  For
sufficiently large `k`, the same choice meets `2^ell * β ≤ 1/8` and `sqrt β * k^(1/4) ≤ θ`, as
required by the covering estimates.

The size hypothesis is `k^3 ≤ I.n`.  Regularity gives `3*I.m = 5*I.n`, hence `I.n ≤ I.m`.
Together with `k ≥ ⌈482/(1-s)⌉`, the size hypothesis implies the linear condition
`482*k ≤ (1-s)*I.m` used by outer soundness.  The cubic bound also controls the loss from
conditioning on legitimate tuples, `η = 241*k*(k-1)/(2*I.m)`, by `241/(2*k)`; a quadratic size
bound alone gives only a constant upper bound by this calculation.  Choosing `k ≥ 964/ε`
therefore ensures `η ≤ ε/8`.

The outer upper bound is `4*(exp(-c*β*k/exp q) + η)`, and the choices above make it strictly
less than the strategy lower bound `ε`.  These size conditions quantify the effect of
conditioning on legitimate tuples, the paper's `O(k²/|X|)` loss. -/
theorem lem_s (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ I : BundledThreeLin, (legitTuples I.inst k).Nonempty → k ^ 3 ≤ I.n →
        ∀ (A : Finset (Fin I.m) → ∀ L : GrVertex ell (Space (Fin I.n)), VertexFun L)
          (B : Finset (Fin I.n) → ∀ Lp : GrVertex (ell - 1) (Space (Fin I.n)), VertexFun Lp)
          (FV : Finset (Fin I.n) → Assignment ell (Space (Fin I.n))),
          (∀ U ∈ legitTuples I.inst k, ∀ p,
            restrictionWeight I.inst β U p ≠ 0 →
            ∀ L : GrVertex ell (Space (Fin I.n)),
              (L : Submodule F2 (Space (Fin I.n))) ≤ coordSpace (restrVars I.inst U p) →
              (L : Submodule F2 (Space (Fin I.n))) ⊓ I.inst.eqSpace U = ⊥ →
              FV (restrVars I.inst U p) L = A U L) →
          (∀ U ∈ legitTuples I.inst k, IsInvariant (A U) (I.inst.sideCondition U)) →
            δ ≤ unfoldedValue I.inst β ell k A B →
              ∃ x : Space (Fin I.n), s < I.inst.satFrac x := by
  intro δ hδ
  obtain ⟨ℓ₀, hl⟩ := lem_s_rat s hs1 δ hδ
  refine ⟨ℓ₀, fun ell hell => ?_⟩
  obtain ⟨k₀, hk⟩ := hl ell hell
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨β, -, hβ0, hβ1, hmain⟩ := hk k hk₀
  exact ⟨β, hβ0, hβ1, hmain⟩

end ThreeLin

end UniqueGames.DKKMS
