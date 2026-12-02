import Games.Rao.Edge.Claim30.Sharp

/-!
# Claim 30 for `(A, R_{-i})`: the TV estimate against a product target law

This file proves the TV estimates behind Claim 30 of Rao, *Parallel Repetition in Projection Games
and a Concentration Bound*, for the variable `(A, R_{-i})` under the source conditioned on `W_S`.

* `FDist.condFiberTv_le_tv_joint_bind_coarse_base`: the conditional-fiber TV distance of a variable
  `Z` is at most the TV distance from the true law of `(Fine, Z)` to any law that samples `Fine`
  from a base law and then `Z` from its coarse conditional law, plus the TV distance between the
  base law and the true marginal of `Fine`.
* `avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_eight`: for each
  value of the mask bit `V_i`, the true law of `(E_i, (A, R_{-i}))` is within average TV `8β` of the
  product target law conditioned on that value.
* Given an identification of the conditioned product target law (proved in
  `Games.Rao.Edge.Paper.FixedEventProductLaw`), the conditional-fiber TV distance of `(A, R_{-i})`
  averages to at most `9β` when the target edge is resampled from `q`, and to at most `10β` when it
  is resampled from `q` given the endpoint of the true target edge.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω F C Z : Type*}
variable [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z]

/-- The conditional-fiber TV distance of `Zvar` (fine variable `Fine`, coarse map `Coarse`) is at
most the TV distance from the law of `(Fine, Zvar)` to the law that samples `f` from `base` and then
`Zvar` from its conditional law given `Coarse f`, plus the TV distance from the marginal of `Fine`
to `base`. -/
theorem _root_.Probability.FDist.condFiberTv_le_tv_joint_bind_coarse_base
    [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z)
    (base : FDist F) :
    FDist.condFiberTv μ Fine Coarse Zvar ≤
      FDist.tv
        (μ.map fun ω => (Fine ω, Zvar ω))
        (base.bind fun f =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)) +
        FDist.tv (μ.map Fine) base := by
  classical
  let P : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  let K : F → FDist (F × Z) := fun f =>
    (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)
  let Iμ : FDist (F × Z) := (μ.map Fine).bind K
  let Ibase : FDist (F × Z) := base.bind K
  have hcond :
      FDist.condFiberTv μ Fine Coarse Zvar = FDist.tv P Iμ := by
    simpa [P, K, Iμ] using
      FDist.condFiberTv_eq_tv_joint_bind_coarse μ Fine Coarse Zvar
  have hbase : FDist.tv Ibase Iμ ≤ FDist.tv base (μ.map Fine) := by
    simpa [Ibase, Iμ, K] using
      FDist.tv_bind_le base (μ.map Fine) K
  have htri : FDist.tv P Iμ ≤ FDist.tv P Ibase + FDist.tv Ibase Iμ :=
    FDist.tv_triangle P Ibase Iμ
  calc
    FDist.condFiberTv μ Fine Coarse Zvar =
        FDist.tv P Iμ := hcond
    _ ≤ FDist.tv P Ibase + FDist.tv Ibase Iμ := htri
    _ ≤ FDist.tv P Ibase + FDist.tv base (μ.map Fine) := by
        exact add_le_add (le_refl (FDist.tv P Ibase)) hbase
    _ =
        FDist.tv P Ibase + FDist.tv (μ.map Fine) base := by
        rw [FDist.tv_comm base (μ.map Fine)]

/-- Disintegrating a law by a deterministic coarse variable and then forgetting the coarse tag
reconstructs the original law. -/
theorem _root_.Probability.FDist.coarse_bind_condLawGiven_id_eq_self
    [Nonempty F]
    (base : FDist F) (Coarse : F → C) :
    (base.map Coarse).bind (fun c => FDist.condLawGiven base Coarse id c) = base := by
  classical
  have h :=
    FDist.bind_condLawGiven_map_pair_eq_map
      base Coarse id (fun _c f => f)
  calc
    (base.map Coarse).bind (fun c => FDist.condLawGiven base Coarse id c) =
        (base.map Coarse).bind
          (fun c => (FDist.condLawGiven base Coarse id c).map fun f => f) := by
      congr
      funext c
      change FDist.condLawGiven base Coarse id c =
        (FDist.condLawGiven base Coarse id c).map id
      rw [FDist.map_id]
    _ = base.map (fun f => f) := h
    _ = base.map id := by
      rfl
    _ = base := by
      rw [FDist.map_id]

/-- Replacing a fine marginal by the law that keeps its coarse marginal but uses another law's
conditional fine fiber costs at most twice the TV distance between the two fine laws. -/
theorem _root_.Probability.FDist.tv_le_coarse_mixed_base_add_two_tv
    [Nonempty F]
    (source base : FDist F) (Coarse : F → C) :
    FDist.tv source
        ((source.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c) ≤
      2 * FDist.tv source base := by
  classical
  let mixedSource : FDist F :=
    (source.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c
  let mixedBase : FDist F :=
    (base.map Coarse).bind fun c => FDist.condLawGiven base Coarse id c
  have hmixedBase : mixedBase = base := by
    simpa [mixedBase] using FDist.coarse_bind_condLawGiven_id_eq_self base Coarse
  have htriangle :
      FDist.tv source mixedSource ≤ FDist.tv source base + FDist.tv base mixedSource :=
    FDist.tv_triangle source base mixedSource
  have hbaseMixed :
      FDist.tv base mixedSource ≤ FDist.tv base source := by
    calc
      FDist.tv base mixedSource = FDist.tv mixedBase mixedSource := by
        rw [hmixedBase]
      _ ≤ FDist.tv (base.map Coarse) (source.map Coarse) := by
        simpa [mixedBase, mixedSource] using
          FDist.tv_bind_le (base.map Coarse) (source.map Coarse)
            (fun c => FDist.condLawGiven base Coarse id c)
      _ ≤ FDist.tv base source := by
        exact FDist.tv_map_le base source Coarse
  calc
    FDist.tv source mixedSource ≤
        FDist.tv source base + FDist.tv base mixedSource := htriangle
    _ ≤ FDist.tv source base + FDist.tv base source := by
        exact add_le_add (le_refl (FDist.tv source base)) hbaseMixed
    _ = 2 * FDist.tv source base := by
        rw [FDist.tv_comm base source]
        ring

end

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- For either value `b` of the mask bit `V_i`, and under the hypotheses of the Main Lemma with
`0 < β < 1/18`, the TV distance between the `W_S`-conditioned law of `(E_i, (A, R_{-i}))` and the
product target law conditioned on `V_i = b` averages to at most `8β` over `i ∉ S`. It follows from
the bound `4β` for the average weighted by the fair law of `V_i`
(`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le_four`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_eight
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      8 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let T : I → Bool → ℝ := fun i b =>
    FDist.tv
      (μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      ((Q i).condFst b)
  have hweighted :
      ((∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * T i c) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, Q, T] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hsum :
      (∑ i : I, T i b) ≤
        2 * ∑ i : I, ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * T i c :=
    sum_fixedBool_le_two_sum_edgeRaoFairBool T b (by
      intro i c
      exact FDist.tv_nonneg
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        ((Q i).condFst c))
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, T i b) / (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (2 * (∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * T i c)) /
          (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      2 *
        (((∑ i : I, ∑ c : Bool,
          (edgeRaoFairBool.p c : ℝ) * T i c)) /
            (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 2 * (4 * β) := by
        exact mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ = 8 * β := by
        ring

/-- If, for every `i ∉ S`, the product target law conditioned on `V_i = b` equals the law that
samples an edge `e` from `q` and then `(A, R_{-i})` from its `W_S`-conditioned law given
`Coarse e` (hypothesis `hproduct`), then the conditional-fiber TV distance of `(A, R_{-i})`
averages to at most `9β` over `i ∉ S`: `8β` from
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_eight` and `β` from
Claim 29 for replacing the target-edge marginal by `q`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusCondFiberTv_le_nine_of_fixedBranch_productTarget
    {C : Type*} [Fintype C] [DecidableEq C]
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (Coarse : E → C)
    (b : Bool)
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hproduct :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
        ⟨(G.edgeRaoDefaultEdge,
          (fun _ => none,
            { mask := fun _ => false
              edge := fun _ => none
              side := fun _ => none }))⟩
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoConditionedSource n σ S hS
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := edgeRaoOutsideIndex S
      let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
        (μ.map Xvar).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
                ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                  (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
      ∀ i : I,
        (Q i).condFst b =
          G.q.bind fun e =>
            (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) Coarse
              (G.edgeRaoPaperARMinusVar n σ S i.1) (Coarse e)).map fun ζ => (e, ζ)) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let I : Type := edgeRaoOutsideIndex S
    ((∑ i : I,
      FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
        (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ)) ≤
      9 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let trueTv : I → ℝ := fun i =>
    FDist.tv
      (μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      ((Q i).condFst b)
  let baseTv : I → ℝ := fun i =>
    FDist.tv (μ.map (edgeRaoTargetEdge (E := E) i.1)) G.q
  let cfTv : I → ℝ := fun i =>
    FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
      (G.edgeRaoPaperARMinusVar n σ S i.1)
  have hfixed :
      ((∑ i : I, trueTv i) / (Fintype.card I : ℝ)) ≤ 8 * β := by
    simpa [μ, Xvar, I, Q, trueTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_eight
        n σ S hβ hsmall hS hsize hdense b
  have hbaseSubtype :
      ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) ≤ β := by
    let coordTv : Fin n → ℝ := fun i =>
      FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
    have hcoord :
        avgOutside S coordTv ≤ β := by
      have hdense' :
          pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S := by
        simpa [outsideCard] using hdense
      simpa [coordTv] using
        G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ.le hS hdense'
    have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
      edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
    have hrewrite :
        avgOutside S coordTv =
          (∑ i : I, coordTv i.1) / (Fintype.card I : ℝ) := by
      simpa [I, edgeRaoOutsideIndex] using
        avgOutside_eq_subtype_sum_div_of_nonempty S hout coordTv
    have hsum_eq : (∑ i : I, baseTv i) = ∑ i : I, coordTv i.1 := by
      apply Finset.sum_congr rfl
      intro i _hi
      dsimp [baseTv, coordTv, μ]
      rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i.1]
    calc
      ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) =
          (∑ i : I, coordTv i.1) / (Fintype.card I : ℝ) := by
        rw [hsum_eq]
      _ = avgOutside S coordTv := by
        rw [hrewrite]
      _ ≤ β := hcoord
  have hpoint : ∀ i : I, cfTv i ≤ trueTv i + baseTv i := by
    intro i
    have hbridge :=
      FDist.condFiberTv_le_tv_joint_bind_coarse_base
        (μ := μ)
        (Fine := edgeRaoTargetEdge (E := E) i.1)
        (Coarse := Coarse)
        (Zvar := G.edgeRaoPaperARMinusVar n σ S i.1)
        (base := G.q)
    have hQi :
        (Q i).condFst b =
          G.q.bind fun e =>
            (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) Coarse
              (G.edgeRaoPaperARMinusVar n σ S i.1) (Coarse e)).map fun ζ => (e, ζ) := by
      simpa [μ, Xvar, I, Q] using hproduct i
    simpa [cfTv, trueTv, baseTv, hQi] using hbridge
  have hsum :
      (∑ i : I, cfTv i) ≤ (∑ i : I, trueTv i) + ∑ i : I, baseTv i := by
    calc
      (∑ i : I, cfTv i) ≤ ∑ i : I, (trueTv i + baseTv i) := by
        exact Finset.sum_le_sum (by
          intro i _hi
          exact hpoint i)
      _ = (∑ i : I, trueTv i) + ∑ i : I, baseTv i := by
        rw [Finset.sum_add_distrib]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I,
      FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
        (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, cfTv i) / (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (((∑ i : I, trueTv i) + ∑ i : I, baseTv i) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      ((∑ i : I, trueTv i) / (Fintype.card I : ℝ)) +
        ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 8 * β + β := by
        exact add_le_add hfixed hbaseSubtype
    _ = 9 * β := by
        ring

/-- If, for every `i ∉ S`, the product target law conditioned on `V_i = b` equals the law that
samples the endpoint `Coarse E_i` of the `W_S`-conditioned target edge, then an edge `e` of `q`
with that endpoint, and then `(A, R_{-i})` from its law given `Coarse e` (hypothesis `hproduct`),
then the conditional-fiber TV distance of `(A, R_{-i})` averages to at most `10β` over `i ∉ S`.
Replacing the conditioned target-edge marginal by this mixed law costs at most twice its TV distance
to `q` (`FDist.tv_le_coarse_mixed_base_add_two_tv`), hence `2β` by Claim 29. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoPaperARMinusCondFiberTv_le_ten_of_fixedBranch_mixedProductTarget
    {C : Type*} [Fintype C] [DecidableEq C]
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (Coarse : E → C)
    (b : Bool)
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hproduct :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
        ⟨(G.edgeRaoDefaultEdge,
          (fun _ => none,
            { mask := fun _ => false
              edge := fun _ => none
              side := fun _ => none }))⟩
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoConditionedSource n σ S hS
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := edgeRaoOutsideIndex S
      let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
        (μ.map Xvar).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
                ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                  (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
      ∀ i : I,
        (Q i).condFst b =
          (((μ.map fun rv => Coarse (edgeRaoTargetEdge (E := E) i.1 rv)).bind fun c =>
            FDist.condLawGiven G.q Coarse id c).bind fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) Coarse
                (G.edgeRaoPaperARMinusVar n σ S i.1) (Coarse e)).map fun ζ => (e, ζ))) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let I : Type := edgeRaoOutsideIndex S
    ((∑ i : I,
      FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
        (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ)) ≤
      10 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let mixedBase : I → FDist E := fun i =>
    (μ.map fun rv => Coarse (edgeRaoTargetEdge (E := E) i.1 rv)).bind fun c =>
      FDist.condLawGiven G.q Coarse id c
  let trueTv : I → ℝ := fun i =>
    FDist.tv
      (μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      ((Q i).condFst b)
  let baseTv : I → ℝ := fun i =>
    FDist.tv (μ.map (edgeRaoTargetEdge (E := E) i.1)) (mixedBase i)
  let cfTv : I → ℝ := fun i =>
    FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
      (G.edgeRaoPaperARMinusVar n σ S i.1)
  have hfixed :
      ((∑ i : I, trueTv i) / (Fintype.card I : ℝ)) ≤ 8 * β := by
    simpa [μ, Xvar, I, Q, trueTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le_eight
        n σ S hβ hsmall hS hsize hdense b
  have hbaseSubtype :
      ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) ≤ 2 * β := by
    let coordTv : Fin n → ℝ := fun i =>
      FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
    have hcoord :
        avgOutside S coordTv ≤ β := by
      have hdense' :
          pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S := by
        simpa [outsideCard] using hdense
      simpa [coordTv] using
        G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ.le hS hdense'
    have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
      edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
    have hrewrite :
        avgOutside S coordTv =
          (∑ i : I, coordTv i.1) / (Fintype.card I : ℝ) := by
      simpa [I, edgeRaoOutsideIndex] using
        avgOutside_eq_subtype_sum_div_of_nonempty S hout coordTv
    have hpointBase : ∀ i : I, baseTv i ≤ 2 * coordTv i.1 := by
      intro i
      have htarget :
          μ.map (edgeRaoTargetEdge (E := E) i.1) =
            G.conditionedCoordinateEdgeMarginal n σ S hS i.1 := by
        simpa [μ] using
          G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i.1
      have hcoarse :
          μ.map (fun rv => Coarse (edgeRaoTargetEdge (E := E) i.1 rv)) =
            (G.conditionedCoordinateEdgeMarginal n σ S hS i.1).map Coarse := by
        rw [← htarget, FDist.map_map]
      have hmix :=
        FDist.tv_le_coarse_mixed_base_add_two_tv
          (source := μ.map (edgeRaoTargetEdge (E := E) i.1))
          (base := G.q)
          (Coarse := Coarse)
      simpa [baseTv, mixedBase, coordTv, htarget, hcoarse] using hmix
    have hsum :
        (∑ i : I, baseTv i) ≤ 2 * ∑ i : I, coordTv i.1 := by
      calc
        (∑ i : I, baseTv i) ≤ ∑ i : I, 2 * coordTv i.1 := by
          exact Finset.sum_le_sum (by
            intro i _hi
            exact hpointBase i)
        _ = 2 * ∑ i : I, coordTv i.1 := by
          rw [Finset.mul_sum]
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) ≤
          (2 * ∑ i : I, coordTv i.1) / (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ = 2 * ((∑ i : I, coordTv i.1) / (Fintype.card I : ℝ)) := by
        ring
      _ = 2 * avgOutside S coordTv := by
        rw [hrewrite]
      _ ≤ 2 * β := by
        exact mul_le_mul_of_nonneg_left hcoord (by norm_num)
  have hpoint : ∀ i : I, cfTv i ≤ trueTv i + baseTv i := by
    intro i
    have hbridge :=
      FDist.condFiberTv_le_tv_joint_bind_coarse_base
        (μ := μ)
        (Fine := edgeRaoTargetEdge (E := E) i.1)
        (Coarse := Coarse)
        (Zvar := G.edgeRaoPaperARMinusVar n σ S i.1)
        (base := mixedBase i)
    have hQi :
        (Q i).condFst b =
          (((μ.map fun rv => Coarse (edgeRaoTargetEdge (E := E) i.1 rv)).bind fun c =>
            FDist.condLawGiven G.q Coarse id c).bind fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) Coarse
                (G.edgeRaoPaperARMinusVar n σ S i.1) (Coarse e)).map fun ζ => (e, ζ)) := by
      simpa [μ, Xvar, I, Q] using hproduct i
    simpa [cfTv, trueTv, baseTv, hQi, mixedBase] using hbridge
  have hsum :
      (∑ i : I, cfTv i) ≤ (∑ i : I, trueTv i) + ∑ i : I, baseTv i := by
    calc
      (∑ i : I, cfTv i) ≤ ∑ i : I, (trueTv i + baseTv i) := by
        exact Finset.sum_le_sum (by
          intro i _hi
          exact hpoint i)
      _ = (∑ i : I, trueTv i) + ∑ i : I, baseTv i := by
        rw [Finset.sum_add_distrib]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I,
      FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) Coarse
        (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, cfTv i) / (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (((∑ i : I, trueTv i) + ∑ i : I, baseTv i) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      ((∑ i : I, trueTv i) / (Fintype.card I : ℝ)) +
        ((∑ i : I, baseTv i) / (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 8 * β + 2 * β := by
        exact add_le_add hfixed hbaseSubtype
    _ = 10 * β := by
        ring

end

end

end Games.Rao
