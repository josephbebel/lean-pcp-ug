import Games.Rao.Edge.Claim30.Paper

/-!
# Claim 30 of Rao for one value of the mask bit `V_i`

This file proves the comparison of Claim 30 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, for a single value `V_i = b` of the public mask bit, with constant `26β` for
the total variation (TV) distance. It is obtained from the comparison averaged over `V_i`
(`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le`, constant `13β`) by dividing by
`Pr[V_i = b] = 1/2`. The file also proves that, on the source conditioned on winning `S`,
conditioning on `V_i = b` does not change the law of `(E_i, A, R_{-i})`: the joint law of
`(E_i, A, R_{-i})` and `V_i` is a product with a fair bit. The two general lemmas
`FDist.condFst_map_pair_left_eq_cond_map` and `FDist.tv_le_inv_prob_mul_fiberTv` are proved first.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω α β F Z : Type*}
variable [Fintype Ω] [Fintype α] [Fintype β] [Fintype F] [Fintype Z]

/-- Conditioning a pushed-forward pair law on its first coordinate agrees with conditioning the
original law on the same event and then projecting the second coordinate. -/
theorem _root_.Probability.FDist.condFst_map_pair_left_eq_cond_map
    [DecidableEq α] [DecidableEq β] [Nonempty α]
    (μ : FDist Ω) (g : Ω → β) (f : Ω → α) (b : β)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0) :
    ((μ.map fun ω => (g ω, f ω)).condFst b) =
      ((μ.cond (fun ω => g ω = b) hgb).map f) := by
  classical
  let J : FDist (β × α) := μ.map fun ω => (g ω, f ω)
  have hJmarg : (J.map Prod.fst).p b = μ.probNNReal (fun ω => g ω = b) := by
    dsimp [J]
    rw [FDist.map_map, FDist.map_apply]
  have hJne : (J.map Prod.fst).p b ≠ 0 := by
    rw [hJmarg]
    exact hgb
  apply FDist.ext
  intro a
  rw [FDist.condFst_apply_of_marginal_ne_zero J b hJne a]
  rw [FDist.map_apply (μ := μ.cond (fun ω => g ω = b) hgb) (f := f) (b := a)]
  rw [FDist.cond_probNNReal_eq, hJmarg]
  dsimp [J]
  rw [FDist.map_apply]
  congr 1
  exact FDist.probNNReal_congr (μ := μ) (by
    intro ω
    constructor
    · intro h
      exact ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩
    · intro h
      exact Prod.ext h.1 h.2)

/-- One fiber's TV distance is at most `1 / base(f)` times the `base`-weighted average of the
fiber TV distances, when `base(f) > 0`. -/
theorem _root_.Probability.FDist.tv_le_inv_prob_mul_fiberTv
    (base : FDist F) (K L : F → FDist Z) (f : F)
    (hf : 0 < (base.p f : ℝ)) :
    FDist.tv (K f) (L f) ≤
      (base.p f : ℝ)⁻¹ * FDist.fiberTv base K L := by
  classical
  have hsingle :
      (base.p f : ℝ) * FDist.tv (K f) (L f) ≤
        FDist.fiberTv base K L := by
    unfold FDist.fiberTv
    exact Finset.single_le_sum
      (fun f' _hf' => by
        exact mul_nonneg (NNReal.coe_nonneg (base.p f')) (FDist.tv_nonneg (K f') (L f')))
      (Finset.mem_univ f)
  have hinv_nonneg : 0 ≤ (base.p f : ℝ)⁻¹ :=
    inv_nonneg.mpr (le_of_lt hf)
  calc
    FDist.tv (K f) (L f) =
        (base.p f : ℝ)⁻¹ * ((base.p f : ℝ) * FDist.tv (K f) (L f)) := by
      field_simp [ne_of_gt hf]
    _ ≤ (base.p f : ℝ)⁻¹ * FDist.fiberTv base K L := by
      exact mul_le_mul_of_nonneg_left hsingle hinv_nonneg

end

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Each value of the fair bit has mass `1/2`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFairBool_real_p (b : Bool) :
    ((edgeRaoFairBool.p b : NNReal) : ℝ) = (1 : ℝ) / 2 := by
  cases b <;> norm_num [edgeRaoFairBool, FDist.uniform_apply]

/-- On the source conditioned on winning `S`, conditioning on the mask bit `V_i = b` leaves the
law of `(E_i, (A, R_{-i}))` unchanged, where `R_{-i}` is Rao's variable with the bit `V_i`
erased. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv))
    P.condFst b =
      μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv) := by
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
  let Branch : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let Base : ((Fin n → E) × (Fin n → Bool)) →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv)
  let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    μ.map fun rv => (Branch rv, Base rv)
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b
  have hpair :
      μ.map (fun rv => (Base rv, Branch rv)) = (μ.map Base).prod edgeRaoFairBool := by
    have hfun :
        (fun rv : (Fin n → E) × (Fin n → Bool) => (Base rv, Branch rv)) =
          fun rv =>
            (Base rv, edgeRaoTargetMask (E := E) i rv) := by
      funext rv
      dsimp [Base, Branch]
      rw [G.edgeRaoARMinusVar_targetMask n σ S i rv]
      simp [edgeRaoTargetMask]
    rw [hfun]
    simpa [μ, Base] using
      G.edgeRaoConditionedSource_targetEdge_paperARMinus_targetMask_marginal n σ S hS i
  have hfair : edgeRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold edgeRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  have hcond :
      ((μ.cond (fun rv => Branch rv = b) hbranch).map Base) = μ.map Base := by
    exact
      FDist.cond_map_pair_snd_event_map_fst_of_eq_prod
        μ (μ.map Base) edgeRaoFairBool Base Branch b hpair hbranch hfair
  calc
    P.condFst b =
        ((μ.cond (fun rv => Branch rv = b) hbranch).map Base) := by
          simpa [P] using
            FDist.condFst_map_pair_left_eq_cond_map μ Branch Base b hbranch
    _ = μ.map Base := hcond

/-- Claim 30 for one value `V_i = b`: under `0 < β < 1/18` and the hypotheses of Lemma 17, the
average over `i ∉ S` of the TV distance between `P_i | V_i = b` and `Q_i | V_i = b` is at most
`26β`, where `P_i` and `Q_i` are the true and the product law of `(V_i, E_i, (A, R_{-i}))` as in
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le`. It follows
from the `V_i`-averaged bound `13β` by dividing by `Pr[V_i = b] = 1/2`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fixedBranchTv_le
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
    let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      26 * β := by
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
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfiber :
      ((∑ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b)) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le
        n σ S hβ hsmall hS hsize hdense
  have hpoint :
      ∀ i : I,
        FDist.tv ((P i).condFst b) ((Q i).condFst b) ≤
          2 * FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) := by
    intro i
    have hbase : (P i).map Prod.fst = edgeRaoFairBool := by
      calc
        (P i).map Prod.fst =
            μ.map (fun rv => (G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1) := by
          dsimp [P]
          rw [FDist.map_map]
        _ = edgeRaoFairBool := by
          simpa [μ] using
            G.edgeRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i.1
    have hprob :
        ((((P i).map Prod.fst).p b : NNReal) : ℝ) = (1 : ℝ) / 2 := by
      rw [hbase]
      exact edgeRaoFairBool_real_p b
    have hpos : 0 < ((((P i).map Prod.fst).p b : NNReal) : ℝ) := by
      rw [hprob]
      norm_num
    have h :=
      FDist.tv_le_inv_prob_mul_fiberTv
        ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b) b hpos
    calc
      FDist.tv ((P i).condFst b) ((Q i).condFst b) ≤
          ((((P i).map Prod.fst).p b : NNReal) : ℝ)⁻¹ *
            FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
              (fun b => (Q i).condFst b) := h
      _ = 2 * FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) := by
        rw [hprob]
        ring
  have hsum :
      (∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) ≤
        2 * ∑ i : I,
          FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) := by
    calc
      (∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) ≤
          ∑ i : I,
            2 * FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
              (fun b => (Q i).condFst b) := by
            exact Finset.sum_le_sum (by
              intro i _hi
              exact hpoint i)
      _ = 2 * ∑ i : I,
            FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
              (fun b => (Q i).condFst b) := by
            rw [Finset.mul_sum]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    (∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) /
        (Fintype.card I : ℝ) ≤
      (2 * ∑ i : I,
          FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      2 * ((∑ i : I,
          FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 2 * (13 * β) := by
        exact mul_le_mul_of_nonneg_left hfiber (by norm_num)
    _ = 26 * β := by
        ring

/-- The same bound `26β` as
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fixedBranchTv_le`, with `P_i | V_i = b`
replaced by the unconditioned law of `(E_i, (A, R_{-i}))`, which equals it by
`edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_fixedBranchTv_le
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
      26 * β := by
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
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfixed :
      ((∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) /
          (Fintype.card I : ℝ)) ≤
        26 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fixedBranchTv_le
        n σ S hβ hsmall hS hsize hdense b
  have hpoint :
      ∀ i : I,
        FDist.tv
            (μ.map fun rv =>
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv))
            ((Q i).condFst b) =
          FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
    intro i
    have htrue :=
      G.edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq
        n σ S hS i.1 b
    exact (by
      simpa [μ, P] using
        (congrArg (fun ν => FDist.tv ν ((Q i).condFst b)) htrue).symm)
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        ((Q i).condFst b)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I, FDist.tv ((P i).condFst b) ((Q i).condFst b)) /
        (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact hpoint i
    _ ≤ 26 * β := hfixed

end

end

end Games.Rao
