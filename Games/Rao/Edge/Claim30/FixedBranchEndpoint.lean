import Games.Rao.Edge.Claim30.AverageBaseReplacement

/-!
# Claim 30 of Rao for one value of `V_i`, with the endpoint drawn from `q`

This file derives, for each fixed value `V_i = b` of the mask bit, the endpoint form of Claim 30 of
Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, from the version averaged
over `V_i`
(`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_branchWeightedTv_le`,
constant `14β`). Fixing one value of a fair bit loses a factor `2`, giving `28β` for the total
variation (TV) distance.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- For a nonnegative `T : ι → Bool → ℝ` and any `b`, `∑ i, T i b` is at most twice the sum over
`i` of the fair-coin average `∑ c, Pr[c] · T i c`, since each value of a fair bit has mass
`1/2`. -/
theorem _root_.Games.EdgeProjectionGame.sum_fixedBool_le_two_sum_edgeRaoFairBool
    {ι : Type*} [Fintype ι]
    (T : ι → Bool → ℝ) (b : Bool)
    (hT : ∀ i c, 0 ≤ T i c) :
    (∑ i : ι, T i b) ≤
      2 * ∑ i : ι, ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * T i c := by
  calc
    (∑ i : ι, T i b) ≤
        ∑ i : ι, 2 * ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * T i c := by
      exact Finset.sum_le_sum (by
        intro i _hi
        rw [Fintype.sum_bool]
        rw [edgeRaoFairBool_real_p true, edgeRaoFairBool_real_p false]
        cases b <;> nlinarith [hT i true, hT i false])
    _ =
        2 * ∑ i : ι, ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * T i c := by
      rw [Finset.mul_sum]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Claim 30 for one value `V_i = b`, in endpoint form. Assume `0 < β < 1/18` and the hypotheses
of Lemma 17. Let `t` be the endpoint revealed when `V_i = b` (`X_i` if `b = true`, `Y_i` if
`b = false`). Compare `Pbase i b`, which draws `t` from the unconditioned law of `q` and then
`(A, R_{-i})` from its law given `t` on the source conditioned on winning `S`, with the product law
`Q_i | V_i = b` mapped to `(t, (A, R_{-i}))`. The average over `i ∉ S` of their TV distance is at
most `28β`, twice the `14β` of the version averaged over `V_i`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_fixedBranchTv_le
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
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
          fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
        let Paper : ((Fin n → E) × (Fin n → Bool)) →
            (Fin n → Option A) × EdgeRaoR G n :=
          fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
        let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
          fun t => FDist.condLawGiven μ EndpointVar Paper t
        (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
    ((∑ i : I,
      FDist.tv (Pbase i b)
        (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      28 * β := by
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
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
        fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
      let Paper : ((Fin n → E) × (Fin n → Bool)) →
          (Fin n → Option A) × EdgeRaoR G n :=
        fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
      let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
        fun t => FDist.condLawGiven μ EndpointVar Paper t
      (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
  let Qend : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b => ((Q i).condFst b).map fun z => (endpoint b z.1, z.2)
  let totalTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Qend i b)
  have hweighted :
      ((∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * totalTv i c) /
          (Fintype.card I : ℝ)) ≤
        14 * β := by
    simpa [μ, Xvar, I, endpoint, Q, Pbase, Qend, totalTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_branchWeightedTv_le
        n σ S hβ hsmall hS hsize hdense
  have hsum :
      (∑ i : I, totalTv i b) ≤
        2 * ∑ i : I, ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * totalTv i c :=
    sum_fixedBool_le_two_sum_edgeRaoFairBool totalTv b (by
      intro i c
      exact FDist.tv_nonneg (Pbase i c) (Qend i c))
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I,
      FDist.tv (Pbase i b)
        (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, totalTv i b) / (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (2 * (∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * totalTv i c)) /
          (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      2 *
        (((∑ i : I, ∑ c : Bool,
          (edgeRaoFairBool.p c : ℝ) * totalTv i c)) /
            (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 2 * (14 * β) := by
        exact mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ = 28 * β := by
        ring

end

end

end Games.Rao
