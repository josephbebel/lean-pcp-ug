import Games.Rao.Edge.Claim30.Product

/-!
# Claim 30 of Rao for the printed variable `(E_i, A, R_{-i})`

This file takes the comparison, on the source conditioned on winning `S`, between the true law of
the target edge `E_i` and its product resampling over each fiber of the full public variable
`(R, A)` (`avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le`), and maps it to
the variable `(E_i, A, R_{-i})` printed in Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, in which the mask bit `V_i` of the target coordinate is erased. It then keeps
`V_i` as a separate first component, shows that the true and product laws have the same `V_i`
marginal, and rewrites the bound as an average over `V_i` of the total variation (TV) distances
between the laws conditioned on `V_i = b`. All bounds are `13β` on average over `i ∉ S`, under
`0 < β < 1/18` and the hypotheses of Lemma 17.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω F Z T : Type*}
variable [Fintype Ω] [Fintype F] [Fintype Z] [Fintype T]

/-- Disintegrating `μ` along `Fine` and then applying `φ` to the pair `(Fine, Zvar)` gives the
image of `μ` under `ω ↦ φ (Fine ω) (Zvar ω)`. -/
theorem _root_.Probability.FDist.bind_condLawGiven_map_pair_eq_map
    (μ : FDist Ω) (Fine : Ω → F) (Zvar : Ω → Z) [Nonempty Z]
    (φ : F → Z → T) :
    (μ.map Fine).bind (fun f => (FDist.condLawGiven μ Fine Zvar f).map fun z => φ f z) =
      μ.map fun ω => φ (Fine ω) (Zvar ω) := by
  classical
  let J : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  calc
    (μ.map Fine).bind (fun f => (FDist.condLawGiven μ Fine Zvar f).map fun z => φ f z)
        =
      (J.map Prod.fst).bind (fun f => (J.condFst f).map fun z => φ f z) := by
        rw [← hJfst]
        rfl
    _ =
      ((J.map Prod.fst).bind (fun f => (J.condFst f).map fun z => (f, z))).map
        (fun p => φ p.1 p.2) := by
          symm
          rw [FDist.map_bind]
          congr
          funext f
          rw [FDist.map_map]
    _ = J.map (fun p => φ p.1 p.2) := by
          rw [FDist.bind_fst_condFst J]
    _ = μ.map fun ω => φ (Fine ω) (Zvar ω) := by
          dsimp [J]
          rw [FDist.map_map]

end

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Corollary 27 for the printed variable. Under `0 < β < 1/18` and the hypotheses of Lemma 17, the
average over `i ∉ S` of the TV distance between the law of `(E_i, (A, R_{-i}))` on the source
conditioned on winning `S` and the product law `Lprod i`, which draws `(R, A)` from that source and
resamples `E_i` from `q × fair coin` given the public view of coordinate `i`, is at most `13β`.

It is the image under a deterministic map of
`avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le`, which compares the same
laws with the full public variable in place of `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_paperARMinus_productTargetTv_le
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
        G.rawWinsOnProb n σ S) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)) ≤
      13 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
  let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    (μ.map Xvar).bind fun x => (Lfull x i).map fun e =>
      (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)
  have hfull :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
          ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, Kfull, Lfull] using
      G.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le
        n σ S hβ hsmall hS hsize hdense
  have hmapped :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
        (Lprod i)
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv, Lprod]
      exact FDist.tv_bind_kernel_map_le_packed
        (μ.map Xvar) (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e => (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i :=
      Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 13 * β := by
            simpa [mappedTv, packedTv] using hfull
  have htrue :
      ∀ i : I,
        (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)) =
          μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
    intro i
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i.1
    have hbind :=
      FDist.bind_condLawGiven_map_pair_eq_map
        μ Xvar Evar
        (fun x e => (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    calc
      (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          =
        μ.map fun rv =>
          (Evar rv, G.edgeRaoPaperARMinusOfFullPublic S i.1 (Xvar rv)) := by
            simpa [Kfull, Evar] using hbind
      _ =
        μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
            apply FDist.ext
            intro z
            rw [FDist.map_apply, FDist.map_apply]
            apply FDist.probNNReal_congr
            intro rv
            dsimp [Xvar, Evar]
            rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [htrue i]
    _ ≤ 13 * β := hmapped

/-- The bound `13β` of `avgOutside_edgeRaoConditionedSource_paperARMinus_productTargetTv_le` with
the mask bit `V_i` of the target coordinate kept as a separate first component of both laws, while
`R_{-i}` remains the printed variable with `V_i` erased. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le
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
        G.rawWinsOnProb n σ S) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let Lprod : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
        (Lprod i)) /
        (Fintype.card I : ℝ)) ≤
      13 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
  let Lprod : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x => (Lfull x i).map fun e =>
      ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
        (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfull :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
          ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, Kfull, Lfull] using
      G.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le
        n σ S hβ hsmall hS hsize hdense
  have hmapped :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
        (Lprod i)
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv, Lprod]
      exact FDist.tv_bind_kernel_map_le_packed
        (μ.map Xvar) (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i :=
      Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 13 * β := by
            simpa [mappedTv, packedTv] using hfull
  have htrue :
      ∀ i : I,
        (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))) =
          μ.map fun rv =>
            ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)) := by
    intro i
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i.1
    have hbind :=
      FDist.bind_condLawGiven_map_pair_eq_map
        μ Xvar Evar
        (fun x e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
    calc
      (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          =
        μ.map fun rv =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 (Xvar rv)).2.mask i.1,
            (Evar rv, G.edgeRaoPaperARMinusOfFullPublic S i.1 (Xvar rv))) := by
            simpa [Kfull, Evar] using hbind
      _ =
        μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)) := by
            apply FDist.ext
            intro z
            rw [FDist.map_apply, FDist.map_apply]
            apply FDist.probNNReal_congr
            intro rv
            dsimp [Xvar, Evar]
            rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
            rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
        (Lprod i)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          (Lprod i)) /
          (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [htrue i]
    _ ≤ 13 * β := hmapped

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The true law and the product law of `(V_i, E_i, (A, R_{-i}))` on the source conditioned on
winning `S` have the same marginal law of `V_i`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_fst_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv))
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    P.map Prod.fst = Q.map Prod.fst := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let BranchFull : EdgeRaoFullR G n × (Fin n → Option A) → Bool :=
    fun x => (G.edgeRaoARMinusOfFullPublic S i x).2.mask i
  let BranchSource : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    μ.map fun rv =>
      (BranchSource rv,
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv))
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (BranchFull x, (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hP : P.map Prod.fst = μ.map BranchSource := by
    dsimp [P, BranchSource]
    rw [FDist.map_map]
  have hQ : Q.map Prod.fst = (μ.map Xvar).map BranchFull := by
    calc
      Q.map Prod.fst =
        (μ.map Xvar).bind fun x =>
          ((((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
                (BranchFull x, (e, G.edgeRaoPaperARMinusOfFullPublic S i x))).map
              Prod.fst := by
          dsimp [Q]
          rw [FDist.map_bind]
      _ =
        (μ.map Xvar).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun _e => BranchFull x := by
          congr
          funext x
          rw [FDist.map_map]
      _ =
        (μ.map Xvar).bind fun x => FDist.pure (BranchFull x) := by
          congr
          funext x
          rw [FDist.map_const]
      _ = (μ.map Xvar).map BranchFull := by
          rw [FDist.bind_pure_comp]
  have hbranch : (μ.map Xvar).map BranchFull = μ.map BranchSource := by
    calc
      (μ.map Xvar).map BranchFull = μ.map (fun rv => BranchFull (Xvar rv)) := by
        rw [FDist.map_map]
      _ = μ.map BranchSource := by
        apply FDist.ext
        intro b
        rw [FDist.map_apply, FDist.map_apply]
        apply FDist.probNNReal_congr
        intro rv
        dsimp [BranchFull, BranchSource, Xvar]
        rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
  change P.map Prod.fst = Q.map Prod.fst
  rw [hP, hQ, hbranch]

/-- Claim 30 as an average over `V_i`: under `0 < β < 1/18` and the hypotheses of Lemma 17, the
average over `i ∉ S` of `∑_b Pr[V_i = b] · tv(P_i | V_i = b, Q_i | V_i = b)` is at most `13β`,
where `P_i` and `Q_i` are the true and product laws of `(V_i, E_i, (A, R_{-i}))`. Since the two
laws have the same `V_i` marginal, this sum is the TV distance bounded in
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le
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
        G.rawWinsOnProb n σ S) :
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
    ((∑ i : I,
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      13 * β := by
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
  have htv :
      ((∑ i : I, FDist.tv (P i) (Q i)) / (Fintype.card I : ℝ)) ≤ 13 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le
        n σ S hβ hsmall hS hsize hdense
  have hpoint :
      ∀ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) =
          FDist.tv (P i) (Q i) := by
    intro i
    have hfst : (P i).map Prod.fst = (Q i).map Prod.fst := by
      simpa [μ, Xvar, I, P, Q] using
        G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_fst_marginal_eq
          n σ S hS i.1
    exact (FDist.tv_eq_fiberTv_condFst_of_map_fst_eq (P i) (Q i) hfst).symm
  calc
    (∑ i : I,
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I, FDist.tv (P i) (Q i)) / (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact hpoint i
    _ ≤ 13 * β := htv

end

end

end Games.Rao
