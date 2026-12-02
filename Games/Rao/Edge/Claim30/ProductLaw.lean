import Games.Rao.Edge.Claim30.Endpoint

/-!
# Marginals of the product law in Rao's Claim 30

In the comparison behind Claim 30 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, the product law `Q_i` draws `(R, A)` from the source conditioned on winning
`S` and resamples only the target edge `E_i`. This file proves the resulting exact identities:
forgetting the resampled edge, `Q_i` has the same law of `(V_i, (A, R_{-i}))` as the true source,
the same law of `(A, R_{-i})`, and, after conditioning on `V_i = b`, still the law of `(A, R_{-i})`
under the source.
-/

namespace Games.Rao

noncomputable section

section
open Probability

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

/-- For a joint law `J` on `α × β` and a map `φ : β → γ`, conditioning on the first coordinate
`a` commutes with applying `φ` to the second coordinate, when `a` has positive mass. -/
theorem _root_.Probability.FDist.condFst_map_snd_eq_map_condFst
    [DecidableEq α] [DecidableEq γ] [Nonempty β] [Nonempty γ]
    (J : FDist (α × β)) (φ : β → γ) (a : α)
    (ha : (J.map Prod.fst).p a ≠ 0) :
    (J.condFst a).map φ =
      ((J.map fun z => (z.1, φ z.2)).condFst a) := by
  classical
  let Jφ : FDist (α × γ) := J.map fun z => (z.1, φ z.2)
  have hfst : (Jφ.map Prod.fst).p a = (J.map Prod.fst).p a := by
    dsimp [Jφ]
    rw [FDist.map_map]
  have hJφa : (Jφ.map Prod.fst).p a ≠ 0 := by
    rw [hfst]
    exact ha
  apply FDist.ext
  intro c
  have hleft :
      (J.condFst a).probNNReal (fun b => φ b = c) =
        J.probNNReal (fun z : α × β => (z.1, φ z.2) = (a, c)) /
          (J.map Prod.fst).p a := by
    calc
      (J.condFst a).probNNReal (fun b => φ b = c) =
          (∑ b : β,
            if φ b = c then J.p (a, b) / (J.map Prod.fst).p a else 0) := by
          unfold FDist.probNNReal
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases hbc : φ b = c
          · simp [hbc, FDist.condFst_apply_of_marginal_ne_zero J a ha b]
          · simp [hbc]
      _ =
          (∑ b : β, if φ b = c then J.p (a, b) else 0) /
            (J.map Prod.fst).p a := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases hbc : φ b = c <;> simp [hbc]
      _ =
          J.probNNReal (fun z : α × β => (z.1, φ z.2) = (a, c)) /
            (J.map Prod.fst).p a := by
          congr 1
          unfold FDist.probNNReal
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ha' hne
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ a))
  calc
    ((J.condFst a).map φ).p c =
        (J.condFst a).probNNReal (fun b => φ b = c) := by
        rw [FDist.map_apply]
    _ =
        J.probNNReal (fun z : α × β => (z.1, φ z.2) = (a, c)) /
          (J.map Prod.fst).p a := hleft
    _ =
        Jφ.p (a, c) / (Jφ.map Prod.fst).p a := by
        rw [FDist.map_apply (μ := J) (f := fun z : α × β => (z.1, φ z.2)) (b := (a, c))]
        rw [hfst]
    _ = (Jφ.condFst a).p c := by
        rw [FDist.condFst_apply_of_marginal_ne_zero Jφ a hJφa c]

end

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The product law `Q_i` and the source conditioned on winning `S` have the same law of
`(V_i, (A, R_{-i}))`: `Q_i` differs from the true law only in the resampled target edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_branchPaper_marginal_eq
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
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    Q.map (fun z => (z.1, z.2.2)) =
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
          G.edgeRaoPaperARMinusVar n σ S i rv) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let BranchFull : EdgeRaoFullR G n × (Fin n → Option A) → Bool :=
    fun x => (G.edgeRaoARMinusOfFullPublic S i x).2.mask i
  let PaperFull : EdgeRaoFullR G n × (Fin n → Option A) →
      (Fin n → Option A) × EdgeRaoR G n :=
    fun x => G.edgeRaoPaperARMinusOfFullPublic S i x
  let BranchSource : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let PaperSource : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    fun rv => G.edgeRaoPaperARMinusVar n σ S i rv
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (BranchFull x, (e, PaperFull x))
  have hQ :
      Q.map (fun z => (z.1, z.2.2)) =
        (μ.map Xvar).map fun x => (BranchFull x, PaperFull x) := by
    calc
      Q.map (fun z => (z.1, z.2.2)) =
          (μ.map Xvar).bind fun x =>
            ((((G.q.prod edgeRaoFairBool).map fun ev =>
              (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
                (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
                  (BranchFull x, (e, PaperFull x))).map fun z => (z.1, z.2.2) := by
            dsimp [Q]
            rw [FDist.map_bind]
      _ =
          (μ.map Xvar).bind fun x =>
            (((G.q.prod edgeRaoFairBool).map fun ev =>
              (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
                (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun _e =>
                  (BranchFull x, PaperFull x) := by
            congr
            funext x
            rw [FDist.map_map]
      _ =
          (μ.map Xvar).bind fun x => FDist.pure (BranchFull x, PaperFull x) := by
            congr
            funext x
            rw [FDist.map_const]
      _ = (μ.map Xvar).map fun x => (BranchFull x, PaperFull x) := by
            rw [FDist.bind_pure_comp]
  have hsource :
      (μ.map Xvar).map (fun x => (BranchFull x, PaperFull x)) =
        μ.map fun rv => (BranchSource rv, PaperSource rv) := by
    calc
      (μ.map Xvar).map (fun x => (BranchFull x, PaperFull x)) =
          μ.map fun rv => (BranchFull (Xvar rv), PaperFull (Xvar rv)) := by
          rw [FDist.map_map]
      _ = μ.map fun rv => (BranchSource rv, PaperSource rv) := by
          apply FDist.ext
          intro z
          rw [FDist.map_apply, FDist.map_apply]
          apply FDist.probNNReal_congr
          intro rv
          dsimp [BranchFull, PaperFull, BranchSource, PaperSource, Xvar]
          rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
          rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
  change Q.map (fun z => (z.1, z.2.2)) =
    μ.map fun rv => (BranchSource rv, PaperSource rv)
  rw [hQ, hsource]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The product law `Q_i` and the source conditioned on winning `S` have the same law of
`(A, R_{-i})`; this is the marginal of
`edgeRaoConditionedSource_branchPaperARMinus_productTarget_branchPaper_marginal_eq`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_paper_marginal_eq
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
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    Q.map (fun z => z.2.2) =
      μ.map fun rv => G.edgeRaoPaperARMinusVar n σ S i rv := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hbranchPaper :=
    G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_branchPaper_marginal_eq
      n σ S hS i
  calc
    Q.map (fun z => z.2.2) =
        (Q.map (fun z => (z.1, z.2.2))).map Prod.snd := by
          rw [FDist.map_map]
    _ =
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
            G.edgeRaoPaperARMinusVar n σ S i rv)).map Prod.snd := by
          rw [hbranchPaper]
    _ = μ.map fun rv => G.edgeRaoPaperARMinusVar n σ S i rv := by
          rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- For each `b`, the law of `(A, R_{-i})` under the product law `Q_i` conditioned on `V_i = b`
equals the law of `(A, R_{-i})` under the source conditioned on winning `S` (with no condition on
`V_i`). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_fixedBranch_paper_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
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
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    (Q.condFst b).map Prod.snd =
      μ.map fun rv => G.edgeRaoPaperARMinusVar n σ S i rv := by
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
  let BranchSource : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let PaperSource : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    fun rv => G.edgeRaoPaperARMinusVar n σ S i rv
  let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    μ.map fun rv =>
      (BranchSource rv,
        (edgeRaoTargetEdge (E := E) i rv, PaperSource rv))
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hPbase : P.map Prod.fst = edgeRaoFairBool := by
    calc
      P.map Prod.fst = μ.map BranchSource := by
          dsimp [P, BranchSource]
          rw [FDist.map_map]
      _ = edgeRaoFairBool := by
          simpa [μ, BranchSource] using
            G.edgeRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i
  have hfst : P.map Prod.fst = Q.map Prod.fst := by
    simpa [μ, Xvar, P, Q, BranchSource, PaperSource] using
      G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_fst_marginal_eq
        n σ S hS i
  have hQbase : Q.map Prod.fst = edgeRaoFairBool := by
    rw [← hfst, hPbase]
  have hQb : (Q.map Prod.fst).p b ≠ 0 := by
    rw [hQbase]
    unfold edgeRaoFairBool
    simp [FDist.uniform_apply]
  have hbranchPaper :
      Q.map (fun z => (z.1, z.2.2)) =
        μ.map fun rv => (BranchSource rv, PaperSource rv) := by
    simpa [μ, Xvar, Q, BranchSource, PaperSource] using
      G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_branchPaper_marginal_eq
        n σ S hS i
  have hbranch : μ.probNNReal (fun rv => BranchSource rv = b) ≠ 0 := by
    simpa [μ, BranchSource] using
      G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b
  have htrueCond :
      ((μ.map fun rv => (BranchSource rv, PaperSource rv)).condFst b) =
        μ.map PaperSource := by
    have hpair :
        μ.map (fun rv => (PaperSource rv, BranchSource rv)) =
          (μ.map PaperSource).prod edgeRaoFairBool := by
      have hfun :
          (fun rv : (Fin n → E) × (Fin n → Bool) =>
              (PaperSource rv, BranchSource rv)) =
            fun rv => (PaperSource rv, edgeRaoTargetMask (E := E) i rv) := by
        funext rv
        dsimp [PaperSource, BranchSource]
        rw [G.edgeRaoARMinusVar_targetMask n σ S i rv]
        simp [edgeRaoTargetMask]
      rw [hfun]
      simpa [μ, PaperSource] using
        G.edgeRaoConditionedSource_paperARMinus_targetMask_marginal n σ S hS i
    have hfair : edgeRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
      unfold edgeRaoFairBool FDist.probNNReal
      simp [FDist.uniform_apply]
    have hcond :
        ((μ.cond (fun rv => BranchSource rv = b) hbranch).map PaperSource) =
          μ.map PaperSource := by
      exact
        FDist.cond_map_pair_snd_event_map_fst_of_eq_prod
          μ (μ.map PaperSource) edgeRaoFairBool PaperSource BranchSource b
          hpair hbranch hfair
    calc
      ((μ.map fun rv => (BranchSource rv, PaperSource rv)).condFst b) =
          ((μ.cond (fun rv => BranchSource rv = b) hbranch).map PaperSource) := by
          simpa using
            FDist.condFst_map_pair_left_eq_cond_map μ BranchSource PaperSource b hbranch
      _ = μ.map PaperSource := hcond
  calc
    (Q.condFst b).map Prod.snd =
        ((Q.map fun z => (z.1, z.2.2)).condFst b) := by
        exact FDist.condFst_map_snd_eq_map_condFst Q Prod.snd b hQb
    _ = ((μ.map fun rv => (BranchSource rv, PaperSource rv)).condFst b) := by
        rw [hbranchPaper]
    _ = μ.map PaperSource := htrueCond

end

end

end Games.Rao
