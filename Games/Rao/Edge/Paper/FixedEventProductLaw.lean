import Games.Rao.Edge.Paper.FixedEventSharp
import Probability.FDist.BindAssoc

/-!
# Claim 30 for `(A, R_{-i})`: identifying the product target law

This file proves the instance `instRaoPaperFixedEventSmallSupportTvProductLaw` of the class
`RaoPaperFixedEventSmallSupportTv`, that is, Claim 30 of Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, for the variable `(A, R_{-i})` under the source conditioned on
`W_S`: for `0 < β < 1/18` and under the hypotheses of the Main Lemma, the conditional-fiber TV
distance of `(A, R_{-i})` (target edge versus one endpoint) averages to at most `10β` over `i ∉ S`,
for each endpoint (the class asks for `18β`).

The bound comes from the TV estimate of `Games.Rao.Edge.Paper.FixedEventSharp`, which is stated for
a "mixed" target law: sample the target endpoint, resample an edge of `q` with that endpoint, then
sample `(A, R_{-i})` from its law given the new edge's endpoint. The work here is to identify this
law with the "product target" law, obtained by sampling the public variable `(R, A)` under `W_S`
and then a replacement edge at coordinate `i` from `q × fair` given the public value at `i`, after
conditioning on the mask bit `V_i`. The first part of the file proves the finite-distribution
identities used for this (conditioning a bind on a variable of the outer sample, independence of a
mask bit, disintegration of a bind over a pair).
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

/-- If the first coordinate of a bound joint law depends only on the outer sample, conditioning
the joint law on that coordinate being `b` is the same as conditioning the outer law on
`Branch a = b` and then binding the same kernel. In Claim 30 the kernel samples the replacement
edge and the outer sample determines the mask bit `V_i`. -/
theorem _root_.Probability.FDist.condFst_bind_outer_branch_eq_cond_bind
    [DecidableEq β] [DecidableEq γ] [Nonempty γ]
    (ρ : FDist α) (Branch : α → β) (K : α → FDist γ) (b : β)
    (hb : ρ.probNNReal (fun a => Branch a = b) ≠ 0) :
    ((ρ.bind fun a => (K a).map fun z => (Branch a, z)).condFst b) =
      (ρ.cond (fun a => Branch a = b) hb).bind K := by
  classical
  let J : FDist (β × γ) := ρ.bind fun a => (K a).map fun z => (Branch a, z)
  have hmap_point :
      ∀ a z,
        ((K a).map fun z' => (Branch a, z')).p (b, z) =
          if Branch a = b then (K a).p z else 0 := by
    intro a z
    by_cases hab : Branch a = b
    · rw [FDist.map_apply]
      unfold FDist.probNNReal
      rw [Finset.sum_eq_single z]
      · simp [hab]
      · intro z' _hz' hz'
        have hpair : (Branch a, z') ≠ (b, z) := by
          intro hp
          exact hz' (Prod.ext_iff.mp hp).2
        simp [hpair]
      · intro hz
        simp at hz
    · rw [FDist.map_apply]
      unfold FDist.probNNReal
      rw [Finset.sum_eq_zero]
      · simp [hab]
      · intro z' _hz'
        have hpair : (Branch a, z') ≠ (b, z) := by
          intro hp
          exact hab (Prod.ext_iff.mp hp).1
        simp [hpair]
  have hJmarg :
      (J.map Prod.fst).p b = ρ.probNNReal (fun a => Branch a = b) := by
    have hmap : J.map Prod.fst = ρ.map Branch := by
      calc
        J.map Prod.fst =
            ρ.bind fun a => ((K a).map fun z => (Branch a, z)).map Prod.fst := by
              dsimp [J]
              rw [FDist.map_bind]
        _ = ρ.bind fun a => FDist.pure (Branch a) := by
              congr
              funext a
              calc
                ((K a).map fun z => (Branch a, z)).map Prod.fst =
                    (K a).map (fun _ => Branch a) := by
                      rw [FDist.map_map]
                _ = FDist.pure (Branch a) := by
                      rw [FDist.map_const]
        _ = ρ.map Branch := by
              rw [FDist.bind_pure_comp]
    rw [hmap, FDist.map_apply]
  have hJne : (J.map Prod.fst).p b ≠ 0 := by
    rw [hJmarg]
    exact hb
  apply FDist.ext
  intro z
  rw [FDist.condFst_apply_of_marginal_ne_zero J b hJne z]
  rw [FDist.bind_apply]
  dsimp [J]
  rw [FDist.bind_apply]
  rw [show
      ((ρ.bind fun a => (K a).map fun z' => (Branch a, z')).map Prod.fst).p b =
        ρ.probNNReal (fun a => Branch a = b) by
      simpa [J] using hJmarg]
  have hnum :
      (∑ a, ρ.p a * ((K a).map fun z' => (Branch a, z')).p (b, z)) =
        ∑ a, if Branch a = b then ρ.p a * (K a).p z else 0 := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [hmap_point a z]
    by_cases hab : Branch a = b <;> simp [hab]
  rw [hnum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hab : Branch a = b
  · simp [hab]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl
  · simp [hab]

/-- If a variable `Branch` is independent of a pair `(C, Z)`, conditioning on `Branch = b` does not
change the joint law obtained by applying a kernel that depends only on `C` and keeping `Z`. In
Claim 30 the kernel is the edge law of the base game given a visible endpoint. -/
theorem _root_.Probability.FDist.cond_branch_bind_kernel_of_pair_branch_independent
    {Ω C Z F B : Type*}
    [Fintype Ω] [Fintype C] [Fintype Z] [Fintype F] [Fintype B]
    [DecidableEq C] [DecidableEq Z] [DecidableEq B]
    (μ : FDist Ω) (Cvar : Ω → C) (Zvar : Ω → Z) (Branch : Ω → B)
    (ξ : FDist B) (b : B)
    (hjoint :
      μ.map (fun ω => ((Cvar ω, Zvar ω), Branch ω)) =
        (μ.map fun ω => (Cvar ω, Zvar ω)).prod ξ)
    (hbranch : μ.probNNReal (fun ω => Branch ω = b) ≠ 0)
    (hξ : ξ.probNNReal (fun x => x = b) ≠ 0)
    (K : C → FDist F) :
    ((μ.cond (fun ω => Branch ω = b) hbranch).bind fun ω =>
        (K (Cvar ω)).map fun f => (f, Zvar ω)) =
      (μ.map fun ω => (Cvar ω, Zvar ω)).bind fun cz =>
        (K cz.1).map fun f => (f, cz.2) := by
  classical
  have hcond :
      ((μ.cond (fun ω => Branch ω = b) hbranch).map fun ω => (Cvar ω, Zvar ω)) =
        μ.map fun ω => (Cvar ω, Zvar ω) := by
    exact
      FDist.cond_map_pair_snd_event_map_fst_of_eq_prod
        μ (μ.map fun ω => (Cvar ω, Zvar ω)) ξ
        (fun ω => (Cvar ω, Zvar ω)) Branch b hjoint hbranch hξ
  calc
    ((μ.cond (fun ω => Branch ω = b) hbranch).bind fun ω =>
        (K (Cvar ω)).map fun f => (f, Zvar ω)) =
      ((μ.cond (fun ω => Branch ω = b) hbranch).map fun ω => (Cvar ω, Zvar ω)).bind
        fun cz => (K cz.1).map fun f => (f, cz.2) := by
        rw [FDist.bind_map_eq_bind_comp]
    _ =
      (μ.map fun ω => (Cvar ω, Zvar ω)).bind fun cz =>
        (K cz.1).map fun f => (f, cz.2) := by
        rw [hcond]

/-- Swapping the order of two independent finite binds gives the same pair law. -/
theorem _root_.Probability.FDist.bind_comm_map_pair
    {Z F : Type*} [Fintype Z] [Fintype F]
    (ν : FDist Z) (κ : FDist F) :
    (ν.bind fun z => κ.map fun f => (f, z)) =
      κ.bind fun f => ν.map fun z => (f, z) := by
  classical
  apply FDist.ext
  intro y
  rw [FDist.bind_apply, FDist.bind_apply]
  calc
    (∑ z, ν.p z * (κ.map fun f => (f, z)).p y) =
        ν.p y.2 * κ.p y.1 := by
      rw [Finset.sum_eq_single y.2]
      · rw [FDist.pair_left_map_apply_self]
      · intro z _hz hz
        rw [FDist.pair_left_map_apply_of_right_ne κ y.1 hz]
        simp
      · intro hz
        simp at hz
    _ = κ.p y.1 * ν.p y.2 := by
      rw [mul_comm]
    _ = (∑ f, κ.p f * (ν.map fun z => (f, z)).p y) := by
      rw [Finset.sum_eq_single y.1]
      · rw [FDist.pair_right_map_apply_self]
      · intro f _hf hf
        rw [FDist.pair_right_map_apply_of_left_ne ν hf y.2]
        simp
      · intro hf
        simp at hf

/-- Binding a kernel that depends on the first coordinate of a pair can be disintegrated over
the first marginal and the conditional second-coordinate fibers. -/
theorem _root_.Probability.FDist.bind_pair_kernel_eq_fst_bind_kernel_condFst
    {C Z F : Type*} [Fintype C] [Fintype Z] [Fintype F] [Nonempty Z]
    (J : FDist (C × Z)) (K : C → FDist F) :
    (J.bind fun cz => (K cz.1).map fun f => (f, cz.2)) =
      (J.map Prod.fst).bind fun c =>
        (K c).bind fun f => (J.condFst c).map fun z => (f, z) := by
  classical
  calc
    (J.bind fun cz => (K cz.1).map fun f => (f, cz.2)) =
        ((J.map Prod.fst).bind fun c =>
          (J.condFst c).map fun z => (c, z)).bind
            fun cz => (K cz.1).map fun f => (f, cz.2) := by
        rw [FDist.bind_fst_condFst J]
    _ =
        (J.map Prod.fst).bind fun c =>
          ((J.condFst c).map fun z => (c, z)).bind
            fun cz => (K cz.1).map fun f => (f, cz.2) := by
        rw [FDist.bind_bind]
    _ =
        (J.map Prod.fst).bind fun c =>
          (J.condFst c).bind fun z => (K c).map fun f => (f, z) := by
        congr
        funext c
        rw [FDist.bind_map_eq_bind_comp]
    _ =
        (J.map Prod.fst).bind fun c =>
          (K c).bind fun f => (J.condFst c).map fun z => (f, z) := by
        congr
        funext c
        exact FDist.bind_comm_map_pair (J.condFst c) (K c)

/-- A positive coarse conditional law of `id` is supported on the selected coarse fiber. -/
theorem _root_.Probability.FDist.condLawGiven_id_apply_eq_zero_of_coarse_ne
    {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C] [Nonempty F]
    (base : FDist F) (Coarse : F → C) (c : C) (f : F)
    (hc : (base.map Coarse).p c ≠ 0)
    (hf : Coarse f ≠ c) :
    (FDist.condLawGiven base Coarse id c).p f = 0 := by
  classical
  let J : FDist (C × F) := base.map fun f => (Coarse f, id f)
  have hJfst : (J.map Prod.fst).p c = (base.map Coarse).p c := by
    dsimp [J]
    rw [FDist.map_map]
  have hJc : (J.map Prod.fst).p c ≠ 0 := by
    rw [hJfst]
    exact hc
  have hJpoint : J.p (c, f) = 0 := by
    dsimp [J]
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Finset.sum_eq_zero]
    intro f' _hf'
    have hpair : (Coarse f', id f') ≠ (c, f) := by
      intro hp
      have hff : f' = f := (Prod.ext_iff.mp hp).2
      have hc' : Coarse f' = c := (Prod.ext_iff.mp hp).1
      exact hf (by simpa [hff] using hc')
    by_cases hcf : Coarse f' = c
    · by_cases hff : f' = f
      · exact False.elim (hf (by simpa [hff] using hcf))
      · simp [hcf, hff]
    · simp [hcf]
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero J c hJc f]
  rw [hJpoint]
  simp

/-- Two binds are equal when their kernels agree on every positive-mass base atom. -/
theorem _root_.Probability.FDist.bind_eq_of_forall_pos
    {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (K L : α → FDist β)
    (h : ∀ a, μ.p a ≠ 0 → K a = L a) :
    μ.bind K = μ.bind L := by
  classical
  apply FDist.ext
  intro b
  rw [FDist.bind_apply, FDist.bind_apply]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hμ : μ.p a = 0
  · simp [hμ]
  · rw [h a hμ]

/-- Conditioning on an event cannot create new support after deterministic postprocessing. -/
theorem _root_.Probability.FDist.map_ne_zero_of_cond_map_ne_zero
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (f : α → β) (b : β)
    (hb : ((μ.cond E hE).map f).p b ≠ 0) :
    (μ.map f).p b ≠ 0 := by
  classical
  intro hbase
  have hsub :
      μ.probNNReal (fun a => E a ∧ f a = b) = 0 := by
    have hle :
        μ.probNNReal (fun a => E a ∧ f a = b) ≤
          μ.probNNReal (fun a => f a = b) :=
      μ.probNNReal_mono (by
        intro a ha
        exact ha.2)
    have hbaseProb : μ.probNNReal (fun a => f a = b) = 0 := by
      simpa [FDist.map_apply] using hbase
    exact le_antisymm (by simpa [hbaseProb] using hle) (zero_le)
  have hcond := FDist.cond_map_apply μ E hE f b
  rw [hsub] at hcond
  simp at hcond
  have hcondMap : ((μ.cond E hE).map f).p b = 0 := by
    simpa [FDist.map_apply] using hcond
  exact hb hcondMap

/-- Conditioning on a positive event cannot create new point support. -/
theorem _root_.Probability.FDist.point_ne_zero_of_cond_ne_zero
    {α : Type*} [Fintype α]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (a : α)
    (ha : (μ.cond E hE).p a ≠ 0) :
    μ.p a ≠ 0 := by
  classical
  by_cases hEa : E a
  · intro hzero
    have hcond : (μ.cond E hE).p a = 0 := by
      rw [FDist.cond_apply_of_mem μ E hE hEa]
      simp [hzero]
    exact ha hcond
  · have hcond : (μ.cond E hE).p a = 0 := by
      rw [FDist.cond_apply_of_not_mem μ E hE hEa]
    exact False.elim (ha hcond)

/-- Conditioning an independent `(fine, mask)` product on `(coarse fine, mask)` and then
forgetting the mask gives the same fine-fiber law as conditioning the fine marginal on the coarse
value alone. -/
theorem _root_.Probability.FDist.condFst_prod_coarse_right_eq_condLawGiven
    {F C M : Type*}
    [Fintype F] [Fintype C] [Fintype M]
    [DecidableEq F] [DecidableEq C] [DecidableEq M] [Nonempty F]
    (base : FDist F) (mask : FDist M) (Coarse : F → C) (c : C) (m : M)
    (hc : (base.map Coarse).p c ≠ 0) (hm : mask.p m ≠ 0) :
    (((base.prod mask).map fun fm => ((Coarse fm.1, fm.2), fm.1)).condFst (c, m)) =
      FDist.condLawGiven base Coarse id c := by
  classical
  let J : FDist ((C × M) × F) :=
    (base.prod mask).map fun fm => ((Coarse fm.1, fm.2), fm.1)
  let K : FDist (C × F) := base.map fun f => (Coarse f, id f)
  have hJfst :
      J.map Prod.fst = (base.map Coarse).prod mask := by
    dsimp [J]
    rw [FDist.map_map]
    calc
      (base.prod mask).map (fun a => (Coarse a.1, a.2)) =
          (base.map Coarse).prod (mask.map id) := by
            exact FDist.prod_map_pair base mask Coarse id
      _ = (base.map Coarse).prod mask := by
            rw [FDist.map_id]
  have hKfst : K.map Prod.fst = base.map Coarse := by
    dsimp [K]
    rw [FDist.map_map]
  have hJpos : (J.map Prod.fst).p (c, m) ≠ 0 := by
    rw [hJfst, FDist.prod_apply]
    exact mul_ne_zero hc hm
  have hKpos : (K.map Prod.fst).p c ≠ 0 := by
    rw [hKfst]
    exact hc
  have hJpoint : ∀ f, J.p ((c, m), f) = K.p (c, f) * mask.p m := by
    intro f
    by_cases hcf : Coarse f = c
    · have hJ :
          J.p ((c, m), f) = base.p f * mask.p m := by
        dsimp [J]
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_single (f, m)]
        · simp [FDist.prod_apply, hcf]
        · intro fm _hfm hne
          have hpair : ((Coarse fm.1, fm.2), fm.1) ≠ ((c, m), f) := by
            intro hp
            have hf : fm.1 = f := (Prod.ext_iff.mp hp).2
            have hm' : fm.2 = m := (Prod.ext_iff.mp (Prod.ext_iff.mp hp).1).2
            exact hne (Prod.ext hf hm')
          simp [hpair]
        · intro hmem
          simp at hmem
      have hK : K.p (c, f) = base.p f := by
        dsimp [K]
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_single f]
        · simp [hcf]
        · intro f' _hf' hne
          simp [hne]
        · intro hmem
          simp at hmem
      rw [hJ, hK]
    · have hJ : J.p ((c, m), f) = 0 := by
        dsimp [J]
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_zero]
        intro fm _hfm
        have hpair : ((Coarse fm.1, fm.2), fm.1) ≠ ((c, m), f) := by
          intro hp
          have hf : fm.1 = f := (Prod.ext_iff.mp hp).2
          have hc' : Coarse fm.1 = c := (Prod.ext_iff.mp (Prod.ext_iff.mp hp).1).1
          exact hcf (by simpa [hf] using hc')
        simp [hpair]
      have hK : K.p (c, f) = 0 := by
        dsimp [K]
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        rw [Finset.sum_eq_zero]
        intro f' _hf'
        by_cases hf : f' = f
        · subst f'
          simp [hcf]
        · simp [hf]
      rw [hJ, hK]
      simp
  apply FDist.ext
  intro f
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero J (c, m) hJpos f]
  rw [FDist.condFst_apply_of_marginal_ne_zero K c hKpos f]
  rw [hJpoint f, hJfst, hKfst, FDist.prod_apply]
  rw [mul_div_mul_right _ _ hm]

/-- A `(coarse, observable)` joint followed by a base conditional fine-edge fiber can be
reassociated as: first sample the mixed fine-edge base, then sample the observable from the
original coarse fiber.

The support hypothesis is the absolute-continuity condition needed to avoid fallback branches of
`condLawGiven`: every coarse atom used by `J` must have positive mass under `base.map Coarse`. -/
theorem _root_.Probability.FDist.pair_bind_condLawGiven_id_eq_mixed_bind_condFst
    {C Z F : Type*}
    [Fintype C] [Fintype Z] [Fintype F]
    [DecidableEq C] [DecidableEq F] [Nonempty Z] [Nonempty F]
    (J : FDist (C × Z)) (base : FDist F) (Coarse : F → C)
    (hpos : ∀ c, (J.map Prod.fst).p c ≠ 0 → (base.map Coarse).p c ≠ 0) :
    (J.bind fun cz => (FDist.condLawGiven base Coarse id cz.1).map fun f => (f, cz.2)) =
      ((J.map Prod.fst).bind fun c => FDist.condLawGiven base Coarse id c).bind fun f =>
        (J.condFst (Coarse f)).map fun z => (f, z) := by
  classical
  let K : C → FDist F := fun c => FDist.condLawGiven base Coarse id c
  calc
    (J.bind fun cz => (FDist.condLawGiven base Coarse id cz.1).map fun f => (f, cz.2)) =
        (J.map Prod.fst).bind fun c =>
          (K c).bind fun f => (J.condFst c).map fun z => (f, z) := by
        simpa [K] using FDist.bind_pair_kernel_eq_fst_bind_kernel_condFst J K
    _ =
        (J.map Prod.fst).bind fun c =>
          (K c).bind fun f => (J.condFst (Coarse f)).map fun z => (f, z) := by
        apply FDist.bind_eq_of_forall_pos
        intro c hc
        apply FDist.bind_eq_of_forall_pos
        intro f hf
        have hbase : (base.map Coarse).p c ≠ 0 := hpos c hc
        have hcf : Coarse f = c := by
          by_contra hne
          exact hf (FDist.condLawGiven_id_apply_eq_zero_of_coarse_ne base Coarse c f hbase hne)
        rw [hcf]
    _ =
      ((J.map Prod.fst).bind fun c => FDist.condLawGiven base Coarse id c).bind fun f =>
        (J.condFst (Coarse f)).map fun z => (f, z) := by
        rw [FDist.bind_bind]

end

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The product target law for `((A, R_{-i}), replacement edge)` with the mask bit `V_i` fixed to
`b`: since `V_i` is determined by the public variable, conditioning on `V_i = b` can be done on the
`W_S`-conditioned source before the replacement edge is sampled. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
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
    (Q.condFst b) =
      ((μ.cond
          (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
          (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b)).bind
        fun rv =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic
                (G.edgeRaoFullR n S rv.1 rv.2) i)).map fun e =>
                (e, G.edgeRaoPaperARMinusVar n σ S i rv)) := by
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
  let Branch : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let K : ((Fin n → E) × (Fin n → Bool)) →
      FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun rv =>
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic
          (G.edgeRaoFullR n S rv.1 rv.2) i)).map fun e =>
            (e, G.edgeRaoPaperARMinusVar n σ S i rv)
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b
  have hQ :
      Q = μ.bind fun rv => (K rv).map fun z => (Branch rv, z) := by
    calc
      Q =
          μ.bind fun rv =>
            (((G.q.prod edgeRaoFairBool).map fun ev =>
              (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
                (G.edgeRaoFullCoordPublicOfPublic (Xvar rv).1 i)).map fun e =>
                  ((G.edgeRaoARMinusOfFullPublic S i (Xvar rv)).2.mask i,
                    (e, G.edgeRaoPaperARMinusOfFullPublic S i (Xvar rv))) := by
            dsimp [Q]
            rw [FDist.bind_map_eq_bind_comp]
      _ =
          μ.bind fun rv => (K rv).map fun z => (Branch rv, z) := by
            congr
            funext rv
            dsimp [K, Branch, Xvar]
            rw [FDist.map_map]
            rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
            rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
  calc
    Q.condFst b =
        ((μ.bind fun rv => (K rv).map fun z => (Branch rv, z)).condFst b) := by
          rw [hQ]
    _ = (μ.cond (fun rv => Branch rv = b) hbranch).bind K := by
          exact FDist.condFst_bind_outer_branch_eq_cond_bind μ Branch K b hbranch

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The mask bit `V_i` is independent of the pair (endpoint of the target edge, `(A, R_{-i})`)
under the `W_S`-conditioned source, so after conditioning on `V_i = b`, any replacement-edge
kernel depending only on the endpoint gives the same mixed law as without the conditioning. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_condBranch_bind_coarseEndpointKernel_eq_pair_bind
    {C : Type*} [Fintype C] [DecidableEq C]
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : E → C) (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Paper : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoPaperARMinusVar n σ S i
    ((μ.cond
        (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
        (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b)).bind
      fun rv =>
        (FDist.condLawGiven G.q Coarse id (Coarse (Fine rv))).map fun e =>
          (e, Paper rv)) =
      (μ.map fun rv => (Coarse (Fine rv), Paper rv)).bind fun cz =>
        (FDist.condLawGiven G.q Coarse id cz.1).map fun e => (e, cz.2) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Paper : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Branch : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b
  have hfair : edgeRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold edgeRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  have hjoint :
      μ.map (fun rv => ((Coarse (Fine rv), Paper rv), Branch rv)) =
        (μ.map fun rv => (Coarse (Fine rv), Paper rv)).prod edgeRaoFairBool := by
    have hfun :
        (fun rv : (Fin n → E) × (Fin n → Bool) =>
            ((Coarse (Fine rv), Paper rv), Branch rv)) =
          fun rv => ((Coarse (Fine rv), Paper rv), edgeRaoTargetMask (E := E) i rv) := by
      funext rv
      dsimp [Branch, Fine]
      rw [G.edgeRaoARMinusVar_targetMask n σ S i rv]
      simp [edgeRaoTargetMask]
    rw [hfun]
    simpa [μ, Fine, Paper] using
      G.edgeRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
        n σ S hS i Coarse
  simpa [μ, Fine, Paper, Branch] using
    FDist.cond_branch_bind_kernel_of_pair_branch_independent
      μ
      (fun rv => Coarse (Fine rv))
      Paper
      Branch
      edgeRaoFairBool
      b
      hjoint
      hbranch
      hfair
      (fun c => FDist.condLawGiven G.q Coarse id c)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Every endpoint value `Coarse e` that the `W_S`-conditioned source gives positive mass also has
positive mass under `q.map Coarse`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_coarseTarget_support_le_q
    {C : Type*} [Fintype C] [DecidableEq C]
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : E → C) (c : C)
    (hc : ((G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => Coarse (edgeRaoTargetEdge (E := E) i rv))).p c ≠ 0) :
    (G.q.map Coarse).p c ≠ 0 := by
  classical
  let μE : FDist (Fin n → E) := G.conditionedEdgesOnWins n σ S hS
  have hsource :
      (G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => Coarse (edgeRaoTargetEdge (E := E) i rv)) =
        μE.map fun es => Coarse (es i) := by
    rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
    unfold edgeRaoTargetEdge
    exact
      FDist.prod_map_fst_fn
        (G.conditionedEdgesOnWins n σ S hS)
        (FDist.iid edgeRaoFairBool n)
        (fun es => Coarse (es i))
  have hcEdges : (μE.map fun es => Coarse (es i)).p c ≠ 0 := by
    simpa [hsource] using hc
  have hcCond :
      (((FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ S es) hS).map
        (fun es => Coarse (es i))).p c ≠ 0 := by
    simpa [μE, conditionedEdgesOnWins] using hcEdges
  have hbase :
      ((FDist.iid G.q n).map (fun es => Coarse (es i))).p c ≠ 0 :=
    FDist.map_ne_zero_of_cond_map_ne_zero
      (FDist.iid G.q n)
      (fun es => G.rawWinsOn n σ S es)
      hS
      (fun es => Coarse (es i))
      c
      hcCond
  have hmap :
      (FDist.iid G.q n).map (fun es => Coarse (es i)) =
        G.q.map Coarse := by
    calc
      (FDist.iid G.q n).map (fun es => Coarse (es i)) =
          ((FDist.iid G.q n).map fun es => es i).map Coarse := by
            rw [FDist.map_map]
      _ = G.q.map Coarse := by
            rw [FDist.iid_map_coord]
  simpa [hmap] using hbase

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rewrites the law obtained from the `W_S`-conditioned source by a replacement-edge kernel that
depends only on the target endpoint as the mixed endpoint-coarse target law appearing in the TV
estimate of `Games.Rao.Edge.Paper.FixedEventSharp`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_pair_bind_coarseEndpointKernel_eq_mixedProductTarget
    {C : Type*} [Fintype C] [DecidableEq C]
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Paper : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoPaperARMinusVar n σ S i
    ((μ.map fun rv => (Coarse (Fine rv), Paper rv)).bind fun cz =>
        (FDist.condLawGiven G.q Coarse id cz.1).map fun e => (e, cz.2)) =
      (((μ.map fun rv => Coarse (Fine rv)).bind fun c =>
        FDist.condLawGiven G.q Coarse id c).bind fun e =>
          (FDist.condLawGivenCoarse μ Fine Coarse Paper (Coarse e)).map fun ζ => (e, ζ)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Paper : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let J : FDist (C × ((Fin n → Option A) × EdgeRaoR G n)) :=
    μ.map fun rv => (Coarse (Fine rv), Paper rv)
  have hpos : ∀ c, (J.map Prod.fst).p c ≠ 0 → (G.q.map Coarse).p c ≠ 0 := by
    intro c hc
    have hcμ : (μ.map fun rv => Coarse (Fine rv)).p c ≠ 0 := by
      simpa [J, FDist.map_map] using hc
    exact
      G.edgeRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i Coarse c
        (by simpa [μ, Fine] using hcμ)
  have hgeneric :=
    FDist.pair_bind_condLawGiven_id_eq_mixed_bind_condFst J G.q Coarse hpos
  simpa [J, μ, Fine, Paper, FDist.condLawGivenCoarse, FDist.map_map] using hgeneric

/-- At a coordinate `i ∉ S` with mask bit `V_i = true` (Alice's endpoint revealed), the law of the
replacement edge given the public value at `i` is `q` conditioned on the visible left
endpoint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullCoordPublic_targetEdge_condFst_eq_condLawGiven_left_of_not_mem
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n))
    (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool))
    (hiS : i ∉ S)
    (hv : edgeRaoTargetMask (E := E) i rv = true)
    (he : G.q.p (edgeRaoTargetEdge (E := E) i rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic (G.edgeRaoFullR n S rv.1 rv.2) i)) =
      FDist.condLawGiven G.q G.left id (G.left (edgeRaoTargetEdge (E := E) i rv)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist (E × Bool) := G.q.prod edgeRaoFairBool
  let target : E := edgeRaoTargetEdge (E := E) i rv
  let c : EdgeRaoCoordPublic G :=
    G.edgeRaoFullCoordPublicOfPublic (G.edgeRaoFullR n S rv.1 rv.2) i
  have hfair : edgeRaoFairBool.p true ≠ 0 := by
    unfold edgeRaoFairBool
    simp [FDist.uniform_apply]
  have htargetMask : rv.2 i = true := by
    simpa [edgeRaoTargetMask] using hv
  have hprod : μ.p (target, true) ≠ 0 := by
    dsimp [μ, target]
    rw [FDist.prod_apply]
    exact mul_ne_zero he hfair
  have hpubVal : G.edgeRaoFullCoordPublic S i (target, true) = c := by
    dsimp [c, target]
    simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
      edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask]
  have hcpublic : (μ.map (G.edgeRaoFullCoordPublic S i)).p c ≠ 0 := by
    have hpoint :=
      FDist.map_point_ne_zero_of_point_ne_zero
        μ (G.edgeRaoFullCoordPublic S i) hprod
    simpa [hpubVal] using hpoint
  have hiff :
      ∀ ev : E × Bool,
        G.edgeRaoFullCoordPublic S i ev = c ↔
          (G.left ev.1, ev.2) = (G.left target, true) := by
    intro ev
    dsimp [c, target]
    by_cases hmask : ev.2 = true
    · simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
        edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask, hmask, Prod.ext_iff]
    · simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
        edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask, hmask, Prod.ext_iff]
  have hpublic :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ)
      (Cvar := G.edgeRaoFullCoordPublic S i)
      (Cvar' := fun ev : E × Bool => (G.left ev.1, ev.2))
      (Zvar := fun ev : E × Bool => ev.1)
      (c := c)
      (c' := (G.left target, true))
      hcpublic
      hiff
  have hleft : (G.q.map G.left).p (G.left target) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero G.q G.left he
  calc
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst c)
        =
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        ((G.left ev.1, ev.2), ev.1)).condFst (G.left target, true)) := by
        simpa [μ] using hpublic
    _ = FDist.condLawGiven G.q G.left id (G.left target) := by
        exact
          FDist.condFst_prod_coarse_right_eq_condLawGiven
            G.q edgeRaoFairBool G.left (G.left target) true hleft hfair

/-- At a coordinate `i ∉ S` with mask bit `V_i = false` (Bob's endpoint revealed), the law of the
replacement edge given the public value at `i` is `q` conditioned on the visible right
endpoint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullCoordPublic_targetEdge_condFst_eq_condLawGiven_right_of_not_mem
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n))
    (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool))
    (hiS : i ∉ S)
    (hv : edgeRaoTargetMask (E := E) i rv = false)
    (he : G.q.p (edgeRaoTargetEdge (E := E) i rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic (G.edgeRaoFullR n S rv.1 rv.2) i)) =
      FDist.condLawGiven G.q G.right id (G.right (edgeRaoTargetEdge (E := E) i rv)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist (E × Bool) := G.q.prod edgeRaoFairBool
  let target : E := edgeRaoTargetEdge (E := E) i rv
  let c : EdgeRaoCoordPublic G :=
    G.edgeRaoFullCoordPublicOfPublic (G.edgeRaoFullR n S rv.1 rv.2) i
  have hfair : edgeRaoFairBool.p false ≠ 0 := by
    unfold edgeRaoFairBool
    simp [FDist.uniform_apply]
  have htargetMask : rv.2 i = false := by
    simpa [edgeRaoTargetMask] using hv
  have hprod : μ.p (target, false) ≠ 0 := by
    dsimp [μ, target]
    rw [FDist.prod_apply]
    exact mul_ne_zero he hfair
  have hpubVal : G.edgeRaoFullCoordPublic S i (target, false) = c := by
    dsimp [c, target]
    simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
      edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask]
  have hcpublic : (μ.map (G.edgeRaoFullCoordPublic S i)).p c ≠ 0 := by
    have hpoint :=
      FDist.map_point_ne_zero_of_point_ne_zero
        μ (G.edgeRaoFullCoordPublic S i) hprod
    simpa [hpubVal] using hpoint
  have hiff :
      ∀ ev : E × Bool,
        G.edgeRaoFullCoordPublic S i ev = c ↔
          (G.right ev.1, ev.2) = (G.right target, false) := by
    intro ev
    dsimp [c, target]
    by_cases hmask : ev.2 = true
    · simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
        edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask, hmask, Prod.ext_iff]
    · simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic,
        edgeRaoFullR, edgeRaoTargetEdge, hiS, htargetMask, hmask, Prod.ext_iff]
  have hpublic :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ)
      (Cvar := G.edgeRaoFullCoordPublic S i)
      (Cvar' := fun ev : E × Bool => (G.right ev.1, ev.2))
      (Zvar := fun ev : E × Bool => ev.1)
      (c := c)
      (c' := (G.right target, false))
      hcpublic
      hiff
  have hright : (G.q.map G.right).p (G.right target) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero G.q G.right he
  calc
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst c)
        =
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        ((G.right ev.1, ev.2), ev.1)).condFst (G.right target, false)) := by
        simpa [μ] using hpublic
    _ = FDist.condLawGiven G.q G.right id (G.right target) := by
        exact
          FDist.condFst_prod_coarse_right_eq_condLawGiven
            G.q edgeRaoFairBool G.right (G.right target) false hright hfair

/-- For `i ∉ S`, the product target law conditioned on `V_i = true` equals the mixed left-endpoint
target law used in the TV estimate of `Games.Rao.Edge.Paper.FixedEventSharp`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_left
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hiS : i ∉ S) :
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
    (Q.condFst true) =
      (((μ.map fun rv => G.left (edgeRaoTargetEdge (E := E) i rv)).bind fun c =>
        FDist.condLawGiven G.q G.left id c).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i) G.left
            (G.edgeRaoPaperARMinusVar n σ S i) (G.left e)).map fun ζ => (e, ζ)) := by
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
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Paper : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Branch : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let PublicKernel : ((Fin n → E) × (Fin n → Bool)) →
      FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun rv =>
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic
          (G.edgeRaoFullR n S rv.1 rv.2) i)).map fun e =>
            (e, Paper rv)
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  let hbranch : μ.probNNReal (fun rv => Branch rv = true) ≠ 0 :=
    by
      simpa [μ, Branch] using
        G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i true
  have hstart :
      Q.condFst true =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel := by
    simpa [μ, Xvar, Q, Branch, PublicKernel, Paper, hbranch] using
      G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
        n σ S hS i true
  have hkernel :
      (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q G.left id (G.left (Fine rv))).map fun e =>
            (e, Paper rv) := by
    apply FDist.bind_eq_of_forall_pos
    intro rv hrv
    have hBranch : Branch rv = true := by
      by_contra hnot
      have hzero : (μ.cond (fun rv => Branch rv = true) hbranch).p rv = 0 := by
        rw [FDist.cond_apply_of_not_mem μ (fun rv => Branch rv = true) hbranch hnot]
      exact hrv hzero
    have hμrv : μ.p rv ≠ 0 :=
      FDist.point_ne_zero_of_cond_ne_zero μ (fun rv => Branch rv = true) hbranch rv hrv
    have hFineμ : (μ.map Fine).p (Fine rv) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero μ Fine hμrv
    have heMap :
        (G.q.map id).p (Fine rv) ≠ 0 :=
      G.edgeRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i id (Fine rv)
        (by simpa [μ, Fine] using hFineμ)
    have he : G.q.p (Fine rv) ≠ 0 := by
      simpa [FDist.map_id] using heMap
    have hv : edgeRaoTargetMask (E := E) i rv = true := by
      simpa [Branch, edgeRaoTargetMask, G.edgeRaoARMinusVar_targetMask n σ S i rv] using hBranch
    have hlocal :=
      G.edgeRaoFullCoordPublic_targetEdge_condFst_eq_condLawGiven_left_of_not_mem
        n S i rv hiS hv (by simpa [Fine] using he)
    dsimp [PublicKernel, Paper, Fine]
    rw [hlocal]
  have hpair :
      (μ.cond (fun rv => Branch rv = true) hbranch).bind
          (fun rv =>
            (FDist.condLawGiven G.q G.left id (G.left (Fine rv))).map fun e =>
              (e, Paper rv)) =
        (μ.map fun rv => (G.left (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.left id cz.1).map fun e => (e, cz.2) := by
    simpa [μ, Fine, Paper, Branch, hbranch] using
      G.edgeRaoConditionedSource_condBranch_bind_coarseEndpointKernel_eq_pair_bind
        n σ S hS i G.left true
  have hmixed :
      ((μ.map fun rv => (G.left (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.left id cz.1).map fun e => (e, cz.2)) =
        (((μ.map fun rv => G.left (Fine rv)).bind fun c =>
          FDist.condLawGiven G.q G.left id c).bind fun e =>
            (FDist.condLawGivenCoarse μ Fine G.left Paper (G.left e)).map fun ζ =>
              (e, ζ)) := by
    simpa [μ, Fine, Paper] using
      G.edgeRaoConditionedSource_pair_bind_coarseEndpointKernel_eq_mixedProductTarget
        n σ S hS i G.left
  calc
    Q.condFst true =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel := hstart
    _ =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q G.left id (G.left (Fine rv))).map fun e =>
            (e, Paper rv) := hkernel
    _ =
        (μ.map fun rv => (G.left (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.left id cz.1).map fun e => (e, cz.2) := hpair
    _ =
        (((μ.map fun rv => G.left (Fine rv)).bind fun c =>
          FDist.condLawGiven G.q G.left id c).bind fun e =>
            (FDist.condLawGivenCoarse μ Fine G.left Paper (G.left e)).map fun ζ =>
              (e, ζ)) := hmixed

/-- For `i ∉ S`, the product target law conditioned on `V_i = false` equals the mixed right-endpoint
target law used in the TV estimate of `Games.Rao.Edge.Paper.FixedEventSharp`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_right
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hiS : i ∉ S) :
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
    (Q.condFst false) =
      (((μ.map fun rv => G.right (edgeRaoTargetEdge (E := E) i rv)).bind fun c =>
        FDist.condLawGiven G.q G.right id c).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i) G.right
            (G.edgeRaoPaperARMinusVar n σ S i) (G.right e)).map fun ζ => (e, ζ)) := by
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
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Paper : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Branch : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  let PublicKernel : ((Fin n → E) × (Fin n → Bool)) →
      FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun rv =>
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic
          (G.edgeRaoFullR n S rv.1 rv.2) i)).map fun e =>
            (e, Paper rv)
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  let hbranch : μ.probNNReal (fun rv => Branch rv = false) ≠ 0 :=
    by
      simpa [μ, Branch] using
        G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i false
  have hstart :
      Q.condFst false =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel := by
    simpa [μ, Xvar, Q, Branch, PublicKernel, Paper, hbranch] using
      G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
        n σ S hS i false
  have hkernel :
      (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q G.right id (G.right (Fine rv))).map fun e =>
            (e, Paper rv) := by
    apply FDist.bind_eq_of_forall_pos
    intro rv hrv
    have hBranch : Branch rv = false := by
      by_contra hnot
      have hzero : (μ.cond (fun rv => Branch rv = false) hbranch).p rv = 0 := by
        rw [FDist.cond_apply_of_not_mem μ (fun rv => Branch rv = false) hbranch hnot]
      exact hrv hzero
    have hμrv : μ.p rv ≠ 0 :=
      FDist.point_ne_zero_of_cond_ne_zero μ (fun rv => Branch rv = false) hbranch rv hrv
    have hFineμ : (μ.map Fine).p (Fine rv) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero μ Fine hμrv
    have heMap :
        (G.q.map id).p (Fine rv) ≠ 0 :=
      G.edgeRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i id (Fine rv)
        (by simpa [μ, Fine] using hFineμ)
    have he : G.q.p (Fine rv) ≠ 0 := by
      simpa [FDist.map_id] using heMap
    have hv : edgeRaoTargetMask (E := E) i rv = false := by
      simpa [Branch, edgeRaoTargetMask, G.edgeRaoARMinusVar_targetMask n σ S i rv] using hBranch
    have hlocal :=
      G.edgeRaoFullCoordPublic_targetEdge_condFst_eq_condLawGiven_right_of_not_mem
        n S i rv hiS hv (by simpa [Fine] using he)
    dsimp [PublicKernel, Paper, Fine]
    rw [hlocal]
  have hpair :
      (μ.cond (fun rv => Branch rv = false) hbranch).bind
          (fun rv =>
            (FDist.condLawGiven G.q G.right id (G.right (Fine rv))).map fun e =>
              (e, Paper rv)) =
        (μ.map fun rv => (G.right (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.right id cz.1).map fun e => (e, cz.2) := by
    simpa [μ, Fine, Paper, Branch, hbranch] using
      G.edgeRaoConditionedSource_condBranch_bind_coarseEndpointKernel_eq_pair_bind
        n σ S hS i G.right false
  have hmixed :
      ((μ.map fun rv => (G.right (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.right id cz.1).map fun e => (e, cz.2)) =
        (((μ.map fun rv => G.right (Fine rv)).bind fun c =>
          FDist.condLawGiven G.q G.right id c).bind fun e =>
            (FDist.condLawGivenCoarse μ Fine G.right Paper (G.right e)).map fun ζ =>
              (e, ζ)) := by
    simpa [μ, Fine, Paper] using
      G.edgeRaoConditionedSource_pair_bind_coarseEndpointKernel_eq_mixedProductTarget
        n σ S hS i G.right
  calc
    Q.condFst false =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel := hstart
    _ =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q G.right id (G.right (Fine rv))).map fun e =>
            (e, Paper rv) := hkernel
    _ =
        (μ.map fun rv => (G.right (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q G.right id cz.1).map fun e => (e, cz.2) := hpair
    _ =
        (((μ.map fun rv => G.right (Fine rv)).bind fun c =>
          FDist.condLawGiven G.q G.right id c).bind fun e =>
            (FDist.condLawGivenCoarse μ Fine G.right Paper (G.right e)).map fun ζ =>
              (e, ζ)) := hmixed

/-- Claim 30 for `(A, R_{-i})` and Alice's endpoint: for `0 < β < 1/18` and under the hypotheses
of the Main Lemma, the average over `i ∉ S` of `edgeRaoLeftPaperARMinusCondFiberTv` is at most
`10β`. The instance below weakens this to the constant `18β` of
`RaoPaperFixedEventSmallSupportTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_ten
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
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
      10 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let I : Type := edgeRaoOutsideIndex S
  have hproduct :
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
        (Q i).condFst true =
          (((μ.map fun rv => G.left (edgeRaoTargetEdge (E := E) i.1 rv)).bind fun c =>
            FDist.condLawGiven G.q G.left id c).bind fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) G.left
                (G.edgeRaoPaperARMinusVar n σ S i.1) (G.left e)).map fun ζ => (e, ζ)) := by
    dsimp
    intro i
    have hiS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
    simpa only [μ, I] using
      (G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_left
        n σ S hS i.1 hiS)
  have hten :
      ((∑ i : I,
        FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
          (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        10 * β := by
    simpa [μ, I] using
      G.avgOutside_edgeRaoPaperARMinusCondFiberTv_le_ten_of_fixedBranch_mixedProductTarget
        n σ S G.left true hβ hsmall hS hsize hdense hproduct
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hrewrite :
      avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) =
        (∑ i : I, G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I, edgeRaoOutsideIndex] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i)
  calc
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) =
        (∑ i : I, G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i.1) /
          (Fintype.card I : ℝ) := hrewrite
    _ =
        (∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ) := by
        simp [edgeRaoLeftPaperARMinusCondFiberTv, μ]
    _ ≤ 10 * β := hten

/-- Claim 30 for `(A, R_{-i})` and Bob's endpoint: for `0 < β < 1/18` and under the hypotheses of
the Main Lemma, the average over `i ∉ S` of `edgeRaoRightPaperARMinusCondFiberTv` is at most
`10β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_ten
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
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
      10 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let I : Type := edgeRaoOutsideIndex S
  have hproduct :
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
        (Q i).condFst false =
          (((μ.map fun rv => G.right (edgeRaoTargetEdge (E := E) i.1 rv)).bind fun c =>
            FDist.condLawGiven G.q G.right id c).bind fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1) G.right
                (G.edgeRaoPaperARMinusVar n σ S i.1) (G.right e)).map fun ζ => (e, ζ)) := by
    dsimp
    intro i
    have hiS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
    simpa only [μ, I] using
      (G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_right
        n σ S hS i.1 hiS)
  have hten :
      ((∑ i : I,
        FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
          (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        10 * β := by
    simpa [μ, I] using
      G.avgOutside_edgeRaoPaperARMinusCondFiberTv_le_ten_of_fixedBranch_mixedProductTarget
        n σ S G.right false hβ hsmall hS hsize hdense hproduct
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hrewrite :
      avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) =
        (∑ i : I, G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I, edgeRaoOutsideIndex] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i)
  calc
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) =
        (∑ i : I, G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i.1) /
          (Fintype.card I : ℝ) := hrewrite
    _ =
        (∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ) := by
        simp [edgeRaoRightPaperARMinusCondFiberTv, μ]
    _ ≤ 10 * β := hten

/-- Claim 30 of Rao for `(A, R_{-i})`, as an instance of `RaoPaperFixedEventSmallSupportTv`, from
the `10β` bounds `avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_ten` and
`avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_ten`. -/
instance (priority := 100) _root_.Games.EdgeProjectionGame.instRaoPaperFixedEventSmallSupportTvProductLaw :
    RaoPaperFixedEventSmallSupportTv X Y A B E where
  paperLeft := by
    intro G n σ S β hβ hsmall hS hsize hdense
    have hten :=
      G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_ten
        n σ S hβ hsmall hS hsize hdense
    exact le_trans hten (by nlinarith [hβ])
  paperRight := by
    intro G n σ S β hβ hsmall hS hsize hdense
    have hten :=
      G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_ten
        n σ S hβ hsmall hS hsize hdense
    exact le_trans hten (by nlinarith [hβ])

end

end

end Games.Rao
