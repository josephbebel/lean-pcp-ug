import Probability.FDist.BindAssoc
import Games.Rao.General.Paper.BranchProduct
import Games.Rao.General.Paper.TargetMask
import Games.Rao.General.Variables.CoarseSupport

/-!
# Identities for the product law of `(V_i, X_i, Y_i, A, R_{-i})` (general games)

This file proves the general-game analogues of the product-law identities for edge-sampled games
used in the proof of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*. The product law of `Games.Rao.General.Paper.BranchProduct` samples `(R, A)`
given `W_S` and then `(X_i, Y_i)` from the unconditioned question law given the coordinate-`i` part
of `R`. Conditioning it on the mask bit `V_i = b` is the same as conditioning the source given
`W_S` on `V_i = b` and then sampling `(X_i, Y_i)` the same way. When `V_i = true` (Alice's question
at `i` is revealed) the result is the mixed law that samples `X_i` given `W_S`, then `Y_i` from
`G.q` given `X_i`, then `A R_{-i}` given `W_S` and `X_i`; symmetrically for `V_i = false`. These
mixed laws are the ones bounded in `Games.Rao.General.Paper.FixedEventSharp`.

The first part of the file proves the needed general identities for finite distributions.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

/-- Let `Branch` be a function of the outer sample `a ∼ ρ`. Conditioning the law of
`(Branch a, z)`, `z ∼ K a`, on `Branch = b` and keeping `z` gives `ρ` conditioned on `Branch = b`,
followed by `K`. -/
theorem _root_.Probability.FDist.condFst_bind_outer_branch_eq_cond_bind_general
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

/-- If `Branch` is independent of the pair `(C, Z)` (with law `ξ`), then conditioning on
`Branch = b` does not change the law of `(f, Z)` with `f ∼ K C`, for any kernel `K`. -/
theorem _root_.Probability.FDist.cond_branch_bind_kernel_of_pair_branch_independent_general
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
      FDist.cond_map_pair_snd_event_map_fst_of_eq_prod_general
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
theorem _root_.Probability.FDist.bind_comm_map_pair_general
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

/-- Binding a kernel of the first coordinate of `(c, z) ∼ J` equals binding it over the first
marginal of `J`, paired with `z` drawn from the conditional law of the second coordinate given the
first. -/
theorem _root_.Probability.FDist.bind_pair_kernel_eq_fst_bind_kernel_condFst_general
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
        exact FDist.bind_comm_map_pair_general (J.condFst c) (K c)

/-- The conditional law of `f ∼ base` given `Coarse f = c` gives zero mass to every `f` with
`Coarse f ≠ c`. -/
theorem _root_.Probability.FDist.condLawGiven_id_apply_eq_zero_of_coarse_ne_general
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
theorem _root_.Probability.FDist.bind_eq_of_forall_pos_general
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

/-- For independent `f ∼ base` and `m ∼ mask`, the conditional law of `f` given
`(Coarse f, m) = (c, m)` equals the conditional law of `f` given `Coarse f = c`, provided both have
positive probability. -/
theorem _root_.Probability.FDist.condFst_prod_coarse_right_eq_condLawGiven_general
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

/-- Sampling `(c, z) ∼ J` and then `f` from `base` given `Coarse f = c` gives the same law of
`(f, z)` as sampling `c` from the first marginal of `J`, then `f` from `base` given `Coarse f = c`,
then `z` from `J` given its first coordinate `Coarse f`. This requires every `c` charged by `J` to
have positive `base`-probability. -/
theorem _root_.Probability.FDist.pair_bind_condLawGiven_id_eq_mixed_bind_condFst_general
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
        simpa [K] using FDist.bind_pair_kernel_eq_fst_bind_kernel_condFst_general J K
    _ =
        (J.map Prod.fst).bind fun c =>
          (K c).bind fun f => (J.condFst (Coarse f)).map fun z => (f, z) := by
        apply FDist.bind_eq_of_forall_pos_general
        intro c hc
        apply FDist.bind_eq_of_forall_pos_general
        intro f hf
        have hbase : (base.map Coarse).p c ≠ 0 := hpos c hc
        have hcf : Coarse f = c := by
          by_contra hne
          exact hf (FDist.condLawGiven_id_apply_eq_zero_of_coarse_ne_general
            base Coarse c f hbase hne)
        rw [hcf]
    _ =
      ((J.map Prod.fst).bind fun c => FDist.condLawGiven base Coarse id c).bind fun f =>
        (J.condFst (Coarse f)).map fun z => (f, z) := by
        rw [FDist.bind_bind]

end

section
open Games.Game Probability

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty X] [Nonempty Y] [Nonempty A]

local instance _root_.Games.Game.generalRaoPaperFixedEventProductSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
local instance _root_.Games.Game.generalRaoPaperFixedEventProductTargetNonempty
    (n : ℕ) (S : Finset (Fin n)) :
    Nonempty ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
  ⟨(Classical.choice inferInstance, Classical.choice inferInstance,
    { mask := fun _ => false
      question := fun _ => none
      side := fun _ => none })⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.generalRaoPaperFixedEventProductSelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
local instance _root_.Games.Game.generalRaoPaperFixedEventProductRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.generalRaoPaperFixedEventProductPaperNonempty
    (n : ℕ) (S : Finset (Fin n)) :
    Nonempty (SelectedAnswers A S × GeneralRaoR X Y n) :=
  ⟨(Classical.choice inferInstance,
    { mask := fun _ => false
      question := fun _ => none
      side := fun _ => none })⟩

omit [DecidableEq A] [Nonempty A] in
/-- For `i ∉ S` with `V_i = true` and `(x_i, y_i)` in the support of `G.q`, the law of the question
pair given the coordinate-`i` part of `R` is `G.q` conditioned on Alice's question `x_i`. -/
theorem _root_.Games.Game.generalRaoFullCoordPublic_targetQuestion_condFst_eq_condLawGiven_left_of_not_mem
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n))
    (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool))
    (hiS : i ∉ S)
    (hv : rv.2 i = true)
    (hxy : G.q.p (rv.1 i) ≠ 0) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)) =
      FDist.condLawGiven G.q Prod.fst id (rv.1 i).1 := by
  classical
  let μ : FDist ((X × Y) × Bool) := G.q.prod generalRaoFairBool
  let target : X × Y := rv.1 i
  let c : GeneralRaoCoordPublic X Y :=
    generalRaoFullCoordPublicOfPublic
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i
  have hfair : generalRaoFairBool.p true ≠ 0 := by
    unfold generalRaoFairBool
    simp [FDist.uniform_apply]
  have hprod : μ.p (target, true) ≠ 0 := by
    dsimp [μ, target]
    rw [FDist.prod_apply]
    exact mul_ne_zero hxy hfair
  have hpubVal : generalRaoFullCoordPublic S i (target, true) = c := by
    dsimp [c, target]
    simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
      generalRaoFullPublicVar, generalRaoFullR, qx, hiS, hv]
  have hcpublic : (μ.map (generalRaoFullCoordPublic S i)).p c ≠ 0 := by
    have hpoint :=
      FDist.map_point_ne_zero_of_point_ne_zero
        μ (generalRaoFullCoordPublic S i) hprod
    simpa [hpubVal] using hpoint
  have hiff :
      ∀ qv : (X × Y) × Bool,
        generalRaoFullCoordPublic S i qv = c ↔
          (qv.1.1, qv.2) = (target.1, true) := by
    intro qv
    dsimp [c, target]
    by_cases hmask : qv.2 = true
    · simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
        generalRaoFullPublicVar, generalRaoFullR, qx, hiS, hv, hmask, Prod.ext_iff]
    · simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
        generalRaoFullPublicVar, generalRaoFullR, qx, hiS, hv, hmask, Prod.ext_iff]
  have hpublic :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ)
      (Cvar := generalRaoFullCoordPublic S i)
      (Cvar' := fun qv : (X × Y) × Bool => (qv.1.1, qv.2))
      (Zvar := fun qv : (X × Y) × Bool => qv.1)
      (c := c)
      (c' := (target.1, true))
      hcpublic
      hiff
  have hleft : (G.q.map Prod.fst).p target.1 ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero G.q Prod.fst hxy
  calc
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst c)
        =
      (((G.q.prod generalRaoFairBool).map fun qv =>
        ((qv.1.1, qv.2), qv.1)).condFst (target.1, true)) := by
        simpa [μ] using hpublic
    _ = FDist.condLawGiven G.q Prod.fst id target.1 := by
        exact
          FDist.condFst_prod_coarse_right_eq_condLawGiven_general
            G.q generalRaoFairBool Prod.fst target.1 true hleft hfair

omit [DecidableEq A] [Nonempty A] in
/-- For `i ∉ S` with `V_i = false` and `(x_i, y_i)` in the support of `G.q`, the law of the question
pair given the coordinate-`i` part of `R` is `G.q` conditioned on Bob's question `y_i`. -/
theorem _root_.Games.Game.generalRaoFullCoordPublic_targetQuestion_condFst_eq_condLawGiven_right_of_not_mem
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n))
    (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool))
    (hiS : i ∉ S)
    (hv : rv.2 i = false)
    (hxy : G.q.p (rv.1 i) ≠ 0) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)) =
      FDist.condLawGiven G.q Prod.snd id (rv.1 i).2 := by
  classical
  let μ : FDist ((X × Y) × Bool) := G.q.prod generalRaoFairBool
  let target : X × Y := rv.1 i
  let c : GeneralRaoCoordPublic X Y :=
    generalRaoFullCoordPublicOfPublic
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i
  have hfair : generalRaoFairBool.p false ≠ 0 := by
    unfold generalRaoFairBool
    simp [FDist.uniform_apply]
  have hprod : μ.p (target, false) ≠ 0 := by
    dsimp [μ, target]
    rw [FDist.prod_apply]
    exact mul_ne_zero hxy hfair
  have hpubVal : generalRaoFullCoordPublic S i (target, false) = c := by
    dsimp [c, target]
    simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
      generalRaoFullPublicVar, generalRaoFullR, qy, hiS, hv]
  have hcpublic : (μ.map (generalRaoFullCoordPublic S i)).p c ≠ 0 := by
    have hpoint :=
      FDist.map_point_ne_zero_of_point_ne_zero
        μ (generalRaoFullCoordPublic S i) hprod
    simpa [hpubVal] using hpoint
  have hiff :
      ∀ qv : (X × Y) × Bool,
        generalRaoFullCoordPublic S i qv = c ↔
          (qv.1.2, qv.2) = (target.2, false) := by
    intro qv
    dsimp [c, target]
    by_cases hmask : qv.2 = true
    · simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
        generalRaoFullPublicVar, generalRaoFullR, qy, hiS, hv, hmask, Prod.ext_iff]
    · simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
        generalRaoFullPublicVar, generalRaoFullR, qy, hiS, hv, hmask, Prod.ext_iff]
  have hpublic :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ)
      (Cvar := generalRaoFullCoordPublic S i)
      (Cvar' := fun qv : (X × Y) × Bool => (qv.1.2, qv.2))
      (Zvar := fun qv : (X × Y) × Bool => qv.1)
      (c := c)
      (c' := (target.2, false))
      hcpublic
      hiff
  have hright : (G.q.map Prod.snd).p target.2 ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero G.q Prod.snd hxy
  calc
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst c)
        =
      (((G.q.prod generalRaoFairBool).map fun qv =>
        ((qv.1.2, qv.2), qv.1)).condFst (target.2, false)) := by
        simpa [μ] using hpublic
    _ = FDist.condLawGiven G.q Prod.snd id target.2 := by
        exact
          FDist.condFst_prod_coarse_right_eq_condLawGiven_general
            G.q generalRaoFairBool Prod.snd target.2 false hright hfair

/-- The product law of `(V_i, (X_i, Y_i), A R_{-i})` conditioned on `V_i = b` equals the law
obtained by conditioning the source given `W_S` on `V_i = b`, then sampling `(X_i, Y_i)` from the
unconditioned question law given the coordinate-`i` part of `R`, keeping the paper's `A R_{-i}`.
This holds because `V_i` is a function of the outer sample. -/
theorem _root_.Games.Game.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
              ((x.1.erase i).mask i,
                (xy, generalRaoPaperARMinusOfFullPublic S i x))
    (Q.condFst b) =
      ((μ.cond
          (fun rv =>
            (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i = b)
          (G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
            n σ S hS i b hW)).bind
        fun rv =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoFullCoordPublic S i qv, qv.1)).condFst
              (generalRaoFullCoordPublicOfPublic
                (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)).map fun xy =>
                (xy, generalRaoPaperARMinusOfSample i
                  (G.generalRaoSample n σ S i rv.1 rv.2))) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  let K : ((Fin n → X × Y) × (Fin n → Bool)) →
      FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) := fun rv =>
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)).map fun xy =>
            (xy, generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2))
  let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b hW
  have hQ :
      Q = μ.bind fun rv => (K rv).map fun z => (Branch rv, z) := by
    calc
      Q =
          μ.bind fun rv =>
            (((G.q.prod generalRaoFairBool).map fun qv =>
              (generalRaoFullCoordPublic S i qv, qv.1)).condFst
                (generalRaoFullCoordPublicOfPublic (Xvar rv).1 i)).map fun xy =>
                  (((Xvar rv).1.erase i).mask i,
                    (xy, generalRaoPaperARMinusOfFullPublic S i (Xvar rv))) := by
            dsimp [Q]
            rw [FDist.bind_map_eq_bind_comp]
      _ =
          μ.bind fun rv => (K rv).map fun z => (Branch rv, z) := by
            congr
            funext rv
            dsimp [K, Branch, Xvar]
            rw [FDist.map_map]
            have hbranch_full :
                ((generalRaoFullPublicVar (X := X) (Y := Y) S rv).erase i).mask i =
                  (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i :=
              congrArg (fun z : SelectedAnswers A S × GeneralRaoR X Y n => z.2.mask i)
                (G.generalRaoARMinusOfFullPublic_eq_sample n σ S i rv)
            rw [G.generalRaoPaperARMinusOfFullPublic_eq_sample n σ S i rv]
            simp [hbranch_full]
  calc
    Q.condFst b =
        ((μ.bind fun rv => (K rv).map fun z => (Branch rv, z)).condFst b) := by
          rw [hQ]
    _ = (μ.cond (fun rv => Branch rv = b) hbranch).bind K := by
          exact FDist.condFst_bind_outer_branch_eq_cond_bind_general μ Branch K b hbranch

omit [Nonempty A] in
/-- Given `W_S`, the mask bit `V_i` is independent of `(Coarse(X_i, Y_i), A R_{-i})` (paper's
variable). Hence, after conditioning on `V_i = b`, sampling `(X_i, Y_i)` from `G.q` given the coarse
value gives the same law as without the conditioning. -/
theorem _root_.Games.Game.generalRaoConditionedSource_condBranch_bind_coarseQuestionKernel_eq_pair_bind
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : X × Y → C) (b : Bool)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
      fun rv => rv.1 i
    let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
        SelectedAnswers A S × GeneralRaoR X Y n :=
      fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
    ((μ.cond
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i = b)
        (G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
          n σ S hS i b hW)).bind
      fun rv =>
        (FDist.condLawGiven G.q Coarse id (Coarse (Fine rv))).map fun xy =>
          (xy, Paper rv)) =
      (μ.map fun rv => (Coarse (Fine rv), Paper rv)).bind fun cz =>
        (FDist.condLawGiven G.q Coarse id cz.1).map fun xy => (xy, cz.2) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
    fun rv => rv.1 i
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  have hbranch : μ.probNNReal (fun rv => Branch rv = b) ≠ 0 := by
    simpa [μ, Branch] using
      G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b hW
  have hfair : generalRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold generalRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  have hjoint :
      μ.map (fun rv => ((Coarse (Fine rv), Paper rv), Branch rv)) =
        (μ.map fun rv => (Coarse (Fine rv), Paper rv)).prod generalRaoFairBool := by
    simpa [μ, Fine, Paper, Branch] using
      G.generalRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
        n σ S hS i Coarse hW
  simpa [μ, Fine, Paper, Branch] using
    FDist.cond_branch_bind_kernel_of_pair_branch_independent_general
      μ
      (fun rv => Coarse (Fine rv))
      Paper
      Branch
      generalRaoFairBool
      b
      hjoint
      hbranch
      hfair
      (fun c => FDist.condLawGiven G.q Coarse id c)

omit [DecidableEq A] in
/-- Sampling `(Coarse(X_i, Y_i), A R_{-i})` given `W_S` and then `(X_i, Y_i)` from `G.q` given the
coarse value gives the mixed law of `Games.Rao.General.Paper.FixedEventSharp`: sample the coarse
value given `W_S`, then `(X_i, Y_i)` from `G.q` given it, then `A R_{-i}` given `W_S` and the coarse
value. -/
theorem _root_.Games.Game.generalRaoConditionedSource_pair_bind_coarseQuestionKernel_eq_mixedProductTarget
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (Coarse : X × Y → C)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
      fun rv => rv.1 i
    let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
        SelectedAnswers A S × GeneralRaoR X Y n :=
      fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
    ((μ.map fun rv => (Coarse (Fine rv), Paper rv)).bind fun cz =>
        (FDist.condLawGiven G.q Coarse id cz.1).map fun xy => (xy, cz.2)) =
      (((μ.map fun rv => Coarse (Fine rv)).bind fun c =>
        FDist.condLawGiven G.q Coarse id c).bind fun xy =>
          (FDist.condLawGivenCoarse μ Fine Coarse Paper (Coarse xy)).map fun ζ => (xy, ζ)) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
    fun rv => rv.1 i
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let J : FDist (C × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    μ.map fun rv => (Coarse (Fine rv), Paper rv)
  have hpos : ∀ c, (J.map Prod.fst).p c ≠ 0 → (G.q.map Coarse).p c ≠ 0 := by
    intro c hc
    have hcμ : (μ.map fun rv => Coarse (Fine rv)).p c ≠ 0 := by
      simpa [J, FDist.map_map] using hc
    exact
      G.generalRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i Coarse c hW
        (by simpa [μ, Fine] using hcμ)
  have hgeneric :=
    FDist.pair_bind_condLawGiven_id_eq_mixed_bind_condFst_general J G.q Coarse hpos
  simpa [J, μ, Fine, Paper, FDist.condLawGivenCoarse, FDist.map_map] using hgeneric

/-- For `i ∉ S`, the product law of `(V_i, (X_i, Y_i), A R_{-i})` conditioned on `V_i = true` is the
mixed law for Alice's question: sample `X_i` given `W_S`, then `(X_i, Y_i)` from `G.q` given `X_i`,
then the paper's `A R_{-i}` given `W_S` and `X_i`. -/
theorem _root_.Games.Game.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_left
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hiS : i ∉ S)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
              ((x.1.erase i).mask i,
                (xy, generalRaoPaperARMinusOfFullPublic S i x))
    (Q.condFst true) =
      (((μ.map fun rv => (rv.1 i).1).bind fun x =>
        FDist.condLawGiven G.q Prod.fst id x).bind fun xy =>
          (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Prod.fst
            (fun rv =>
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)) xy.1).map fun ζ => (xy, ζ)) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
    fun rv => rv.1 i
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  let PublicKernel : ((Fin n → X × Y) × (Fin n → Bool)) →
      FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) := fun rv =>
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)).map fun xy =>
            (xy, Paper rv)
  let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  let hbranch : μ.probNNReal (fun rv => Branch rv = true) ≠ 0 :=
    by
      simpa [μ, Branch] using
        G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i true hW
  have hstart :
      Q.condFst true =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel := by
    simpa [μ, Xvar, Q, Branch, PublicKernel, Paper, hbranch] using
      G.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
        n σ S hS i true hW
  have hkernel :
      (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q Prod.fst id (Fine rv).1).map fun xy =>
            (xy, Paper rv) := by
    apply FDist.bind_eq_of_forall_pos_general
    intro rv hrv
    have hBranch : Branch rv = true := by
      by_contra hnot
      have hzero : (μ.cond (fun rv => Branch rv = true) hbranch).p rv = 0 := by
        rw [FDist.cond_apply_of_not_mem μ (fun rv => Branch rv = true) hbranch hnot]
      exact hrv hzero
    have hμrv : μ.p rv ≠ 0 :=
      FDist.point_ne_zero_of_cond_ne_zero_general μ (fun rv => Branch rv = true) hbranch rv hrv
    have hFineμ : (μ.map Fine).p (Fine rv) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero μ Fine hμrv
    have hqMap :
        (G.q.map id).p (Fine rv) ≠ 0 :=
      G.generalRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i id (Fine rv) hW
        (by simpa [μ, Fine] using hFineμ)
    have hq : G.q.p (Fine rv) ≠ 0 := by
      simpa [FDist.map_id] using hqMap
    have hv : rv.2 i = true := by
      have hmask := G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2
      have hBranch' :
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i =
            true := by
        simpa [Branch] using hBranch
      exact hmask.symm.trans hBranch'
    have hlocal :=
      G.generalRaoFullCoordPublic_targetQuestion_condFst_eq_condLawGiven_left_of_not_mem
        n S i rv hiS hv (by simpa [Fine] using hq)
    dsimp [PublicKernel, Paper, Fine]
    rw [hlocal]
  have hpair :
      (μ.cond (fun rv => Branch rv = true) hbranch).bind
          (fun rv =>
            (FDist.condLawGiven G.q Prod.fst id (Fine rv).1).map fun xy =>
              (xy, Paper rv)) =
        (μ.map fun rv => (Prod.fst (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.fst id cz.1).map fun xy => (xy, cz.2) := by
    simpa [μ, Fine, Paper, Branch, hbranch] using
      G.generalRaoConditionedSource_condBranch_bind_coarseQuestionKernel_eq_pair_bind
        n σ S hS i Prod.fst true hW
  have hmixed :
      ((μ.map fun rv => (Prod.fst (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.fst id cz.1).map fun xy => (xy, cz.2)) =
        (((μ.map fun rv => Prod.fst (Fine rv)).bind fun x =>
          FDist.condLawGiven G.q Prod.fst id x).bind fun xy =>
            (FDist.condLawGivenCoarse μ Fine Prod.fst Paper xy.1).map fun ζ =>
              (xy, ζ)) := by
    simpa [μ, Fine, Paper] using
      G.generalRaoConditionedSource_pair_bind_coarseQuestionKernel_eq_mixedProductTarget
        n σ S hS i Prod.fst hW
  calc
    Q.condFst true =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind PublicKernel := hstart
    _ =
        (μ.cond (fun rv => Branch rv = true) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q Prod.fst id (Fine rv).1).map fun xy =>
            (xy, Paper rv) := hkernel
    _ =
        (μ.map fun rv => (Prod.fst (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.fst id cz.1).map fun xy => (xy, cz.2) := hpair
    _ =
        (((μ.map fun rv => Prod.fst (Fine rv)).bind fun x =>
          FDist.condLawGiven G.q Prod.fst id x).bind fun xy =>
            (FDist.condLawGivenCoarse μ Fine Prod.fst Paper xy.1).map fun ζ =>
              (xy, ζ)) := hmixed

/-- For `i ∉ S`, the product law of `(V_i, (X_i, Y_i), A R_{-i})` conditioned on `V_i = false` is the
mixed law for Bob's question: sample `Y_i` given `W_S`, then `(X_i, Y_i)` from `G.q` given `Y_i`,
then the paper's `A R_{-i}` given `W_S` and `Y_i`. -/
theorem _root_.Games.Game.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_mixedProductTarget_right
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hiS : i ∉ S)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      (μ.map Xvar).bind fun x =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
              ((x.1.erase i).mask i,
                (xy, generalRaoPaperARMinusOfFullPublic S i x))
    (Q.condFst false) =
      (((μ.map fun rv => (rv.1 i).2).bind fun y =>
        FDist.condLawGiven G.q Prod.snd id y).bind fun xy =>
          (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Prod.snd
            (fun rv =>
              generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)) xy.2).map fun ζ => (xy, ζ)) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
    fun rv => rv.1 i
  let Paper : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
  let Branch : ((Fin n → X × Y) × (Fin n → Bool)) → Bool :=
    fun rv => (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i
  let PublicKernel : ((Fin n → X × Y) × (Fin n → Bool)) →
      FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) := fun rv =>
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S i qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv) i)).map fun xy =>
            (xy, Paper rv)
  let Q : FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    (μ.map Xvar).bind fun x =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i)).map fun xy =>
            ((x.1.erase i).mask i,
              (xy, generalRaoPaperARMinusOfFullPublic S i x))
  let hbranch : μ.probNNReal (fun rv => Branch rv = false) ≠ 0 :=
    by
      simpa [μ, Branch] using
        G.generalRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i false hW
  have hstart :
      Q.condFst false =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel := by
    simpa [μ, Xvar, Q, Branch, PublicKernel, Paper, hbranch] using
      G.generalRaoConditionedSource_branchPaperARMinus_productTarget_condFst_eq_cond_bind
        n σ S hS i false hW
  have hkernel :
      (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q Prod.snd id (Fine rv).2).map fun xy =>
            (xy, Paper rv) := by
    apply FDist.bind_eq_of_forall_pos_general
    intro rv hrv
    have hBranch : Branch rv = false := by
      by_contra hnot
      have hzero : (μ.cond (fun rv => Branch rv = false) hbranch).p rv = 0 := by
        rw [FDist.cond_apply_of_not_mem μ (fun rv => Branch rv = false) hbranch hnot]
      exact hrv hzero
    have hμrv : μ.p rv ≠ 0 :=
      FDist.point_ne_zero_of_cond_ne_zero_general μ (fun rv => Branch rv = false) hbranch rv hrv
    have hFineμ : (μ.map Fine).p (Fine rv) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero μ Fine hμrv
    have hqMap :
        (G.q.map id).p (Fine rv) ≠ 0 :=
      G.generalRaoConditionedSource_coarseTarget_support_le_q
        n σ S hS i id (Fine rv) hW
        (by simpa [μ, Fine] using hFineμ)
    have hq : G.q.p (Fine rv) ≠ 0 := by
      simpa [FDist.map_id] using hqMap
    have hv : rv.2 i = false := by
      have hmask := G.generalRaoARMinusOfSample_targetMask n σ S i rv.1 rv.2
      have hBranch' :
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i =
            false := by
        simpa [Branch] using hBranch
      exact hmask.symm.trans hBranch'
    have hlocal :=
      G.generalRaoFullCoordPublic_targetQuestion_condFst_eq_condLawGiven_right_of_not_mem
        n S i rv hiS hv (by simpa [Fine] using hq)
    dsimp [PublicKernel, Paper, Fine]
    rw [hlocal]
  have hpair :
      (μ.cond (fun rv => Branch rv = false) hbranch).bind
          (fun rv =>
            (FDist.condLawGiven G.q Prod.snd id (Fine rv).2).map fun xy =>
              (xy, Paper rv)) =
        (μ.map fun rv => (Prod.snd (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.snd id cz.1).map fun xy => (xy, cz.2) := by
    simpa [μ, Fine, Paper, Branch, hbranch] using
      G.generalRaoConditionedSource_condBranch_bind_coarseQuestionKernel_eq_pair_bind
        n σ S hS i Prod.snd false hW
  have hmixed :
      ((μ.map fun rv => (Prod.snd (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.snd id cz.1).map fun xy => (xy, cz.2)) =
        (((μ.map fun rv => Prod.snd (Fine rv)).bind fun y =>
          FDist.condLawGiven G.q Prod.snd id y).bind fun xy =>
            (FDist.condLawGivenCoarse μ Fine Prod.snd Paper xy.2).map fun ζ =>
              (xy, ζ)) := by
    simpa [μ, Fine, Paper] using
      G.generalRaoConditionedSource_pair_bind_coarseQuestionKernel_eq_mixedProductTarget
        n σ S hS i Prod.snd hW
  calc
    Q.condFst false =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind PublicKernel := hstart
    _ =
        (μ.cond (fun rv => Branch rv = false) hbranch).bind fun rv =>
          (FDist.condLawGiven G.q Prod.snd id (Fine rv).2).map fun xy =>
            (xy, Paper rv) := hkernel
    _ =
        (μ.map fun rv => (Prod.snd (Fine rv), Paper rv)).bind fun cz =>
          (FDist.condLawGiven G.q Prod.snd id cz.1).map fun xy => (xy, cz.2) := hpair
    _ =
        (((μ.map fun rv => Prod.snd (Fine rv)).bind fun y =>
          FDist.condLawGiven G.q Prod.snd id y).bind fun xy =>
            (FDist.condLawGivenCoarse μ Fine Prod.snd Paper xy.2).map fun ζ =>
              (xy, ζ)) := hmixed

end

end

end Games.Rao
