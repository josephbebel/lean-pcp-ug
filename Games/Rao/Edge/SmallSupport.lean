import Probability.FDist.TotalVariation.DataProcessingFiber
import Probability.FDist.ConditionalIndependence
import Probability.FDist.MapBind
import Probability.FDist.Pi.Disintegration
import Probability.FDist.Pi.Update
import Probability.FDist.Prod
import Probability.FDist.Information.PublicFiberTransfer
import Probability.FDist.TotalVariation.Triangle
import Games.Rao.Projection.Heavy
import Games.Rao.Averages
import Games.Rao.Edge.ConditionalIndependence
import Games.Rao.Edge.Sampling

/-!
# Small-support and TV estimates for edge-sampled Rao games

This file defines the finite probability objects of the small-`β` small-support argument in the
proof of Rao's Lemma 28, for edge-sampled projection games: the conditioned hidden-edge/mask
source, heavy-answer events, the public variables `R` and `R_{-i}`, and the conditional-fiber TV
costs of the variable `(A, R_{-i})`, both as printed (target mask bit erased) and in a
mask-retaining encoding.  It proves the heavy-answer bounds, the product laws after fixing public
data, and the public-fiber tensorization of Corollary 27, and uses them for the fixed-event TV
estimates of Claim 30.  Everything is stated at the level of total variation (statistical
distance), as in Rao's Corollary 27 and Claim 30.

The classes `RaoPaperFixedEventSmallSupportTv`, `RaoFixedEventSmallSupportTv` and
`RaoFixedEventSampleCompletionTv` record the fixed-event estimates as hypotheses for later files;
an instance of the first is proved in `Games.Rao.Edge.Paper.FixedEventProductLaw`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Probability.FDist

variable {Ω F C Z : Type*}
variable [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z]

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Two finite kernels give the same bind if they agree on every positive source atom. -/
theorem _root_.Probability.FDist.bind_congr_of_pos
    {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (κ η : α → FDist β)
    (h : ∀ a, μ.p a ≠ 0 → κ a = η a) :
    μ.bind κ = μ.bind η := by
  classical
  apply FDist.ext
  intro b
  rw [FDist.bind_apply (μ := μ) (κ := κ) (b := b),
    FDist.bind_apply (μ := μ) (κ := η) (b := b)]
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases ha : μ.p a = 0
  · simp [ha]
  · rw [h a ha]

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- If `(C, B, V)` factors as `(C, B)` times an independent `V`, then conditioning on a
positive `C` fiber keeps the same independent `V` factor. -/
theorem _root_.Probability.FDist.condLawGiven_pair_prod_of_joint_prod
    {Ω C B V : Type*} [Fintype Ω] [Fintype C] [Fintype B] [Fintype V]
    [DecidableEq C] [DecidableEq B] [DecidableEq V]
    [Nonempty B] [Nonempty V]
    (μ : FDist Ω) (Cvar : Ω → C) (Bvar : Ω → B) (Vvar : Ω → V)
    (ξ : FDist V)
    (hjoint :
      μ.map (fun ω => ((Cvar ω, Bvar ω), Vvar ω)) =
        (μ.map fun ω => (Cvar ω, Bvar ω)).prod ξ)
    (c : C)
    (hc : (μ.map Cvar).p c ≠ 0) :
    FDist.condLawGiven μ Cvar (fun ω => (Bvar ω, Vvar ω)) c =
      (FDist.condLawGiven μ Cvar Bvar c).prod ξ := by
  classical
  let Jfull : FDist (C × (B × V)) :=
    μ.map fun ω => (Cvar ω, (Bvar ω, Vvar ω))
  let Jassoc : FDist ((C × B) × V) :=
    μ.map fun ω => ((Cvar ω, Bvar ω), Vvar ω)
  let Jbase : FDist (C × B) :=
    μ.map fun ω => (Cvar ω, Bvar ω)
  have hfull_marg : Jfull.map Prod.fst = μ.map Cvar := by
    dsimp [Jfull]
    rw [FDist.map_map]
  have hbase_marg : Jbase.map Prod.fst = μ.map Cvar := by
    dsimp [Jbase]
    rw [FDist.map_map]
  apply FDist.ext
  intro z
  rcases z with ⟨b, v⟩
  unfold FDist.condLawGiven
  change (Jfull.condFst c).p (b, v) = ((Jbase.condFst c).prod ξ).p (b, v)
  rw [FDist.condFst_apply_of_marginal_ne_zero Jfull c (by
    rw [hfull_marg]
    exact hc) (b, v)]
  rw [FDist.prod_apply]
  rw [FDist.condFst_apply_of_marginal_ne_zero Jbase c (by
    rw [hbase_marg]
    exact hc) b]
  rw [hfull_marg, hbase_marg]
  have hassoc_point : Jfull.p (c, (b, v)) = Jassoc.p ((c, b), v) := by
    dsimp [Jfull, Jassoc]
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    simp [Prod.ext_iff, and_assoc]
  have hprod_point : Jassoc.p ((c, b), v) = Jbase.p (c, b) * ξ.p v := by
    have h := congrArg (fun ρ : FDist ((C × B) × V) => ρ.p ((c, b), v)) hjoint
    simpa [Jassoc, Jbase, FDist.prod_apply] using h
  rw [hassoc_point, hprod_point]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Product-conditioning TV tensorization restricted to a coordinate subtype.

The KL tensorization still runs over all coordinates, but Pinsker/Cauchy are applied only to the
selected coordinates.  This is the finite form needed by Rao's outside-coordinate fixed-event
estimate. -/
theorem _root_.Probability.FDist.conditioned_piFin_product_tv_sum_bound_subtype
    {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ}
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0)
    (P : Fin n → Prop) [DecidablePred P] :
    (∑ i : {i : Fin n // P i},
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i.1) (κ i.1))
      ≤
        Real.sqrt
          ((Fintype.card {i : Fin n // P i} : ℝ) *
            log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  let ν : Fin n → FDist α := fun i => ((FDist.pi κ).cond E hE).map fun xs => xs i
  let kl : Fin n → ℝ := fun i => relEnt (ν i) (κ i)
  have hsq :
      ∀ i : {i : Fin n // P i},
        (FDist.tv (ν i.1) (κ i.1)) ^ 2 ≤ kl i.1 := by
    intro i
    exact pinsker_loose (ν i.1) (κ i.1) (conditioned_piFin_coord_ac κ E hE i.1)
  have hsum :=
    sum_le_sqrt_card_mul_sum_of_sq_le
      (f := fun i : {i : Fin n // P i} => FDist.tv (ν i.1) (κ i.1))
      (e := fun i : {i : Fin n // P i} => kl i.1)
      hsq
  have hkl_nonneg : ∀ i : Fin n, 0 ≤ kl i := by
    intro i
    exact relEnt_nonneg (ν i) (κ i) (conditioned_piFin_coord_ac κ E hE i)
  have hsubtype_sum :
      (∑ i : {i : Fin n // P i}, kl i.1) =
        ∑ i : Fin n, if P i then kl i else 0 := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (f := kl) (p := P)]
    simp
  have hsubset :
      (∑ i : {i : Fin n // P i}, kl i.1) ≤ ∑ i : Fin n, kl i := by
    rw [hsubtype_sum]
    refine Finset.sum_le_sum ?_
    intro i _hi
    by_cases hi : P i
    · simp [hi]
    · simp [hi, hkl_nonneg i]
  have hKL :
      (∑ i : {i : Fin n // P i}, kl i.1) ≤
        log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact le_trans hsubset (conditioned_piFin_coord_relEnt_sum_bound κ E hE)
  have hprod :
      (Fintype.card {i : Fin n // P i} : ℝ) *
          (∑ i : {i : Fin n // P i}, kl i.1) ≤
        (Fintype.card {i : Fin n // P i} : ℝ) *
          log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg _)
  exact le_trans hsum (Real.sqrt_le_sqrt hprod)

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Finset-subtype version of `conditioned_piFin_product_tv_sum_bound_subtype`.

This uses the `Finset` coercion subtype instance, which is the natural instance produced by
Rao's outside-coordinate set `(Finset.univ \ S)`. -/
theorem _root_.Probability.FDist.conditioned_piFin_product_tv_sum_bound_finset
    {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ}
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0)
    (s : Finset (Fin n)) :
    (∑ i : {i // i ∈ s},
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i.1) (κ i.1))
      ≤
        Real.sqrt
          ((Fintype.card {i // i ∈ s} : ℝ) *
            log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  let ν : Fin n → FDist α := fun i => ((FDist.pi κ).cond E hE).map fun xs => xs i
  let kl : Fin n → ℝ := fun i => relEnt (ν i) (κ i)
  have hsq :
      ∀ i : {i // i ∈ s},
        (FDist.tv (ν i.1) (κ i.1)) ^ 2 ≤ kl i.1 := by
    intro i
    exact pinsker_loose (ν i.1) (κ i.1) (conditioned_piFin_coord_ac κ E hE i.1)
  have hsum :=
    sum_le_sqrt_card_mul_sum_of_sq_le
      (f := fun i : {i // i ∈ s} => FDist.tv (ν i.1) (κ i.1))
      (e := fun i : {i // i ∈ s} => kl i.1)
      hsq
  have hkl_nonneg : ∀ i : Fin n, 0 ≤ kl i := by
    intro i
    exact relEnt_nonneg (ν i) (κ i) (conditioned_piFin_coord_ac κ E hE i)
  have hsubtype_sum :
      (∑ i : {i // i ∈ s}, kl i.1) = ∑ i ∈ s, kl i := by
    simpa using (Finset.sum_attach (s := s) (f := kl))
  have hsubset :
      (∑ i : {i // i ∈ s}, kl i.1) ≤ ∑ i : Fin n, kl i := by
    rw [hsubtype_sum]
    calc
      ∑ i ∈ s, kl i ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), kl i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro i _hi; simp)
          (by intro i _hnot _hi; exact hkl_nonneg i)
      _ = ∑ i : Fin n, kl i := by simp
  have hKL :
      (∑ i : {i // i ∈ s}, kl i.1) ≤
        log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact le_trans hsubset (conditioned_piFin_coord_relEnt_sum_bound κ E hE)
  have hprod :
      (Fintype.card {i // i ∈ s} : ℝ) *
          (∑ i : {i // i ∈ s}, kl i.1) ≤
        (Fintype.card {i // i ∈ s} : ℝ) *
          log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg _)
  exact le_trans hsum (Real.sqrt_le_sqrt hprod)

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Data processing for a kernel comparison after forgetting or recoding the base point.

The right-hand side compares the packed laws `(a, b)`.  The left-hand side compares any
deterministic recoding `φ a b`, so it cannot have larger total variation distance. -/
theorem _root_.Probability.FDist.tv_bind_kernel_map_le_packed
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (base : FDist α) (K L : α → FDist β) (φ : α → β → γ) :
    FDist.tv
        (base.bind fun a => (K a).map fun b => φ a b)
        (base.bind fun a => (L a).map fun b => φ a b) ≤
      FDist.tv
        (base.bind fun a => (K a).map fun b => (a, b))
        (base.bind fun a => (L a).map fun b => (a, b)) := by
  classical
  let packK : FDist (α × β) :=
    base.bind fun a => (K a).map fun b => (a, b)
  let packL : FDist (α × β) :=
    base.bind fun a => (L a).map fun b => (a, b)
  let ψ : α × β → γ := fun z => φ z.1 z.2
  have hK : packK.map ψ = base.bind fun a => (K a).map fun b => φ a b := by
    dsimp [packK, ψ]
    rw [FDist.map_bind]
    congr
    funext a
    rw [FDist.map_map]
  have hL : packL.map ψ = base.bind fun a => (L a).map fun b => φ a b := by
    dsimp [packL, ψ]
    rw [FDist.map_bind]
    congr
    funext a
    rw [FDist.map_map]
  calc
    FDist.tv
        (base.bind fun a => (K a).map fun b => φ a b)
        (base.bind fun a => (L a).map fun b => φ a b)
        =
      FDist.tv (packK.map ψ) (packL.map ψ) := by
        rw [hK, hL]
    _ ≤ FDist.tv packK packL := FDist.tv_map_le packK packL ψ

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Averaged data processing for kernel comparisons after deterministic recoding.

This transports an already-averaged packed-law estimate to any deterministic recoding of the
packed samples. -/
theorem _root_.Probability.FDist.mixed_tv_bind_kernel_map_avg_le_packed
    {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
    (base : FDist α) (K L : α → ι → FDist β) (φ : α → β → γ)
    {ε : ℝ}
    (hpacked :
      ((∑ i : ι,
        FDist.tv
          (base.bind fun a => (K a i).map fun b => (a, b))
          (base.bind fun a => (L a i).map fun b => (a, b))) /
          (Fintype.card ι : ℝ)) ≤ ε) :
    ((∑ i : ι,
      FDist.tv
        (base.bind fun a => (K a i).map fun b => φ a b)
        (base.bind fun a => (L a i).map fun b => φ a b)) /
        (Fintype.card ι : ℝ)) ≤ ε := by
  classical
  let mappedTv : ι → ℝ := fun i =>
    FDist.tv
      (base.bind fun a => (K a i).map fun b => φ a b)
      (base.bind fun a => (L a i).map fun b => φ a b)
  let packedTv : ι → ℝ := fun i =>
    FDist.tv
      (base.bind fun a => (K a i).map fun b => (a, b))
      (base.bind fun a => (L a i).map fun b => (a, b))
  have hpoint : ∀ i : ι, mappedTv i ≤ packedTv i := by
    intro i
    dsimp [mappedTv, packedTv]
    exact FDist.tv_bind_kernel_map_le_packed base (fun a => K a i) (fun a => L a i) φ
  have hsum : (∑ i : ι, mappedTv i) ≤ ∑ i : ι, packedTv i := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have hcard_nonneg : 0 ≤ (Fintype.card ι : ℝ) := by
    positivity
  calc
    (∑ i : ι, mappedTv i) / (Fintype.card ι : ℝ) ≤
        (∑ i : ι, packedTv i) / (Fintype.card ι : ℝ) := by
          exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ ε := by
          simpa [packedTv] using hpacked

/-- Averaged conditional-fiber Pinsker/Jensen conversion over an arbitrary finite index type. -/
theorem _root_.Probability.FDist.mixed_condFiberTv_avg_le_of_condFiberRelEnt_avg
    {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty Z]
    (μ : FDist Ω)
    (Fine : ι → Ω → F)
    (Coarse : ι → F → C)
    (Zvar : ι → Ω → Z)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (hrel :
      ((∑ i : ι,
        FDist.condFiberRelEnt μ (Fine i) (Coarse i) (Zvar i)) /
          (Fintype.card ι : ℝ)) ≤ ε ^ 2) :
    ((∑ i : ι,
      FDist.condFiberTv μ (Fine i) (Coarse i) (Zvar i)) /
        (Fintype.card ι : ℝ)) ≤ ε := by
  classical
  let tvCost : ι → ℝ := fun i =>
    FDist.condFiberTv μ (Fine i) (Coarse i) (Zvar i)
  let relCost : ι → ℝ := fun i =>
    FDist.condFiberRelEnt μ (Fine i) (Coarse i) (Zvar i)
  have hpoint :
      ∀ i : ι, tvCost i ≤ Real.sqrt (relCost i) := by
    intro i
    exact FDist.weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
      μ (Fine i) (Coarse i) (Zvar i)
  have hsum :
      (∑ i : ι, tvCost i) ≤ ∑ i : ι, Real.sqrt (relCost i) := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have htv_avg :
      (∑ i : ι, tvCost i) / (Fintype.card ι : ℝ) ≤
        (∑ i : ι, Real.sqrt (relCost i)) / (Fintype.card ι : ℝ) := by
    exact div_le_div_of_nonneg_right hsum (by positivity)
  have hnonneg : ∀ i : ι, 0 ≤ relCost i := by
    intro i
    exact FDist.condFiberRelEnt_nonneg_auto μ (Fine i) (Coarse i) (Zvar i)
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    exact Finset.univ_nonempty
  have hsqrt_avg :
      (∑ i : ι, Real.sqrt (relCost i)) / (Fintype.card ι : ℝ) ≤
        Real.sqrt ((∑ i : ι, relCost i) / (Fintype.card ι : ℝ)) := by
    have h :=
      avgOnFinset_sqrt_le_sqrt_avgOnFinset
        (Finset.univ : Finset ι) relCost
        (by
          intro i _hi
          exact hnonneg i)
    rw [avgOnFinset_eq_div_of_nonempty huniv] at h
    rw [avgOnFinset_eq_div_of_nonempty huniv] at h
    simpa using h
  have hrel' :
      (∑ i : ι, relCost i) / (Fintype.card ι : ℝ) ≤ ε ^ 2 := by
    simpa [relCost] using hrel
  have hsqrt_rel :
      Real.sqrt ((∑ i : ι, relCost i) / (Fintype.card ι : ℝ)) ≤
        Real.sqrt (ε ^ 2) :=
    Real.sqrt_le_sqrt hrel'
  calc
    (∑ i : ι, FDist.condFiberTv μ (Fine i) (Coarse i) (Zvar i)) /
        (Fintype.card ι : ℝ)
        =
      (∑ i : ι, tvCost i) / (Fintype.card ι : ℝ) := by
        rfl
    _ ≤ (∑ i : ι, Real.sqrt (relCost i)) / (Fintype.card ι : ℝ) := htv_avg
    _ ≤ Real.sqrt ((∑ i : ι, relCost i) / (Fintype.card ι : ℝ)) := hsqrt_avg
    _ ≤ Real.sqrt (ε ^ 2) := hsqrt_rel
    _ = ε := by
        rw [Real.sqrt_sq hε]

omit [Fintype Ω] [Fintype F] [Fintype C] in
/-- Probability of an event inside a positive first-coordinate fiber. -/
theorem _root_.Probability.FDist.condFst_probNNReal_eq_of_marginal_ne_zero
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : FDist (α × β)) [Nonempty β]
    (a : α) (E : β → Prop) [DecidablePred E]
    (ha : (μ.map Prod.fst).p a ≠ 0) :
    (μ.condFst a).probNNReal E =
      μ.probNNReal (fun z : α × β => z.1 = a ∧ E z.2) / (μ.map Prod.fst).p a := by
  classical
  unfold FDist.probNNReal
  calc
    (∑ b : β, if E b then (μ.condFst a).p b else 0)
        =
      (∑ b : β, if E b then μ.p (a, b) / (μ.map Prod.fst).p a else 0) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hbE : E b
        · simp [hbE, FDist.condFst_apply_of_marginal_ne_zero μ a ha b]
        · simp [hbE]
    _ =
      (∑ b : β, if E b then μ.p (a, b) else 0) / (μ.map Prod.fst).p a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        by_cases hbE : E b <;> simp [hbE]
    _ =
      (∑ z : α × β, if z.1 = a ∧ E z.2 then μ.p z else 0) /
        (μ.map Prod.fst).p a := by
        congr 1
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ha' ha'
          have hne : a' ≠ a := ha'
          simp [hne]
        · intro hmem
          simp at hmem

omit [Fintype Ω] [Fintype F] [Fintype C] in
/-- Mass of a pushforward after conditioning on a positive event. -/
theorem _root_.Probability.FDist.cond_map_apply
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) (f : α → β) (b : β) :
    ((μ.cond E hE).map f).p b =
      μ.probNNReal (fun a => E a ∧ f a = b) / μ.probNNReal E := by
  classical
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  calc
    (∑ a : α, if f a = b then (μ.cond E hE).p a else 0)
        =
      (∑ a : α, if E a ∧ f a = b then μ.p a / μ.probNNReal E else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hEa : E a
        · by_cases hfb : f a = b
          · simp [hEa, hfb, FDist.cond_apply_of_mem]
          · simp [hEa, hfb]
        · simp [hEa, FDist.cond_apply_of_not_mem]
    _ =
      (∑ a : α, if E a ∧ f a = b then μ.p a else 0) / μ.probNNReal E := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases h : E a ∧ f a = b <;> simp [h]

omit [Fintype Ω] [Fintype F] [Fintype C] in
/-- A positive subevent forces every containing event to have positive mass. -/
theorem _root_.Probability.FDist.probNNReal_ne_zero_of_mono
    {α : Type*} [Fintype α]
    (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hEF : ∀ a, E a → F a)
    (hE : μ.probNNReal E ≠ 0) :
    μ.probNNReal F ≠ 0 := by
  intro hF
  have hle : μ.probNNReal E ≤ μ.probNNReal F := μ.probNNReal_mono hEF
  have hE0 : μ.probNNReal E = 0 := by
    exact le_antisymm (by simpa [hF] using hle) (zero_le)
  exact hE hE0

/-- A positive fine value under a conditioned source gives a positive public-fiber event whenever
the public-fiber event is exactly the same source event.

This is the positivity-only companion to
`condFst_cond_event_eq_condLawGiven_cond_of_event_iff`. -/
theorem _root_.Probability.FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
    {D : Type*} [Fintype D]
    [DecidableEq C] [DecidableEq D] [Nonempty Z]
    (μ : FDist Ω) (W : Ω → Prop) [DecidablePred W]
    (Cvar : Ω → C) (Fine : Ω → D) (Zvar : Ω → Z)
    (c : C) (d : D) (E : Z → Prop) [DecidablePred E]
    (hW : μ.probNNReal W ≠ 0)
    (hd : ((μ.cond W hW).map Fine).p d ≠ 0)
    (hiff : ∀ ω, Cvar ω = c ∧ E (Zvar ω) ↔ W ω ∧ Fine ω = d) :
    (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).probNNReal E) ≠ 0 := by
  classical
  let J : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Cvar := by
    dsimp [J]
    rw [FDist.map_map]
  have hwfine : μ.probNNReal (fun ω => W ω ∧ Fine ω = d) ≠ 0 := by
    intro hzero
    apply hd
    rw [FDist.cond_map_apply μ W hW Fine d]
    simp [hzero]
  have hpublic :
      μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) ≠ 0 := by
    rw [μ.probNNReal_congr hiff]
    exact hwfine
  have hc : (μ.map Cvar).p c ≠ 0 := by
    rw [FDist.map_apply]
    exact FDist.probNNReal_ne_zero_of_mono μ
      (fun ω => Cvar ω = c ∧ E (Zvar ω))
      (fun ω => Cvar ω = c)
      (fun ω hω => hω.1)
      hpublic
  have hJc : (J.map Prod.fst).p c ≠ 0 := by
    rw [hJfst]
    exact hc
  rw [FDist.condFst_probNNReal_eq_of_marginal_ne_zero J c E hJc]
  rw [hJfst]
  have hJevent :
      J.probNNReal (fun z : C × Z => z.1 = c ∧ E z.2) =
        μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) := by
    dsimp [J]
    rw [FDist.probNNReal_map_preimage]
  rw [hJevent]
  exact div_ne_zero hpublic hc

/-- Conditioning a public fiber and then an output event agrees with conditioning the source on
the corresponding event and fine value.

This finite fixed-event identity turns Rao's public-fiber product laws into product laws under
the won-set conditioned source. -/
theorem _root_.Probability.FDist.condFst_cond_event_eq_condLawGiven_cond_of_event_iff
    {D : Type*} [Fintype D]
    [DecidableEq C] [DecidableEq D] [DecidableEq Z] [Nonempty Z]
    (μ : FDist Ω) (W : Ω → Prop) [DecidablePred W]
    (Cvar : Ω → C) (Fine : Ω → D) (Zvar : Ω → Z)
    (c : C) (d : D) (E : Z → Prop) [DecidablePred E]
    (hW : μ.probNNReal W ≠ 0)
    (hc : (μ.map Cvar).p c ≠ 0)
    (hE : (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).probNNReal E) ≠ 0)
    (hd : ((μ.cond W hW).map Fine).p d ≠ 0)
    (hiff : ∀ ω, Cvar ω = c ∧ E (Zvar ω) ↔ W ω ∧ Fine ω = d) :
    (((μ.map fun ω => (Cvar ω, Zvar ω)).condFst c).cond E hE) =
      FDist.condLawGiven (μ.cond W hW) Fine Zvar d := by
  classical
  let J : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  let K : FDist (D × Z) := (μ.cond W hW).map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Cvar := by
    dsimp [J]
    rw [FDist.map_map]
  have hKfst : K.map Prod.fst = (μ.cond W hW).map Fine := by
    dsimp [K]
    rw [FDist.map_map]
  have hJc : (J.map Prod.fst).p c ≠ 0 := by
    rw [hJfst]
    exact hc
  have hKd : (K.map Prod.fst).p d ≠ 0 := by
    rw [hKfst]
    exact hd
  have hpublic_event :
      μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) =
        μ.probNNReal (fun ω => W ω ∧ Fine ω = d) := by
    exact μ.probNNReal_congr hiff
  have hfiber_event :
      (J.condFst c).probNNReal E =
        μ.probNNReal (fun ω => W ω ∧ Fine ω = d) / (μ.map Cvar).p c := by
    rw [FDist.condFst_probNNReal_eq_of_marginal_ne_zero J c E hJc]
    rw [hJfst]
    have hJevent :
        J.probNNReal (fun z : C × Z => z.1 = c ∧ E z.2) =
          μ.probNNReal (fun ω => Cvar ω = c ∧ E (Zvar ω)) := by
      dsimp [J]
      rw [FDist.probNNReal_map_preimage]
    rw [hJevent, hpublic_event]
  have hwfine : μ.probNNReal (fun ω => W ω ∧ Fine ω = d) ≠ 0 := by
    intro hzero
    apply hd
    rw [FDist.cond_map_apply μ W hW Fine d]
    simp [hzero]
  have hcancel :
      ∀ {a b m : NNReal}, m ≠ 0 → (a / m) / (b / m) = a / b := by
    intro a b m hm
    field_simp [hm]
  apply FDist.ext
  intro z
  unfold FDist.condLawGiven
  change (((J.condFst c).cond E hE).p z) = (K.condFst d).p z
  by_cases hzE : E z
  · rw [FDist.cond_apply_of_mem _ E hE hzE]
    rw [FDist.condFst_apply_of_marginal_ne_zero J c hJc z]
    rw [FDist.condFst_apply_of_marginal_ne_zero K d hKd z]
    have hKden :
        (K.map Prod.fst).p d =
          μ.probNNReal (fun ω => W ω ∧ Fine ω = d) / μ.probNNReal W := by
      rw [hKfst]
      exact FDist.cond_map_apply μ W hW Fine d
    have hKnum :
        K.p (d, z) = J.p (c, z) / μ.probNNReal W := by
      dsimp [K, J]
      rw [FDist.cond_map_apply μ W hW (fun ω => (Fine ω, Zvar ω)) (d, z)]
      rw [FDist.map_apply]
      congr 1
      apply μ.probNNReal_congr
      intro ω
      constructor
      · intro hω
        rcases hω with ⟨hWω, hpair⟩
        have hfine : Fine ω = d := (Prod.ext_iff.mp hpair).1
        have hz : Zvar ω = z := (Prod.ext_iff.mp hpair).2
        have hpub := (hiff ω).mpr ⟨hWω, hfine⟩
        exact Prod.ext hpub.1 hz
      · intro hω
        have hcω : Cvar ω = c := (Prod.ext_iff.mp hω).1
        have hz : Zvar ω = z := (Prod.ext_iff.mp hω).2
        have hWfine := (hiff ω).mp ⟨hcω, by simpa [hz] using hzE⟩
        exact ⟨hWfine.1, Prod.ext hWfine.2 hz⟩
    rw [hfiber_event, hKden, hKnum]
    rw [hJfst]
    rw [hcancel hc, hcancel hW]
  · rw [FDist.cond_apply_of_not_mem _ E hE hzE]
    rw [FDist.condFst_apply_of_marginal_ne_zero K d hKd z]
    have hKnum_zero : K.p (d, z) = 0 := by
      dsimp [K]
      rw [FDist.cond_map_apply μ W hW (fun ω => (Fine ω, Zvar ω)) (d, z)]
      have hzero :
          μ.probNNReal (fun ω => W ω ∧ (Fine ω, Zvar ω) = (d, z)) = 0 := by
        unfold FDist.probNNReal
        rw [Finset.sum_eq_zero]
        intro ω _hω
        by_cases hωevent : W ω ∧ (Fine ω, Zvar ω) = (d, z)
        · rcases hωevent with ⟨hWω, hpair⟩
          have hfine : Fine ω = d := (Prod.ext_iff.mp hpair).1
          have hz : Zvar ω = z := (Prod.ext_iff.mp hpair).2
          have hpub := (hiff ω).mpr ⟨hWω, hfine⟩
          exact False.elim (hzE (by simpa [hz] using hpub.2))
        · by_cases hWω : W ω
          · by_cases hfine : Fine ω = d
            · by_cases hz : Zvar ω = z
              · exact False.elim (hωevent ⟨hWω, Prod.ext hfine hz⟩)
              · simp [hWω, hfine, hz]
            · simp [hWω, hfine]
          · simp [hWω]
      rw [hzero]
      simp
    rw [hKnum_zero]
    simp

omit [Fintype C] in
/-- A positive conditional fiber point gives a positive joint point. -/
theorem _root_.Probability.FDist.pair_map_ne_zero_of_condLawGiven_ne_zero
    {B : Type*} [Fintype B] [DecidableEq F] [DecidableEq B]
    [Nonempty B]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hb : (FDist.condLawGiven μ Fine Base f).p b ≠ 0) :
    (μ.map fun ω => (Fine ω, Base ω)).p (f, b) ≠ 0 := by
  classical
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hMf : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  intro hzero
  apply hb
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hMf b]
  rw [hzero]
  simp

omit [Fintype C] in
/-- A positive joint point gives a positive conditional fiber point when the public marginal is
positive. -/
theorem _root_.Probability.FDist.condLawGiven_ne_zero_of_pair_map_ne_zero
    {B : Type*} [Fintype B] [DecidableEq F] [DecidableEq B]
    [Nonempty B]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hpair : (μ.map fun ω => (Fine ω, Base ω)).p (f, b) ≠ 0) :
    (FDist.condLawGiven μ Fine Base f).p b ≠ 0 := by
  classical
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hMf : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  unfold FDist.condLawGiven
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hMf b]
  exact div_ne_zero hpair hMf

omit [Fintype Ω] [Fintype C] in
theorem _root_.Probability.FDist.bind_pair_right_apply
    (base : FDist F) (K : F → FDist Z) (f : F) (z : Z) :
    (base.bind fun f' => (K f').map fun z' => (f', z')).p (f, z) =
      base.p f * (K f).p z := by
  classical
  rw [FDist.bind_apply]
  rw [Finset.sum_eq_single f]
  · rw [FDist.pair_right_map_apply_self]
  · intro f' _hf' hf'
    have hne : f' ≠ f := hf'
    rw [FDist.pair_right_map_apply_of_left_ne (K f') hne z]
    simp
  · intro hf
    simp at hf

omit [Fintype Ω] [Fintype C] in
theorem _root_.Probability.FDist.tv_bind_pair_right_eq_fiberTv
    (base : FDist F) (K L : F → FDist Z) :
    FDist.tv
        (base.bind fun f => (K f).map fun z => (f, z))
        (base.bind fun f => (L f).map fun z => (f, z)) =
      FDist.fiberTv base K L := by
  classical
  unfold FDist.tv FDist.fiberTv
  rw [Fintype.sum_prod_type]
  calc
    (1 / 2 : ℝ) *
        ∑ f : F, ∑ z : Z,
          |(((base.bind fun f => (K f).map fun z => (f, z)).p (f, z) : NNReal) : ℝ) -
            (((base.bind fun f => (L f).map fun z => (f, z)).p (f, z) : NNReal) : ℝ)|
        =
      (1 / 2 : ℝ) *
        ∑ f : F, ∑ z : Z,
          |(base.p f : ℝ) * ((K f).p z : ℝ) -
            (base.p f : ℝ) * ((L f).p z : ℝ)| := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro f _hf
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [FDist.bind_pair_right_apply, FDist.bind_pair_right_apply]
        simp only [NNReal.coe_mul]
    _ =
      ∑ f : F, (base.p f : ℝ) *
        ((1 / 2 : ℝ) * ∑ z : Z, |((K f).p z : ℝ) - ((L f).p z : ℝ)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro f _hf
        calc
          (1 / 2 : ℝ) *
              ∑ z : Z,
                |(base.p f : ℝ) * ((K f).p z : ℝ) -
                  (base.p f : ℝ) * ((L f).p z : ℝ)|
              =
            (1 / 2 : ℝ) *
              ∑ z : Z, (base.p f : ℝ) *
                |((K f).p z : ℝ) - ((L f).p z : ℝ)| := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro z _hz
              rw [← mul_sub]
              rw [abs_mul]
              rw [abs_of_nonneg (NNReal.coe_nonneg (base.p f))]
          _ =
            (base.p f : ℝ) *
              ((1 / 2 : ℝ) * ∑ z : Z,
                |((K f).p z : ℝ) - ((L f).p z : ℝ)|) := by
              rw [← Finset.mul_sum]
              ring
    _ =
      ∑ f : F, (base.p f : ℝ) *
        FDist.tv (K f) (L f) := by
        rfl

/-- Conditional-fiber TV as TV between the true joint `(Fine, Z)` law and the law that samples
`Fine` first and then the corresponding coarse fiber. -/
theorem _root_.Probability.FDist.condFiberTv_eq_tv_joint_bind_coarse
    [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    FDist.condFiberTv μ Fine Coarse Zvar =
      FDist.tv
        (μ.map fun ω => (Fine ω, Zvar ω))
        ((μ.map Fine).bind fun f =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)) := by
  classical
  let J : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  have htrue :
      (μ.map Fine).bind (fun f =>
          (FDist.condLawGiven μ Fine Zvar f).map fun z => (f, z)) =
        μ.map fun ω => (Fine ω, Zvar ω) := by
    dsimp [FDist.condLawGiven]
    rw [← hJfst]
    exact FDist.bind_fst_condFst J
  unfold FDist.condFiberTv
  rw [← FDist.tv_bind_pair_right_eq_fiberTv]
  rw [htrue]

/-- If one samples the fine variable and then resamples `Z` from the conditional law given
only its coarse image, the resulting `(coarse, Z)` law is the original coarse joint law.

This is the finite-distribution form of the endpoint-coarsening disintegration used in Rao's
`R_{-i}` comparison: forgetting the fine edge down to an endpoint and then conditioning only on
that endpoint does not change the endpoint/observable joint law. -/
theorem _root_.Probability.FDist.bind_fine_condLawGivenCoarse_pair_eq_coarse_joint
    [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    (μ.map Fine).bind (fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z =>
          (Coarse f, z)) =
      μ.map fun ω => (Coarse (Fine ω), Zvar ω) := by
  classical
  let Cvar : Ω → C := fun ω => Coarse (Fine ω)
  let J : FDist (C × Z) := μ.map fun ω => (Cvar ω, Zvar ω)
  have hmap : (μ.map Fine).map Coarse = μ.map Cvar := by
    dsimp [Cvar]
    rw [FDist.map_map]
  have hJfst : J.map Prod.fst = μ.map Cvar := by
    dsimp [J, Cvar]
    rw [FDist.map_map]
  calc
    (μ.map Fine).bind (fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z =>
          (Coarse f, z))
        =
      ((μ.map Fine).map Coarse).bind (fun c =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar c).map fun z => (c, z)) := by
        let κ : C → FDist (C × Z) := fun c =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar c).map fun z => (c, z)
        change (μ.map Fine).bind (fun f => κ (Coarse f)) =
          ((μ.map Fine).map Coarse).bind κ
        rw [← FDist.map_bind_left]
    _ =
      (μ.map Cvar).bind (fun c =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar c).map fun z => (c, z)) := by
        rw [hmap]
    _ = J := by
        dsimp [FDist.condLawGivenCoarse]
        rw [← hJfst]
        exact FDist.bind_fst_condFst J
    _ = μ.map fun ω => (Coarse (Fine ω), Zvar ω) := by
        rfl

/-- Resampling `Z` from the coarse conditional law after drawing the fine variable preserves
the original `Z` marginal. -/
theorem _root_.Probability.FDist.bind_fine_condLawGivenCoarse_marginal_eq
    [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    (μ.map Fine).bind (fun f =>
        FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)) =
      μ.map Zvar := by
  classical
  have hpair :=
    FDist.bind_fine_condLawGivenCoarse_pair_eq_coarse_joint
      (μ := μ) (Fine := Fine) (Coarse := Coarse) (Zvar := Zvar)
  calc
    (μ.map Fine).bind (fun f =>
        FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f))
        =
      ((μ.map Fine).bind (fun f =>
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z =>
            (Coarse f, z))).map Prod.snd := by
        rw [FDist.map_bind]
        congr
        funext f
        simp [FDist.map_map]
        change FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f) =
          (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map id
        rw [FDist.map_id]
    _ = (μ.map fun ω => (Coarse (Fine ω), Zvar ω)).map Prod.snd := by
        rw [hpair]
    _ = μ.map Zvar := by
        rw [FDist.map_map]

/-- Swapped version of `bind_fine_condLawGivenCoarse_marginal_eq`, stated as the first
coordinate marginal of the ideal `(Z, fine)` joint. -/
theorem _root_.Probability.FDist.bind_fine_condLawGivenCoarse_swap_fst_eq_marginal
    [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    ((μ.map Fine).bind (fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z =>
          (z, f))).map Prod.fst =
      μ.map Zvar := by
  classical
  calc
    ((μ.map Fine).bind (fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z =>
          (z, f))).map Prod.fst
        =
      (μ.map Fine).bind (fun f =>
        FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)) := by
        rw [FDist.map_bind]
        congr
        funext f
        simp [FDist.map_map]
        change (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map id =
          FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)
        rw [FDist.map_id]
    _ = μ.map Zvar := by
        exact FDist.bind_fine_condLawGivenCoarse_marginal_eq
          (μ := μ) (Fine := Fine) (Coarse := Coarse) (Zvar := Zvar)

/-- The swapped endpoint-coarse ideal joint can be disintegrated over its observable marginal.

This writes the ideal law in the same `base.bind kernel` form as public-fiber tensorization:
the base is the original `Z` marginal, and the kernel is the posterior over fine values in the
coarse-resampled ideal joint. -/
theorem _root_.Probability.FDist.bind_fine_condLawGivenCoarse_swap_eq_marginal_bind_condFst
    [Nonempty F] [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    let J : FDist (Z × F) :=
      (μ.map Fine).bind fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
    (μ.map Zvar).bind (fun z => (J.condFst z).map fun f => (z, f)) = J := by
  classical
  let J : FDist (Z × F) :=
    (μ.map Fine).bind fun f =>
      (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
  have hfst : J.map Prod.fst = μ.map Zvar := by
    dsimp [J]
    exact FDist.bind_fine_condLawGivenCoarse_swap_fst_eq_marginal
      (μ := μ) (Fine := Fine) (Coarse := Coarse) (Zvar := Zvar)
  calc
    (μ.map Zvar).bind (fun z => (J.condFst z).map fun f => (z, f))
        =
      (J.map Prod.fst).bind (fun z => (J.condFst z).map fun f => (z, f)) := by
        rw [hfst]
    _ = J := by
        exact FDist.bind_fst_condFst J

/-- The true `(observable, fine)` joint and the endpoint-coarse ideal joint have the same
observable marginal, so their TV is exactly the observable-fiber average of the true fine
posterior versus the ideal fine posterior.

This is the abstract disintegration identity behind Rao's fixed-event `R_{-i}` endpoint
comparison: after resampling the observable from an endpoint-coarse fiber, the remaining cost is
precisely the average over observable fibers. -/
theorem _root_.Probability.FDist.tv_true_fine_coarseIdeal_eq_fiberTv_condLawGiven
    [Nonempty F] [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    let J : FDist (Z × F) :=
      (μ.map Fine).bind fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
    FDist.tv (μ.map fun ω => (Zvar ω, Fine ω)) J =
      FDist.fiberTv (μ.map Zvar)
        (fun z => FDist.condLawGiven μ Zvar Fine z)
        (fun z => J.condFst z) := by
  classical
  let P : FDist (Z × F) := μ.map fun ω => (Zvar ω, Fine ω)
  let J : FDist (Z × F) :=
    (μ.map Fine).bind fun f =>
      (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
  have hPfst : P.map Prod.fst = μ.map Zvar := by
    dsimp [P]
    rw [FDist.map_map]
  have hJfst : J.map Prod.fst = μ.map Zvar := by
    dsimp [J]
    exact FDist.bind_fine_condLawGivenCoarse_swap_fst_eq_marginal
      (μ := μ) (Fine := Fine) (Coarse := Coarse) (Zvar := Zvar)
  have hfst : P.map Prod.fst = J.map Prod.fst := by
    rw [hPfst, hJfst]
  calc
    FDist.tv (μ.map fun ω => (Zvar ω, Fine ω)) J
        = FDist.tv P J := by
          rfl
    _ =
      FDist.fiberTv (P.map Prod.fst)
        (fun z => P.condFst z)
        (fun z => J.condFst z) := by
        exact FDist.tv_eq_fiberTv_condFst_of_map_fst_eq P J hfst
    _ =
      FDist.fiberTv (μ.map Zvar)
        (fun z => FDist.condLawGiven μ Zvar Fine z)
        (fun z => J.condFst z) := by
        rw [hPfst]
        rfl

omit [Fintype Ω] [Fintype C] in
/-- Swapping the two coordinates of a finite product preserves total variation. -/
theorem _root_.Probability.FDist.tv_map_prod_swap (P Q : FDist (F × Z)) :
    FDist.tv (P.map fun x => (x.2, x.1)) (Q.map fun x => (x.2, x.1)) =
      FDist.tv P Q := by
  classical
  let swapF : F × Z → Z × F := fun x => (x.2, x.1)
  let swapZ : Z × F → F × Z := fun x => (x.2, x.1)
  apply le_antisymm
  · exact FDist.tv_map_le P Q swapF
  · have h := FDist.tv_map_le (P.map swapF) (Q.map swapF) swapZ
    rw [FDist.map_map, FDist.map_map] at h
    have hid : (fun x : F × Z => swapZ (swapF x)) = id := by
      funext x
      cases x
      rfl
    rw [hid, FDist.map_id, FDist.map_id] at h
    exact h

/-- The observable-fiber form of the endpoint-coarse ideal comparison is the same TV quantity as
the usual conditional-fiber TV with `Fine` as the hidden fine variable.

The two forms are just disintegrations of the same pair of swapped joint laws. -/
theorem _root_.Probability.FDist.fiberTv_true_fine_coarseIdeal_eq_condFiberTv
    [Nonempty F] [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    let J : FDist (Z × F) :=
      (μ.map Fine).bind fun f =>
        (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
    FDist.fiberTv (μ.map Zvar)
      (fun z => FDist.condLawGiven μ Zvar Fine z)
      (fun z => J.condFst z) =
      FDist.condFiberTv μ Fine Coarse Zvar := by
  classical
  let Pz : FDist (Z × F) := μ.map fun ω => (Zvar ω, Fine ω)
  let Jz : FDist (Z × F) :=
    (μ.map Fine).bind fun f =>
      (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (z, f)
  let Pf : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  let Jf : FDist (F × Z) :=
    (μ.map Fine).bind fun f =>
      (FDist.condLawGivenCoarse μ Fine Coarse Zvar (Coarse f)).map fun z => (f, z)
  have hfiber :=
    FDist.tv_true_fine_coarseIdeal_eq_fiberTv_condLawGiven
      (μ := μ) (Fine := Fine) (Coarse := Coarse) (Zvar := Zvar)
  have hcond :=
    FDist.condFiberTv_eq_tv_joint_bind_coarse μ Fine Coarse Zvar
  have hPswap : Pf.map (fun x => (x.2, x.1)) = Pz := by
    dsimp [Pf, Pz]
    rw [FDist.map_map]
  have hJswap : Jf.map (fun x => (x.2, x.1)) = Jz := by
    dsimp [Jf, Jz]
    rw [FDist.map_bind]
    congr
    funext f
    rw [FDist.map_map]
  have hswap :
      FDist.tv Pz Jz = FDist.tv Pf Jf := by
    have h := FDist.tv_map_prod_swap Pf Jf
    simpa [hPswap, hJswap] using h
  calc
    FDist.fiberTv (μ.map Zvar)
        (fun z => FDist.condLawGiven μ Zvar Fine z)
        (fun z => Jz.condFst z)
        =
      FDist.tv Pz Jz := by
        simpa [Jz] using hfiber.symm
    _ = FDist.tv Pf Jf := hswap
    _ = FDist.condFiberTv μ Fine Coarse Zvar := by
        simpa [Pf, Jf] using hcond.symm

omit [Fintype Ω] [Fintype C] in
theorem _root_.Probability.FDist.fiberTv_condFst_le_two_tv
    [Nonempty Z] (P Q : FDist (F × Z)) :
    FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f) ≤
      2 * FDist.tv P Q := by
  classical
  let PF : FDist F := P.map Prod.fst
  let QF : FDist F := Q.map Prod.fst
  let Ppack : FDist (F × Z) :=
    PF.bind fun f => (P.condFst f).map fun z => (f, z)
  let QpackSame : FDist (F × Z) :=
    PF.bind fun f => (Q.condFst f).map fun z => (f, z)
  let Qpack : FDist (F × Z) :=
    QF.bind fun f => (Q.condFst f).map fun z => (f, z)
  have hPpack : Ppack = P := by
    dsimp [Ppack, PF]
    exact FDist.bind_fst_condFst P
  have hQpack : Qpack = Q := by
    dsimp [Qpack, QF]
    exact FDist.bind_fst_condFst Q
  have hfiber :
      FDist.fiberTv PF (fun f => P.condFst f) (fun f => Q.condFst f) =
        FDist.tv Ppack QpackSame := by
    dsimp [Ppack, QpackSame]
    rw [FDist.tv_bind_pair_right_eq_fiberTv]
  have hsame :
      FDist.tv QpackSame Qpack ≤ FDist.tv PF QF := by
    dsimp [QpackSame, Qpack]
    exact FDist.tv_bind_le PF QF (fun f => (Q.condFst f).map fun z => (f, z))
  have hmarg : FDist.tv PF QF ≤ FDist.tv P Q := by
    dsimp [PF, QF]
    exact FDist.tv_map_le P Q Prod.fst
  calc
    FDist.fiberTv (P.map Prod.fst) (fun f => P.condFst f) (fun f => Q.condFst f)
        = FDist.fiberTv PF (fun f => P.condFst f) (fun f => Q.condFst f) := by
          rfl
    _ = FDist.tv Ppack QpackSame := hfiber
    _ ≤ FDist.tv Ppack Qpack + FDist.tv Qpack QpackSame := by
          simpa [FDist.tv_comm] using FDist.tv_triangle Ppack Qpack QpackSame
    _ ≤ FDist.tv P Q + FDist.tv P Q := by
          have hleft : FDist.tv Ppack Qpack ≤ FDist.tv P Q := by
            simp [hPpack, hQpack]
          have hright : FDist.tv Qpack QpackSame ≤ FDist.tv P Q := by
            rw [FDist.tv_comm]
            exact le_trans hsame hmarg
          linarith
    _ = 2 * FDist.tv P Q := by ring

omit [Fintype Ω] [Fintype C] in
theorem _root_.Probability.FDist.weighted_sum_le_weighted_sum_add_two_tv
    (base base' : FDist F) (t : F → ℝ)
    (h0 : ∀ f, 0 ≤ t f) (h1 : ∀ f, t f ≤ 1) :
    (∑ f, (base.p f : ℝ) * t f) ≤
      (∑ f, (base'.p f : ℝ) * t f) + 2 * FDist.tv base base' := by
  classical
  have hpoint :
      ∀ f : F,
        (base.p f : ℝ) * t f ≤
          (base'.p f : ℝ) * t f +
            |(base.p f : ℝ) - (base'.p f : ℝ)| := by
    intro f
    have ht0 := h0 f
    have ht1 := h1 f
    have hdiff :
        ((base.p f : ℝ) - (base'.p f : ℝ)) * t f ≤
          |(base.p f : ℝ) - (base'.p f : ℝ)| := by
      calc
        ((base.p f : ℝ) - (base'.p f : ℝ)) * t f
            ≤ |(base.p f : ℝ) - (base'.p f : ℝ)| * t f := by
              exact mul_le_mul_of_nonneg_right (le_abs_self _) ht0
        _ ≤ |(base.p f : ℝ) - (base'.p f : ℝ)| * 1 := by
              exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
        _ = |(base.p f : ℝ) - (base'.p f : ℝ)| := by ring
    linarith
  have hsum :
      (∑ f, (base.p f : ℝ) * t f) ≤
        ∑ f, ((base'.p f : ℝ) * t f +
          |(base.p f : ℝ) - (base'.p f : ℝ)|) := by
    exact Finset.sum_le_sum (by
      intro f _hf
      exact hpoint f)
  calc
    (∑ f, (base.p f : ℝ) * t f)
        ≤ ∑ f, ((base'.p f : ℝ) * t f +
          |(base.p f : ℝ) - (base'.p f : ℝ)|) := hsum
    _ =
      (∑ f, (base'.p f : ℝ) * t f) +
        ∑ f, |(base.p f : ℝ) - (base'.p f : ℝ)| := by
        rw [Finset.sum_add_distrib]
    _ =
      (∑ f, (base'.p f : ℝ) * t f) + 2 * FDist.tv base base' := by
        unfold FDist.tv
        ring

omit [Fintype Ω] in
theorem _root_.Probability.FDist.coarse_weighted_sum_eq_map_sum
    (base : FDist F) (Coarse : F → C) (t : C → ℝ) :
    (∑ f, (base.p f : ℝ) * t (Coarse f)) =
      ∑ c, ((base.map Coarse).p c : ℝ) * t c := by
  classical
  calc
    (∑ f, (base.p f : ℝ) * t (Coarse f))
        =
      ∑ f, ∑ c, (if Coarse f = c then (base.p f : ℝ) else 0) * t c := by
        refine Finset.sum_congr rfl ?_
        intro f _hf
        rw [Finset.sum_eq_single (Coarse f)]
        · simp
        · intro c _hc hc
          have hne : Coarse f ≠ c := fun h => hc h.symm
          simp [hne]
        · intro hc
          simp at hc
    _ =
      ∑ c, ∑ f, (if Coarse f = c then (base.p f : ℝ) else 0) * t c := by
        rw [Finset.sum_comm]
    _ =
      ∑ c, ((base.map Coarse).p c : ℝ) * t c := by
        refine Finset.sum_congr rfl ?_
        intro c _hc
        rw [FDist.map_apply]
        unfold FDist.probNNReal
        simp only [NNReal.coe_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro f _hf
        by_cases h : Coarse f = c <;> simp [h]

theorem _root_.Probability.FDist.condFiberTv_le_condFiberTv_add_six_tv
    [Nonempty Z]
    (μ ν : FDist Ω) (Fine : Ω → F) (Coarse : F → C) (Zvar : Ω → Z) :
    FDist.condFiberTv μ Fine Coarse Zvar ≤
      FDist.condFiberTv ν Fine Coarse Zvar + 6 * FDist.tv μ ν := by
  classical
  let Jμ : FDist (F × Z) := μ.map fun ω => (Fine ω, Zvar ω)
  let Jν : FDist (F × Z) := ν.map fun ω => (Fine ω, Zvar ω)
  let Cμ : FDist (C × Z) := μ.map fun ω => (Coarse (Fine ω), Zvar ω)
  let Cν : FDist (C × Z) := ν.map fun ω => (Coarse (Fine ω), Zvar ω)
  let Fμ : FDist F := μ.map Fine
  let Fν : FDist F := ν.map Fine
  let tμ : F → ℝ := fun f => FDist.tv (Jμ.condFst f) (Cμ.condFst (Coarse f))
  let tν : F → ℝ := fun f => FDist.tv (Jν.condFst f) (Cν.condFst (Coarse f))
  let leftErr : F → ℝ := fun f => FDist.tv (Jμ.condFst f) (Jν.condFst f)
  let coarseErr : F → ℝ := fun f => FDist.tv (Cμ.condFst (Coarse f)) (Cν.condFst (Coarse f))
  have hJμ_fst : Jμ.map Prod.fst = Fμ := by
    dsimp [Jμ, Fμ]
    rw [FDist.map_map]
  have hJν_fst : Jν.map Prod.fst = Fν := by
    dsimp [Jν, Fν]
    rw [FDist.map_map]
  have hCμ_fst : Cμ.map Prod.fst = Fμ.map Coarse := by
    dsimp [Cμ, Fμ]
    rw [FDist.map_map, FDist.map_map]
  have hCν_fst : Cν.map Prod.fst = Fν.map Coarse := by
    dsimp [Cν, Fν]
    rw [FDist.map_map, FDist.map_map]
  have hpoint : ∀ f, tμ f ≤ tν f + leftErr f + coarseErr f := by
    intro f
    have h₁ := FDist.tv_triangle (Jμ.condFst f) (Jν.condFst f)
      (Cμ.condFst (Coarse f))
    have h₂ := FDist.tv_triangle (Jν.condFst f) (Cν.condFst (Coarse f))
      (Cμ.condFst (Coarse f))
    dsimp [tμ, tν, leftErr, coarseErr]
    rw [FDist.tv_comm (Cν.condFst (Coarse f)) (Cμ.condFst (Coarse f))] at h₂
    linarith
  have hsum_point :
      (∑ f, (Fμ.p f : ℝ) * tμ f) ≤
        (∑ f, (Fμ.p f : ℝ) * tν f) +
          (∑ f, (Fμ.p f : ℝ) * leftErr f) +
          (∑ f, (Fμ.p f : ℝ) * coarseErr f) := by
    calc
      (∑ f, (Fμ.p f : ℝ) * tμ f)
          ≤ ∑ f, (Fμ.p f : ℝ) * (tν f + leftErr f + coarseErr f) := by
            refine Finset.sum_le_sum ?_
            intro f _hf
            exact mul_le_mul_of_nonneg_left (hpoint f) (NNReal.coe_nonneg _)
      _ =
        (∑ f, (Fμ.p f : ℝ) * tν f) +
          (∑ f, (Fμ.p f : ℝ) * leftErr f) +
          (∑ f, (Fμ.p f : ℝ) * coarseErr f) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
  have htermν :
      (∑ f, (Fμ.p f : ℝ) * tν f) ≤
        (∑ f, (Fν.p f : ℝ) * tν f) + 2 * FDist.tv Fμ Fν := by
    exact FDist.weighted_sum_le_weighted_sum_add_two_tv Fμ Fν tν
      (fun f => FDist.tv_nonneg _ _)
      (fun f => FDist.tv_le_one _ _)
  have hFtv : FDist.tv Fμ Fν ≤ FDist.tv μ ν := by
    dsimp [Fμ, Fν]
    exact FDist.tv_map_le μ ν Fine
  have hJtv : FDist.tv Jμ Jν ≤ FDist.tv μ ν := by
    dsimp [Jμ, Jν]
    exact FDist.tv_map_le μ ν (fun ω => (Fine ω, Zvar ω))
  have hCtv : FDist.tv Cμ Cν ≤ FDist.tv μ ν := by
    dsimp [Cμ, Cν]
    exact FDist.tv_map_le μ ν (fun ω => (Coarse (Fine ω), Zvar ω))
  have hleft :
      (∑ f, (Fμ.p f : ℝ) * leftErr f) ≤ 2 * FDist.tv μ ν := by
    have hraw := FDist.fiberTv_condFst_le_two_tv Jμ Jν
    have hraw' :
        FDist.fiberTv Fμ (fun f => Jμ.condFst f) (fun f => Jν.condFst f) ≤
          2 * FDist.tv Jμ Jν := by
      simpa [hJμ_fst] using hraw
    have hmono : 2 * FDist.tv Jμ Jν ≤ 2 * FDist.tv μ ν := by
      nlinarith [hJtv]
    exact le_trans (by simpa [FDist.fiberTv, leftErr] using hraw') hmono
  have hcoarse :
      (∑ f, (Fμ.p f : ℝ) * coarseErr f) ≤ 2 * FDist.tv μ ν := by
    have hgroup :
        (∑ f, (Fμ.p f : ℝ) * coarseErr f) =
          ∑ c, ((Fμ.map Coarse).p c : ℝ) *
            FDist.tv (Cμ.condFst c) (Cν.condFst c) := by
      simpa [coarseErr] using
        (FDist.coarse_weighted_sum_eq_map_sum Fμ Coarse
          (fun c => FDist.tv (Cμ.condFst c) (Cν.condFst c)))
    have hraw := FDist.fiberTv_condFst_le_two_tv Cμ Cν
    have hraw' :
        FDist.fiberTv (Fμ.map Coarse) (fun c => Cμ.condFst c) (fun c => Cν.condFst c) ≤
          2 * FDist.tv Cμ Cν := by
      simpa [hCμ_fst] using hraw
    have hmono : 2 * FDist.tv Cμ Cν ≤ 2 * FDist.tv μ ν := by
      nlinarith [hCtv]
    exact le_trans (by simpa [FDist.fiberTv, hgroup] using hraw') hmono
  have hmain :
      (∑ f, (Fμ.p f : ℝ) * tμ f) ≤
        (∑ f, (Fν.p f : ℝ) * tν f) + 6 * FDist.tv μ ν := by
    calc
      (∑ f, (Fμ.p f : ℝ) * tμ f)
          ≤
        (∑ f, (Fμ.p f : ℝ) * tν f) +
          (∑ f, (Fμ.p f : ℝ) * leftErr f) +
          (∑ f, (Fμ.p f : ℝ) * coarseErr f) := hsum_point
      _ ≤
        ((∑ f, (Fν.p f : ℝ) * tν f) + 2 * FDist.tv Fμ Fν) +
          2 * FDist.tv μ ν + 2 * FDist.tv μ ν := by
          nlinarith [htermν, hleft, hcoarse]
      _ ≤ (∑ f, (Fν.p f : ℝ) * tν f) + 6 * FDist.tv μ ν := by
          nlinarith [hFtv]
  unfold FDist.condFiberTv FDist.fiberTv FDist.condLawGiven FDist.condLawGivenCoarse
  change (∑ f, (Fμ.p f : ℝ) * tμ f) ≤
    (∑ f, (Fν.p f : ℝ) * tν f) + 6 * FDist.tv μ ν
  exact hmain

omit [Fintype C] in
/-- Chain rule for finite conditional fibers: conditioning first on `Fine = f` and then on
`Base = b` is the same as conditioning once on `(Fine, Base) = (f, b)`.

The positive-fiber hypotheses avoid the arbitrary fallback values of `condFst`. -/
theorem _root_.Probability.FDist.condLawGiven_pair_condFst_eq
    {B : Type*} [Fintype B] [DecidableEq F] [DecidableEq B] [DecidableEq Z]
    [Nonempty B] [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B) (Zvar : Ω → Z)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hb : (FDist.condLawGiven μ Fine Base f).p b ≠ 0) :
    ((FDist.condLawGiven μ Fine (fun ω => (Base ω, Zvar ω)) f).condFst b) =
      FDist.condLawGiven μ (fun ω => (Fine ω, Base ω)) Zvar (f, b) := by
  classical
  unfold FDist.condLawGiven
  apply FDist.ext
  intro z
  let J : FDist (F × (B × Z)) := μ.map fun ω => (Fine ω, (Base ω, Zvar ω))
  let K : FDist ((F × B) × Z) := μ.map fun ω => ((Fine ω, Base ω), Zvar ω)
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hKfst : K.map Prod.fst = M := by
    dsimp [K, M]
    rw [FDist.map_map]
  have hJ : (J.map Prod.fst).p f ≠ 0 := by
    rw [hJfst]
    exact hf
  have hM : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  have hJcondBase : (J.condFst f).map Prod.fst = M.condFst f := by
    dsimp [J, M]
    rw [FDist.condFst_map_right_of_marginal_ne_zero
      (μ := μ) (Cvar := Fine) (Zvar := fun ω => (Base ω, Zvar ω))
      (f := Prod.fst) f hf]
  have hbM : (M.condFst f).p b ≠ 0 := by
    simpa [FDist.condLawGiven, M] using hb
  have hleftMarg : ((J.condFst f).map Prod.fst).p b ≠ 0 := by
    rw [hJcondBase]
    exact hbM
  have hMb : M.p (f, b) ≠ 0 := by
    intro hzero
    have hbzero : (M.condFst f).p b = 0 := by
      rw [FDist.condFst_apply_of_marginal_ne_zero M f hM b]
      rw [hzero]
      simp
    exact hbM hbzero
  have hK : (K.map Prod.fst).p (f, b) ≠ 0 := by
    rw [hKfst]
    exact hMb
  have hJK : J.p (f, (b, z)) = K.p ((f, b), z) := by
    dsimp [J, K]
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    constructor
    · intro h
      exact Prod.ext
        (Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1)
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    · intro h
      exact Prod.ext
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
        (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2 (Prod.ext_iff.mp h).2)
  rw [FDist.condFst_apply_of_marginal_ne_zero (J.condFst f) b hleftMarg z]
  rw [FDist.condFst_apply_of_marginal_ne_zero K (f, b) hK z]
  rw [FDist.condFst_apply_of_marginal_ne_zero J f hJ (b, z)]
  rw [hJcondBase]
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hM b]
  rw [hJfst, hMfst, hKfst, hJK]
  field_simp [hf, hMb]

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Conditioning a pushed-forward pair law on a second-coordinate event agrees with conditioning
the original law on the event preimage before projecting the first coordinate. -/
theorem _root_.Probability.FDist.cond_map_pair_snd_event_map_fst
    {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FDist Ω) (f : Ω → α) (g : Ω → β) (b : β)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0) :
    ((μ.cond (fun ω => g ω = b) hgb).map f) =
      (((μ.map fun ω => (f ω, g ω)).cond (fun z : α × β => z.2 = b)
        (by
          rw [FDist.probNNReal_map_preimage]
          exact hgb)).map Prod.fst) := by
  classical
  apply FDist.ext
  intro a
  rw [FDist.map_apply, FDist.map_apply]
  rw [FDist.cond_probNNReal_eq, FDist.cond_probNNReal_eq]
  rw [FDist.probNNReal_map_preimage, FDist.probNNReal_map_preimage]

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- Conditioning an independent product on a positive event in the second coordinate does not
change any statistic of the first coordinate. -/
theorem _root_.Probability.FDist.prod_cond_snd_event_map_fst_fn
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : FDist α) (ν : FDist β)
    (E : β → Prop) [DecidablePred E]
    (hE : ν.probNNReal E ≠ 0)
    (f : α → γ) :
    (((μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)).map (fun z => f z.1)) =
      μ.map f := by
  classical
  have htrue : μ.probNNReal (fun _ => True) ≠ 0 := by
    simp
  have hcond :
      (μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE) =
        (μ.prod ν).cond (fun z : α × β => (fun _ : α => True) z.1 ∧ E z.2)
          (by
            rw [FDist.probNNReal_prod_event
              (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
            exact mul_ne_zero htrue hE) := by
    exact
      FDist.cond_congr (μ.prod ν)
        (fun z : α × β => by simp)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)
        (by
          rw [FDist.probNNReal_prod_event
            (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
          exact mul_ne_zero htrue hE)
  calc
    (((μ.prod ν).cond (fun z : α × β => E z.2)
        (by
          rw [FDist.probNNReal_prod_snd_event]
          exact hE)).map (fun z => f z.1)) =
      (((μ.prod ν).cond (fun z : α × β => (fun _ : α => True) z.1 ∧ E z.2)
        (by
          rw [FDist.probNNReal_prod_event
            (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E)]
          exact mul_ne_zero htrue hE)).map (fun z => f z.1)) := by
        rw [hcond]
    _ =
      (((μ.cond (fun _ => True) htrue).prod (ν.cond E hE)).map
        (fun z => f z.1)) := by
        rw [FDist.cond_prod_event
          (μ := μ) (ν := ν) (E := fun _ : α => True) (F := E) htrue hE]
    _ =
      (μ.cond (fun _ => True) htrue).map f := by
        rw [FDist.prod_map_fst_fn]
    _ = μ.map f := by
        rw [FDist.cond_true]

omit [Fintype Ω] [Fintype F] [Fintype C] [Fintype Z] in
/-- If the pushed-forward pair law factors as an independent product, then conditioning on the
second coordinate does not change the first-coordinate marginal. -/
theorem _root_.Probability.FDist.cond_map_pair_snd_event_map_fst_of_eq_prod
    {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (μ : FDist Ω) (ν : FDist α) (ξ : FDist β)
    (f : Ω → α) (g : Ω → β) (b : β)
    (hpair : μ.map (fun ω => (f ω, g ω)) = ν.prod ξ)
    (hgb : μ.probNNReal (fun ω => g ω = b) ≠ 0)
    (hξb : ξ.probNNReal (fun y => y = b) ≠ 0) :
    ((μ.cond (fun ω => g ω = b) hgb).map f) = ν := by
  classical
  calc
    ((μ.cond (fun ω => g ω = b) hgb).map f) =
        (((μ.map fun ω => (f ω, g ω)).cond (fun z : α × β => z.2 = b)
          (by
            rw [FDist.probNNReal_map_preimage]
            exact hgb)).map Prod.fst) := by
          exact FDist.cond_map_pair_snd_event_map_fst μ f g b hgb
    _ =
        (((ν.prod ξ).cond (fun z : α × β => z.2 = b)
          (by
            rw [FDist.probNNReal_prod_snd_event (μ := ν) (ν := ξ)
              (F := fun y => y = b)]
            exact hξb)).map Prod.fst) := by
          congr 1
          apply FDist.ext
          intro z
          by_cases hz : z.2 = b
          · simp [FDist.cond_apply_of_mem, hz, hpair]
          · simp [FDist.cond_apply_of_not_mem, hz]
    _ = ν := by
          simpa using
            (FDist.prod_cond_snd_event_map_fst_fn ν ξ (fun y => y = b) hξb id)

end

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoSourceRawWinsDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (fun rv : (Fin n → E) × (Fin n → Bool) => G.rawWinsOn n σ S rv.1) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Rao auxiliary sample type is nonempty. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleNonempty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty (EdgeRaoSample G n) := by
  refine ⟨?sample⟩
  exact
    { r :=
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }
      a := fun _ => none
      views :=
        (fun _ => G.left G.edgeRaoDefaultEdge,
          fun _ => G.right G.edgeRaoDefaultEdge) }

local instance _root_.Games.EdgeProjectionGame.edgeRaoSampleNonemptyInst
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty (EdgeRaoSample G n) :=
  G.edgeRaoSampleNonempty n

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The mask-retaining `(A, R_{-i})` type is nonempty. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusNonempty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
  ⟨(fun _ => none,
    { mask := fun _ => false
      edge := fun _ => none
      side := fun _ => none })⟩

local instance _root_.Games.EdgeProjectionGame.edgeRaoARMinusNonemptyInst
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
  G.edgeRaoARMinusNonempty n

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Rao source event `W_S` has the same probability as the raw hidden-edge event, because the
Rao mask is independent and the event depends only on the hidden edge vector. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSource_rawWinsOnProbNNReal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    (G.edgeRaoSource n).probNNReal (fun rv => G.rawWinsOn n σ S rv.1) =
      G.rawWinsOnProbNNReal n σ S := by
  classical
  unfold edgeRaoSource rawWinsOnProbNNReal
  exact FDist.probNNReal_prod_fst_event _ _ (fun es => G.rawWinsOn n σ S es)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's hidden edge/mask source conditioned on winning the selected coordinates. -/
def _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (G.edgeRaoSource n).cond (fun rv => G.rawWinsOn n σ S rv.1) (by
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditioning Rao's hidden-edge/mask source on winning `S` only conditions the hidden-edge
vector; the mask remains independent and fair. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    G.edgeRaoConditionedSource n σ S hS =
      (G.conditionedEdgesOnWins n σ S hS).prod
        (FDist.iid edgeRaoFairBool n) := by
  classical
  unfold edgeRaoConditionedSource edgeRaoSource conditionedEdgesOnWins
  exact
    FDist.cond_prod_fst_event
      (FDist.iid G.q n)
      (FDist.iid edgeRaoFairBool n)
      (fun es => G.rawWinsOn n σ S es)
      (by
        simpa [rawWinsOnProbNNReal] using hS)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The target hidden edge variable on Rao's conditioned source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoTargetEdge
    (i : Fin n) (rv : (Fin n → E) × (Fin n → Bool)) : E :=
  rv.1 i

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The target side-revealing mask bit on Rao's conditioned source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoTargetMask
    (i : Fin n) (rv : (Fin n → E) × (Fin n → Bool)) : Bool :=
  rv.2 i

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The canonical target-edge marginal under Rao's conditioned source is the conditioned
coordinate hidden-edge marginal. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetEdge_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map (edgeRaoTargetEdge (E := E) i) =
      G.conditionedCoordinateEdgeMarginal n σ S hS i := by
  classical
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoTargetEdge conditionedCoordinateEdgeMarginal
  exact
    FDist.prod_map_fst_fn
      (G.conditionedEdgesOnWins n σ S hS)
      (FDist.iid edgeRaoFairBool n)
      (fun es => es i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- Under Rao's `W_S`-conditioned source, the target hidden edge and target mask bit still split:
`W_S` conditions only the hidden-edge vector, so the target mask remains the independent fair
coin used in the paper's `V_i`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetEdgeMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, edgeRaoTargetMask (E := E) i rv)) =
      (G.conditionedCoordinateEdgeMarginal n σ S hS i).prod edgeRaoFairBool := by
  classical
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoTargetEdge edgeRaoTargetMask conditionedCoordinateEdgeMarginal
  calc
    ((G.conditionedEdgesOnWins n σ S hS).prod (FDist.iid edgeRaoFairBool n)).map
        (fun rv : (Fin n → E) × (Fin n → Bool) => (rv.1 i, rv.2 i))
        =
      ((G.conditionedEdgesOnWins n σ S hS).map fun es => es i).prod
        ((FDist.iid edgeRaoFairBool n).map fun ms => ms i) := by
        exact
          FDist.prod_map_pair
            (G.conditionedEdgesOnWins n σ S hS)
            (FDist.iid edgeRaoFairBool n)
            (fun es => es i)
            (fun ms => ms i)
    _ =
      ((G.conditionedEdgesOnWins n σ S hS).map fun es => es i).prod
        edgeRaoFairBool := by
        rw [FDist.iid_map_coord]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The target mask bit is still fair after conditioning on `W_S`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map (edgeRaoTargetMask (E := E) i) =
      edgeRaoFairBool := by
  classical
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoTargetMask
  calc
    ((G.conditionedEdgesOnWins n σ S hS).prod (FDist.iid edgeRaoFairBool n)).map
        (fun rv : (Fin n → E) × (Fin n → Bool) => rv.2 i)
        =
      (((G.conditionedEdgesOnWins n σ S hS).prod
          (FDist.iid edgeRaoFairBool n)).map Prod.snd).map (fun ms => ms i) := by
        rw [FDist.map_map]
    _ =
      (FDist.iid edgeRaoFairBool n).map (fun ms => ms i) := by
        rw [FDist.prod_map_snd]
    _ = edgeRaoFairBool := by
        rw [FDist.iid_map_coord]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Each value of the target mask bit has positive mass after conditioning on `W_S`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetMask_probNNReal_ne_zero
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
    (G.edgeRaoConditionedSource n σ S hS).probNNReal
        (fun rv => edgeRaoTargetMask (E := E) i rv = b) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  change μ.probNNReal (fun rv => edgeRaoTargetMask (E := E) i rv = b) ≠ 0
  rw [← FDist.map_apply μ (edgeRaoTargetMask (E := E) i) b]
  rw [G.edgeRaoConditionedSource_targetMask_marginal n σ S hS i]
  simp [edgeRaoFairBool, FDist.uniform_apply]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- In the product form of the `W_S`-conditioned source, conditioning on a fixed value of the target
mask bit does not change the target hidden-edge marginal. -/
theorem _root_.Games.EdgeProjectionGame.conditionedEdgesOnWins_prod_mask_condTargetMask_targetEdge_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
    (((G.conditionedEdgesOnWins n σ S hS).prod (FDist.iid edgeRaoFairBool n)).cond
        (fun rv => rv.2 i = b)
        (by
          rw [FDist.probNNReal_prod_snd_event
            (μ := G.conditionedEdgesOnWins n σ S hS)
            (ν := FDist.iid edgeRaoFairBool n)
            (F := fun ms : Fin n → Bool => ms i = b)]
          rw [← FDist.map_apply (FDist.iid edgeRaoFairBool n) (fun ms => ms i) b]
          rw [FDist.iid_map_coord]
          simp [edgeRaoFairBool, FDist.uniform_apply])).map
        (fun rv => rv.1 i) =
      G.conditionedCoordinateEdgeMarginal n σ S hS i := by
  classical
  let ν : FDist (Fin n → Bool) := FDist.iid edgeRaoFairBool n
  have hbranch : ν.probNNReal (fun ms => ms i = b) ≠ 0 := by
    rw [← FDist.map_apply ν (fun ms => ms i) b]
    rw [FDist.iid_map_coord]
    simp [edgeRaoFairBool, FDist.uniform_apply]
  unfold conditionedCoordinateEdgeMarginal
  simpa [ν] using
    FDist.prod_cond_snd_event_map_fst_fn
      (G.conditionedEdgesOnWins n σ S hS)
      ν
      (fun ms : Fin n → Bool => ms i = b)
      hbranch
      (fun es => es i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Alice endpoint coarsening of the target hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoTargetLeft
    (G : EdgeProjectionGame X Y A B E)
    (i : Fin n) (rv : (Fin n → E) × (Fin n → Bool)) : X :=
  G.left (edgeRaoTargetEdge i rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Bob endpoint coarsening of the target hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoTargetRight
    (G : EdgeProjectionGame X Y A B E)
    (i : Fin n) (rv : (Fin n → E) × (Fin n → Bool)) : Y :=
  G.right (edgeRaoTargetEdge i rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's canonicalized auxiliary sample as a random variable on the hidden edge/mask source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : EdgeRaoSample G n :=
  G.edgeRaoSample n σ S i rv.1 rv.2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's Alice-side public variable for the heavy-answer truncation: Alice's target endpoint
together with the public Rao side information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftPublicVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : X × EdgeRaoR G n :=
  (G.edgeRaoTargetLeft i rv, G.edgeRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's Bob-side public variable for the heavy-answer truncation: Bob's target endpoint
together with the public Rao side information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightPublicVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Y × EdgeRaoR G n :=
  (G.edgeRaoTargetRight i rv, G.edgeRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice's selected answer tuple on the already-won coordinates, as a random variable on the
Rao source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedAlice
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → E) × (Fin n → Bool)) : Fin n → Option A :=
  G.edgeRaoA n σ S rv.1

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's selected answer tuple on the already-won coordinates, as a random variable on the
Rao source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedBob
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → E) × (Fin n → Bool)) : Fin n → Option B :=
  G.edgeRaoB n σ S rv.1

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
@[simp] theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedAlice_fromLeftViews
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoSelectedAlice n σ S rv =
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
@[simp] theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedBob_fromRightViews
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoSelectedBob n σ S rv =
      edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
@[simp] theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceFromLeftViews_left
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) :
    edgeRaoSelectedAliceFromLeftViews n σ S (fun i => G.left (es i)) =
      G.edgeRaoA n σ S es := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
@[simp] theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobFromRightViews_right
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) :
    edgeRaoSelectedBobFromRightViews n σ S (fun i => G.right (es i)) =
      G.edgeRaoB n σ S es := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Alice's selected answer tuple given Alice-side Rao public data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceGivenLeftPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : X × EdgeRaoR G n) : FDist (Fin n → Option A) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoLeftPublicVar n S i rv, G.edgeRaoSelectedAlice n σ S rv)).condFst c

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Bob's selected answer tuple given Alice-side Rao public data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobGivenLeftPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : X × EdgeRaoR G n) : FDist (Fin n → Option B) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoLeftPublicVar n S i rv, G.edgeRaoSelectedBob n σ S rv)).condFst c

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Alice's selected answer tuple given Bob-side Rao public data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceGivenRightPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Y × EdgeRaoR G n) : FDist (Fin n → Option A) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoRightPublicVar n S i rv, G.edgeRaoSelectedAlice n σ S rv)).condFst c

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Bob's selected answer tuple given Bob-side Rao public data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobGivenRightPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Y × EdgeRaoR G n) : FDist (Fin n → Option B) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoRightPublicVar n S i rv, G.edgeRaoSelectedBob n σ S rv)).condFst c

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice-side heaviness for a selected answer tuple at fixed Rao public information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyAt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ)
    (c : X × EdgeRaoR G n)
    (a : Fin n → Option A) : Prop :=
  τ ≤
    (G.edgeRaoSelectedAliceGivenLeftPublic n σ S i c).p a

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-side heaviness for a selected answer tuple at fixed Rao public information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyAt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ)
    (c : Y × EdgeRaoR G n)
    (b : Fin n → Option B) : Prop :=
  τ ≤
    (G.edgeRaoSelectedBobGivenRightPublic n σ S i c).p b

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Right-endpoint Alice-heaviness: projection constraints still make Alice's selected tuple
the controlled object, even when the public endpoint is Bob's target endpoint. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyAt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ)
    (c : Y × EdgeRaoR G n)
    (a : Fin n → Option A) : Prop :=
  τ ≤ (G.edgeRaoSelectedAliceGivenRightPublic n σ S i c).p a

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice-side heavy event on Rao's unconditioned source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.edgeRaoLeftHeavyAt n σ S i τ
    (G.edgeRaoLeftPublicVar n S i rv)
    (G.edgeRaoSelectedAlice n σ S rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-side heavy event on Rao's unconditioned source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.edgeRaoRightHeavyAt n σ S i τ
    (G.edgeRaoRightPublicVar n S i rv)
    (G.edgeRaoSelectedBob n σ S rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Right-endpoint heavy event using Alice's selected tuple. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.edgeRaoRightAliceHeavyAt n σ S i τ
    (G.edgeRaoRightPublicVar n S i rv)
    (G.edgeRaoSelectedAlice n σ S rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's Alice-side heavy conditioned event `W_S ∩ H_i^L`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyEvent
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoLeftHeavy n σ S τ i rv

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's Bob-side heavy conditioned event `W_S ∩ H_i^R`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyEvent
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightHeavy n σ S τ i rv

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Right-endpoint heavy conditioned event `W_S ∩ H_i^{R,A}` using Alice's selected
tuple with Bob-side public data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyEvent
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightAliceHeavy n σ S τ i rv

local instance _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyAtDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ) (c : X × EdgeRaoR G n) :
    DecidablePred (G.edgeRaoLeftHeavyAt n σ S i τ c) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyAtDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ) (c : Y × EdgeRaoR G n) :
    DecidablePred (G.edgeRaoRightHeavyAt n σ S i τ c) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyAtDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (τ : ℝ) (c : Y × EdgeRaoR G n) :
    DecidablePred (G.edgeRaoRightAliceHeavyAt n σ S i τ c) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoLeftHeavy n σ S τ i) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoRightHeavy n σ S τ i) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoRightAliceHeavy n σ S τ i) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoLeftHeavyEvent n σ S τ i) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoRightHeavyEvent n σ S τ i) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (i : Fin n) :
    DecidablePred (G.edgeRaoRightAliceHeavyEvent n σ S τ i) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao source conditioned on Alice's heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftHeavyConditionedSource
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoLeftHeavy n σ S τ i rv) ≠ 0) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (G.edgeRaoSource n).cond
    (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoLeftHeavy n σ S τ i rv)
    hH

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao source conditioned on Bob's heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyConditionedSource
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightHeavy n σ S τ i rv) ≠ 0) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (G.edgeRaoSource n).cond
    (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightHeavy n σ S τ i rv)
    hH

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao source conditioned on `W_S` and the right-endpoint Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightAliceHeavyConditionedSource
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≠ 0) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (G.edgeRaoSource n).cond
    (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightAliceHeavy n σ S τ i rv)
    hH

/-- Rao's full public information before removing a target coordinate.  This matches the public
variable `R` in Rao's heavy-event proof: selected hidden edges are exposed and every outside
coordinate exposes one endpoint according to the public mask. -/
structure _root_.Games.EdgeProjectionGame.EdgeRaoFullR (G : EdgeProjectionGame X Y A B E) (n : ℕ) where
  mask : Fin n → Bool
  edge : Fin n → Option E
  side : Fin n → Option (X ⊕ Y)
deriving Fintype, DecidableEq

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's full public type is nonempty. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullRNonempty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty (EdgeRaoFullR G n) :=
  ⟨{ mask := fun _ => false,
      edge := fun _ => none,
      side := fun _ => none }⟩

local instance _root_.Games.EdgeProjectionGame.edgeRaoFullRNonemptyInst
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty (EdgeRaoFullR G n) :=
  G.edgeRaoFullRNonempty n

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Build Rao's full public information from the hidden edge vector and mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullR
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ) (S : Finset (Fin n))
    (es : Fin n → E) (v : Fin n → Bool) :
    EdgeRaoFullR G n where
  mask := v
  edge := fun j => if j ∈ S then some (es j) else none
  side := fun j =>
    if j ∈ S then none
    else if v j then some (Sum.inl (G.left (es j)))
    else some (Sum.inr (G.right (es j)))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Reconstruct Rao's full public variable from the target hidden edge and the public
`R_{-i}` variable.

The only datum missing from `EdgeRaoR` relative to `EdgeRaoFullR` is the one-sided endpoint
revealed at the target coordinate when that coordinate is outside the already conditioned set. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullROfTargetAndR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (e : E) (r : EdgeRaoR G n) : EdgeRaoFullR G n where
  mask := r.mask
  edge := r.edge
  side := fun j =>
    if j = i then
      if j ∈ S then r.side j
      else if r.mask j then some (Sum.inl (G.left e))
      else some (Sum.inr (G.right e))
    else
      r.side j

/-- Coordinatewise public data for the pair `(target edge, R_{-i})`.

Compared with `EdgeRaoCoordPublic`, this stores the full target edge only at the target
coordinate.  This is the public variable used in Rao's final product-completion step after
Claim 30. -/
structure _root_.Games.EdgeProjectionGame.EdgeRaoEdgeCoordPublic (G : EdgeProjectionGame X Y A B E) where
  mask : Bool
  edge : Option E
  side : Option (X ⊕ Y)
  targetEdge : Option E
deriving Fintype, DecidableEq

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's public variable `(target edge, R_{-i})` on source points. -/
def _root_.Games.EdgeProjectionGame.edgeRaoEdgePublicVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ) (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) : E × EdgeRaoR G n :=
  (edgeRaoTargetEdge i rv, G.edgeRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Coordinatewise recoding of `(target edge, R_{-i})` from one edge/mask coordinate. -/
def _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoordPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (ev : E × Bool) : EdgeRaoEdgeCoordPublic G where
  mask := ev.2
  edge := if j ∈ S then some ev.1 else none
  side :=
    if j ∈ S then none
    else if j = i then none
    else if ev.2 then some (Sum.inl (G.left ev.1))
    else some (Sum.inr (G.right ev.1))
  targetEdge := if j = i then some ev.1 else none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Coordinatewise recoding of a global `(target edge, R_{-i})` public value. -/
def _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoordPublicOfPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n)
    (c : E × EdgeRaoR G n) (j : Fin n) : EdgeRaoEdgeCoordPublic G where
  mask := c.2.mask j
  edge := c.2.edge j
  side := c.2.side j
  targetEdge := if j = i then some c.1 else none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Alice's selected answer tuple given Rao's full public information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceGivenFullPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n) : FDist (Fin n → Option A) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)).condFst r

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional law of Bob's selected answer tuple given Rao's full public information. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobGivenFullPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n) : FDist (Fin n → Option B) :=
  ((G.edgeRaoSource n).map fun rv =>
    (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedBob n σ S rv)).condFst r

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Full-public Alice heaviness.  This is the heavy event of Rao's proof; it is independent of
which endpoint will later be used for the conditional-fiber comparison. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyAt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A) : Prop :=
  τ ≤ ((G.edgeRaoSelectedAliceGivenFullPublic n σ S r).p a : ℝ)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Full-public Alice-heavy event on Rao's unconditioned source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (rv : (Fin n → E) × (Fin n → Bool)) : Prop :=
  G.edgeRaoFullAliceHeavyAt n σ S τ
    (G.edgeRaoFullR n S rv.1 rv.2)
    (G.edgeRaoSelectedAlice n σ S rv)

local instance _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyAtDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) (r : EdgeRaoFullR G n) :
    DecidablePred (G.edgeRaoFullAliceHeavyAt n σ S τ r) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred (G.edgeRaoFullAliceHeavy n σ S τ) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao source conditioned on `W_S` and the full-public Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyConditionedSource
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (G.edgeRaoSource n).cond
    (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
    hH

/-- Public-fiber event-mass kernel for Rao's raw won-set event `W_S`, with full public transcript
and Alice's selected answer tuple as the public/answer pair. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceRawEventFiberMass
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
  FDist.publicEventFiberMass
    (G.edgeRaoSource n)
    (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
    (G.edgeRaoSelectedAlice n σ S)
    (fun rv => G.rawWinsOn n σ S rv.1)

/-- Public-fiber event-mass kernel for the full-public Alice-heavy subevent of Rao's won event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyEventFiberMass
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) :
    EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
  FDist.publicEventFiberMass
    (G.edgeRaoSource n)
    (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
    (G.edgeRaoSelectedAlice n σ S)
    (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)

/-- The full-public Alice-heavy source induces the generic public-fiber posterior over
`(R,A)`, where `R` is Rao's full public transcript and `A` is Alice's selected answer tuple. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0) :
    FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH) =
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
        (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv) := by
  classical
  simpa [edgeRaoFullAliceHeavyConditionedSource] using
    FDist.publicFiberPosteriorFull_eq_cond_map_publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
      hH
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)

/-- The raw won-set source induces the generic public-fiber posterior over `(R,A)`, where `R`
is Rao's full public transcript and `A` is Alice's selected answer tuple. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceRaw_publicFiberPosteriorFull_eq_conditioned_map
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hW :
      FDist.publicFiberEventMassNNReal (ρ := EdgeRaoFullR G n) (ζ := Fin n → Option A)
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoFullAliceRawEventFiberMass n σ S) ≠ 0) :
    FDist.publicFiberPosteriorFull (ρ := EdgeRaoFullR G n) (ζ := Fin n → Option A)
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoFullAliceRawEventFiberMass n σ S) (by exact hW) =
      (G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv) := by
  classical
  have h := FDist.publicFiberPosteriorFull_eq_cond_map_publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv => G.rawWinsOn n σ S rv.1)
      (by
        rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
        exact hS)
      hW
  simpa only [edgeRaoConditionedSource, edgeRaoFullAliceRawEventFiberMass] using h

/-- A positive full-public Alice-heavy public-answer fiber has positive full-public marginal. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0 := by
  classical
  intro hr
  have hmzero :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a = 0 := by
    have hrprob :
        (G.edgeRaoSource n).probNNReal
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2 = r) = 0 := by
      simpa [FDist.map_apply] using hr
    simp [FDist.publicEventFiberMass, FDist.map_apply, hrprob]
  exact ha hmzero

/-- A positive heavy public-answer fiber is a positive `(R,A)` atom under the corresponding
heavy conditioned source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)).p (r, a) ≠ 0 := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull η mH (by
      dsimp [η, mH]
      rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
      exact hH)
  have hE : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    dsimp [η, mH]
    rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
    exact hH
  have hr : η.p r ≠ 0 := by
    dsimp [η, mH] at ha ⊢
    exact G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos
      n σ S τ r a ha
  have hpost_pos : post.p (r, a) ≠ 0 := by
    dsimp [post]
    rw [FDist.publicFiberPosteriorFull_apply]
    exact div_ne_zero (mul_ne_zero hr (by simpa [mH] using ha)) hE
  have hpost :
      post =
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
          (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv) := by
    dsimp [post, η, mH]
    exact G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map n σ S τ hH
  rw [hpost] at hpost_pos
  exact hpost_pos

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Conditional-fiber KL cost for the Alice endpoint coarsening at coordinate `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftCondFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberRelEnt
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Conditional-fiber KL cost for the Bob endpoint coarsening at coordinate `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightCondFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberRelEnt
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Conditional-fiber TV cost for the Alice endpoint coarsening at coordinate `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Conditional-fiber TV cost for the Bob endpoint coarsening at coordinate `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source conditional-fiber KL cost for the Alice endpoint coarsening at coordinate `i`,
using Rao's full-public Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftCondFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberRelEnt
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source conditional-fiber KL cost for the Bob endpoint coarsening at coordinate `i`,
using Rao's full-public Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightCondFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberRelEnt
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source conditional-fiber TV cost for the Alice endpoint coarsening at coordinate `i`,
using Rao's full-public Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source conditional-fiber TV cost for the Bob endpoint coarsening at coordinate `i`,
using Rao's full-public Alice-heavy event. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The auxiliary variable `(A, R_{-i})` of Rao's Claim 30, in the mask-retaining encoding: the
`EdgeRaoR` component keeps the target mask bit `V_i` (`edgeRaoPaperARMinusVar` erases it).

It omits the completed non-target views stored in `edgeRaoSampleVar`; those belong to the later
product completion step in the proof of Lemma 28. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (Fin n → Option A) × EdgeRaoR G n :=
  G.edgeRaoARMinusOfSample n (G.edgeRaoSampleVar n σ S i rv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The won-set event can be read from the mask-retaining `(A, R_{-i})` and Bob's
selected tuple: on `S`, winning is exactly the projection relation
`A = proj_R(B)`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_iff_edgeRaoARMinus_projection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.rawWinsOn n σ S rv.1 ↔
      (G.edgeRaoARMinusVar n σ S i rv).1 =
        G.edgeRaoProjectionOnS S (G.edgeRaoARMinusVar n σ S i rv).2
          (G.edgeRaoSelectedBob n σ S rv) := by
  rw [G.rawWinsOn_iff_edgeRaoA_eq_projection n σ S i rv.1 rv.2]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed target edge plus the product-completion conditioning event is equivalent to fixing the
target edge, fixing Rao's `(A, R_{-i})` variable, and conditioning on the won-set event.

This deterministic event identity identifies the paper's final completion fiber with the
source-level product law. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_answerProjection_iff_target_arMinus_wins
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoEdgePublicVar n S i rv = (e, ζ.2) ∧
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) ↔
      edgeRaoTargetEdge (E := E) i rv = e ∧
        G.edgeRaoARMinusVar n σ S i rv = ζ ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hc, hA, hproj⟩
    have htarget : edgeRaoTargetEdge (E := E) i rv = e := by
      have h := congrArg Prod.fst hc
      simpa [edgeRaoEdgePublicVar] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hc
      simpa [edgeRaoEdgePublicVar] using h
    have hζ : G.edgeRaoARMinusVar n σ S i rv = ζ := by
      apply Prod.ext
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hA
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hr
    have hW : G.rawWinsOn n σ S rv.1 := by
      rw [G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv]
      rw [hζ]
      simpa [edgeRaoSelectedBob] using hproj
    exact ⟨htarget, hζ, hW⟩
  · rintro ⟨htarget, hζ, hW⟩
    have hA : edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) =
        ζ.1 := by
      have h := congrArg Prod.fst hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hproj : ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) := by
      have hw := (G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv).mp hW
      rw [hζ] at hw
      simpa [edgeRaoSelectedBob] using hw
    refine ⟨?_, hA, hproj⟩
    apply Prod.ext
    · simpa [edgeRaoEdgePublicVar, edgeRaoTargetEdge] using htarget
    · simpa [edgeRaoEdgePublicVar] using hr

/-- The public-fiber/projection conditioning used in Rao's product-completion step is exactly
the canonical `(E_i, A, R_{-i})` conditional view fiber under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_answerProjection_cond_eq_condLawGiven_edge_arMinus
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (e : E) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoEdgePublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (e, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (e, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (e, ζ.2)).cond
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2))
        hJ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd' : ((μ.cond W hW).map Fine).p (e, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (e, ζ.2) ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (e, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoEdgePublic_answerProjection_iff_target_arMinus_wins
          n σ S i e ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have htarget : edgeRaoTargetEdge (E := E) i rv = e := (Prod.ext_iff.mp hfine).1
      have hζ : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoEdgePublic_answerProjection_iff_target_arMinus_wins
          n σ S i e ζ rv).mpr ⟨htarget, hζ, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (e, ζ.2)) (d := (e, ζ)) (E := Eevent)
      hW
      (by simpa [μ, Cvar] using hc)
      (by simpa [μ, Cvar, Zvar, Eevent] using hJ)
      hd'
      hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hbridge

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Won-source conditional-fiber TV cost for the mask-retaining `(A, R_{-i})`, comparing Alice's
endpoint conditioning with full hidden-edge conditioning. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    G.edgeRaoARMinusNonempty n
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Won-source conditional-fiber TV cost for the mask-retaining `(A, R_{-i})`, comparing Bob's
endpoint conditioning with full hidden-edge conditioning. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    G.edgeRaoARMinusNonempty n
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The sample variable split as Rao's `(A, R_{-i})` plus the completed non-target views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleCompletionVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    ((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y)) :=
  (G.edgeRaoARMinusVar n σ S i rv, (G.edgeRaoSampleVar n σ S i rv).views)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Reassemble an `EdgeRaoSample` from `(A, R_{-i})` and completed views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleOfCompletion
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (z : ((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :
    EdgeRaoSample G n where
  a := z.1.1
  r := z.1.2
  views := z.2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleOfCompletion_sampleCompletionVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoSampleOfCompletion n (G.edgeRaoSampleCompletionVar n σ S i rv) =
      G.edgeRaoSampleVar n σ S i rv := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source Claim 30 TV cost for `(A, R_{-i})`, comparing conditioning on Alice's endpoint
with conditioning on the full hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Heavy-source Claim 30 TV cost for `(A, R_{-i})`, comparing conditioning on Bob's endpoint
with conditioning on the full hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Joint-TV form of Rao's heavy-source Alice endpoint comparison for `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftARMinusTv_eq_tv_joint_bind_coarse
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ hH i =
      FDist.tv
        ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map
            (edgeRaoTargetEdge (E := E) i)).bind fun e =>
          (FDist.condLawGivenCoarse
            (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
            (edgeRaoTargetEdge (E := E) i)
            G.left
            (G.edgeRaoARMinusVar n σ S i)
            (G.left e)).map fun ζ => (e, ζ)) := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  simpa [edgeRaoFullAliceHeavyLeftARMinusTv] using
    FDist.condFiberTv_eq_tv_joint_bind_coarse
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.left
      (G.edgeRaoARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Joint-TV form of Rao's heavy-source Bob endpoint comparison for `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightARMinusTv_eq_tv_joint_bind_coarse
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ hH i =
      FDist.tv
        ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map
            (edgeRaoTargetEdge (E := E) i)).bind fun e =>
          (FDist.condLawGivenCoarse
            (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
            (edgeRaoTargetEdge (E := E) i)
            G.right
            (G.edgeRaoARMinusVar n σ S i)
            (G.right e)).map fun ζ => (e, ζ)) := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  simpa [edgeRaoFullAliceHeavyRightARMinusTv] using
    FDist.condFiberTv_eq_tv_joint_bind_coarse
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.right
      (G.edgeRaoARMinusVar n σ S i)

/-- Data processing from the completed Rao sample to the split `((A, R_{-i}), views)` variable,
for Alice endpoint fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftCondFiberTv_le_completionVarTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :=
      ⟨((fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }), (fun _ => G.left G.edgeRaoDefaultEdge,
        fun _ => G.right G.edgeRaoDefaultEdge))⟩
    G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ hH i ≤
      FDist.condFiberTv
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (edgeRaoTargetEdge (E := E) i)
        G.left
        (G.edgeRaoSampleCompletionVar n σ S i) := by
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), (fun _ => G.left G.edgeRaoDefaultEdge,
      fun _ => G.right G.edgeRaoDefaultEdge))⟩
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  simpa [edgeRaoFullAliceHeavyLeftCondFiberTv] using
    FDist.condFiberTv_map_le
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.left
      (G.edgeRaoSampleCompletionVar n σ S i)
      (G.edgeRaoSampleOfCompletion n)

/-- Data processing from the completed Rao sample to the split `((A, R_{-i}), views)` variable,
for Bob endpoint fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightCondFiberTv_le_completionVarTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :=
      ⟨((fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }), (fun _ => G.left G.edgeRaoDefaultEdge,
        fun _ => G.right G.edgeRaoDefaultEdge))⟩
    G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ hH i ≤
      FDist.condFiberTv
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (edgeRaoTargetEdge (E := E) i)
        G.right
        (G.edgeRaoSampleCompletionVar n σ S i) := by
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), (fun _ => G.left G.edgeRaoDefaultEdge,
      fun _ => G.right G.edgeRaoDefaultEdge))⟩
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  simpa [edgeRaoFullAliceHeavyRightCondFiberTv] using
    FDist.condFiberTv_map_le
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.right
      (G.edgeRaoSampleCompletionVar n σ S i)
      (G.edgeRaoSampleOfCompletion n)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Pointwise CMI-to-TV conversion for Alice's edge-Rao fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCondFiberTv_le_sqrt_condFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftCondFiberTv n σ S hS i ≤
      Real.sqrt (G.edgeRaoLeftCondFiberRelEnt n σ S hS i) := by
  exact
    FDist.weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
      (G.edgeRaoConditionedSource n σ S hS)
      (edgeRaoTargetEdge (E := E) i)
      G.left
      (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Pointwise CMI-to-TV conversion for Bob's edge-Rao fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCondFiberTv_le_sqrt_condFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightCondFiberTv n σ S hS i ≤
      Real.sqrt (G.edgeRaoRightCondFiberRelEnt n σ S hS i) := by
  exact
    FDist.weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
      (G.edgeRaoConditionedSource n σ S hS)
      (edgeRaoTargetEdge (E := E) i)
      G.right
      (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Pointwise CMI-to-TV conversion for Alice endpoint fibers under the full-public heavy source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftCondFiberTv_le_sqrt_condFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ hH i ≤
      Real.sqrt (G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i) := by
  exact
    FDist.weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.left
      (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Pointwise CMI-to-TV conversion for Bob endpoint fibers under the full-public heavy source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightCondFiberTv_le_sqrt_condFiberRelEnt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ hH i ≤
      Real.sqrt (G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i) := by
  exact
    FDist.weighted_fiber_tv_le_sqrt_condFiberRelEnt_auto
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      (edgeRaoTargetEdge (E := E) i)
      G.right
      (G.edgeRaoSampleVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Average Alice fiber TV follows from the average Alice CMI bound and absolute continuity of
the fine fibers with respect to their endpoint-coarse fibers. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftCondFiberTv_le_of_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcmi :
      avgOutside S (fun i => G.edgeRaoLeftCondFiberRelEnt n σ S hS i) ≤
        (18 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i) ≤ 18 * β := by
  classical
  have hpoint :
      avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i) ≤
        avgOutside S (fun i => Real.sqrt (G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i hi
      exact G.edgeRaoLeftCondFiberTv_le_sqrt_condFiberRelEnt n σ S hS i)
  have hnonneg :
      ∀ i, i ∉ S → 0 ≤ G.edgeRaoLeftCondFiberRelEnt n σ S hS i := by
    intro i hi
    exact
      FDist.condFiberRelEnt_nonneg_auto
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        G.left
        (G.edgeRaoSampleVar n σ S i)
  have hsqrt_avg :
      avgOutside S (fun i => Real.sqrt (G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) ≤
        Real.sqrt (avgOutside S (fun i => G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) :=
    avgOutside_sqrt_le_sqrt_avgOutside S _ hnonneg
  have hsqrt_cmi :
      Real.sqrt (avgOutside S (fun i => G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) ≤
        Real.sqrt ((18 * β) ^ 2) :=
    Real.sqrt_le_sqrt hcmi
  have hβ18 : 0 ≤ 18 * β := by positivity
  calc
    avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i)
        ≤ avgOutside S (fun i => Real.sqrt (G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) :=
          hpoint
    _ ≤ Real.sqrt (avgOutside S (fun i => G.edgeRaoLeftCondFiberRelEnt n σ S hS i)) :=
          hsqrt_avg
    _ ≤ Real.sqrt ((18 * β) ^ 2) := hsqrt_cmi
    _ = 18 * β := by
          rw [Real.sqrt_sq hβ18]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Average Alice heavy-source fiber TV follows from the average Alice heavy-source CMI bound. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftCondFiberTv_le_of_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    {β : ℝ}
    (hβ : 0 < β)
    (hcmi :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i) ≤
        (12 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ hH i) ≤
      12 * β := by
  classical
  have hpoint :
      avgOutside S (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ hH i) ≤
        avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i hi
      exact G.edgeRaoFullAliceHeavyLeftCondFiberTv_le_sqrt_condFiberRelEnt n σ S τ hH i)
  have hnonneg :
      ∀ i, i ∉ S → 0 ≤ G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i := by
    intro i hi
    exact
      FDist.condFiberRelEnt_nonneg_auto
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (edgeRaoTargetEdge (E := E) i)
        G.left
        (G.edgeRaoSampleVar n σ S i)
  have hsqrt_avg :
      avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) ≤
        Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) :=
    avgOutside_sqrt_le_sqrt_avgOutside S _ hnonneg
  have hsqrt_cmi :
      Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) ≤
        Real.sqrt ((12 * β) ^ 2) :=
    Real.sqrt_le_sqrt hcmi
  have hβ12 : 0 ≤ 12 * β := by positivity
  calc
    avgOutside S (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ hH i)
        ≤ avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) := hpoint
    _ ≤ Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberRelEnt n σ S τ hH i)) :=
          hsqrt_avg
    _ ≤ Real.sqrt ((12 * β) ^ 2) := hsqrt_cmi
    _ = 12 * β := by
          rw [Real.sqrt_sq hβ12]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Average Bob fiber TV follows from the average Bob CMI bound and absolute continuity of the
fine fibers with respect to their endpoint-coarse fibers. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightCondFiberTv_le_of_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcmi :
      avgOutside S (fun i => G.edgeRaoRightCondFiberRelEnt n σ S hS i) ≤
        (18 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i) ≤ 18 * β := by
  classical
  have hpoint :
      avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i) ≤
        avgOutside S (fun i => Real.sqrt (G.edgeRaoRightCondFiberRelEnt n σ S hS i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i hi
      exact G.edgeRaoRightCondFiberTv_le_sqrt_condFiberRelEnt n σ S hS i)
  have hnonneg :
      ∀ i, i ∉ S → 0 ≤ G.edgeRaoRightCondFiberRelEnt n σ S hS i := by
    intro i hi
    exact
      FDist.condFiberRelEnt_nonneg_auto
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        G.right
        (G.edgeRaoSampleVar n σ S i)
  have hsqrt_avg :
      avgOutside S (fun i => Real.sqrt (G.edgeRaoRightCondFiberRelEnt n σ S hS i)) ≤
        Real.sqrt (avgOutside S (fun i => G.edgeRaoRightCondFiberRelEnt n σ S hS i)) :=
    avgOutside_sqrt_le_sqrt_avgOutside S _ hnonneg
  have hsqrt_cmi :
      Real.sqrt (avgOutside S (fun i => G.edgeRaoRightCondFiberRelEnt n σ S hS i)) ≤
        Real.sqrt ((18 * β) ^ 2) :=
    Real.sqrt_le_sqrt hcmi
  have hβ18 : 0 ≤ 18 * β := by positivity
  calc
    avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i)
        ≤ avgOutside S (fun i => Real.sqrt (G.edgeRaoRightCondFiberRelEnt n σ S hS i)) :=
          hpoint
    _ ≤ Real.sqrt (avgOutside S (fun i => G.edgeRaoRightCondFiberRelEnt n σ S hS i)) :=
          hsqrt_avg
    _ ≤ Real.sqrt ((18 * β) ^ 2) := hsqrt_cmi
    _ = 18 * β := by
          rw [Real.sqrt_sq hβ18]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Average Bob heavy-source fiber TV follows from the average Bob heavy-source CMI bound. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightCondFiberTv_le_of_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    {β : ℝ}
    (hβ : 0 < β)
    (hcmi :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i) ≤
        (12 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ hH i) ≤
      12 * β := by
  classical
  have hpoint :
      avgOutside S (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ hH i) ≤
        avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i hi
      exact G.edgeRaoFullAliceHeavyRightCondFiberTv_le_sqrt_condFiberRelEnt n σ S τ hH i)
  have hnonneg :
      ∀ i, i ∉ S → 0 ≤ G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i := by
    intro i hi
    exact
      FDist.condFiberRelEnt_nonneg_auto
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (edgeRaoTargetEdge (E := E) i)
        G.right
        (G.edgeRaoSampleVar n σ S i)
  have hsqrt_avg :
      avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) ≤
        Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) :=
    avgOutside_sqrt_le_sqrt_avgOutside S _ hnonneg
  have hsqrt_cmi :
      Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) ≤
        Real.sqrt ((12 * β) ^ 2) :=
    Real.sqrt_le_sqrt hcmi
  have hβ12 : 0 ≤ 12 * β := by positivity
  calc
    avgOutside S (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ hH i)
        ≤ avgOutside S
          (fun i => Real.sqrt
            (G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) := hpoint
    _ ≤ Real.sqrt
          (avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyRightCondFiberRelEnt n σ S τ hH i)) :=
          hsqrt_avg
    _ ≤ Real.sqrt ((12 * β) ^ 2) := hsqrt_cmi
    _ = 12 * β := by
          rw [Real.sqrt_sq hβ12]

omit [DecidableEq A] in
/-- On positive Alice endpoint fibers, endpoint-indexed Rao sample laws are the canonical
conditional laws of the Rao sample variable given Alice's target endpoint under the
won-set-conditioned Rao source.  The positivity hypothesis avoids the unrelated zero-fiber
fallbacks in `FDist.condFst`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenLeftCoord_eq_condLawGiven_left_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (hx : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p x ≠ 0) :
    G.edgeRaoSampleGivenLeftCoord n σ S hS i x =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetLeft i rv)
        (G.edgeRaoSampleVar n σ S i)
        x := by
  classical
  have hx' :
      ((G.conditionedEdgesOnWins n σ S hS).map (fun es => G.left (es i))).p x ≠ 0 := by
    simpa [conditionedCoordinateEdgeMarginal, FDist.map_map] using hx
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ S hS)
  let : Nonempty (Fin n → E) := hEdges
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoSampleGivenLeftCoord conditionedRawEdgesGivenLeftCoord
    conditionedRawEdgesWithLeftCoord edgeRaoTargetLeft edgeRaoTargetEdge edgeRaoSampleVar
  rw [← FDist.condLawGiven_prod_fst_event_map
    (G.conditionedEdgesOnWins n σ S hS)
    (FDist.iid edgeRaoFairBool n)
    (fun es => G.left (es i))
    (fun ev => G.edgeRaoSample n σ S i ev.1 ev.2)
    x
    hx']

omit [DecidableEq A] in
/-- On positive Bob endpoint fibers, endpoint-indexed Rao sample laws are the canonical
conditional laws of the Rao sample variable given Bob's target endpoint under the
won-set-conditioned Rao source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenRightCoord_eq_condLawGiven_right_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (hy : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p y ≠ 0) :
    G.edgeRaoSampleGivenRightCoord n σ S hS i y =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetRight i rv)
        (G.edgeRaoSampleVar n σ S i)
        y := by
  classical
  have hy' :
      ((G.conditionedEdgesOnWins n σ S hS).map (fun es => G.right (es i))).p y ≠ 0 := by
    simpa [conditionedCoordinateEdgeMarginal, FDist.map_map] using hy
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ S hS)
  let : Nonempty (Fin n → E) := hEdges
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoSampleGivenRightCoord conditionedRawEdgesGivenRightCoord
    conditionedRawEdgesWithRightCoord edgeRaoTargetRight edgeRaoTargetEdge edgeRaoSampleVar
  rw [← FDist.condLawGiven_prod_fst_event_map
    (G.conditionedEdgesOnWins n σ S hS)
    (FDist.iid edgeRaoFairBool n)
    (fun es => G.right (es i))
    (fun ev => G.edgeRaoSample n σ S i ev.1 ev.2)
    y
    hy']

omit [DecidableEq A] in
/-- On positive full-edge fibers, the true Rao reference law is the conditional law of the
canonical Rao sample variable given the full target hidden edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0) :
    G.edgeRaoTrueReferenceLaw n σ S hS i e =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        (G.edgeRaoSampleVar n σ S i)
        e := by
  classical
  have he' :
      ((G.conditionedEdgesOnWins n σ S hS).map (fun es => es i)).p e ≠ 0 := by
    simpa [conditionedCoordinateEdgeMarginal] using he
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ S hS)
  let : Nonempty (Fin n → E) := hEdges
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  unfold edgeRaoTrueReferenceLaw conditionedRawEdgesGivenEdgeCoord
    conditionedRawEdgesWithEdgeCoord edgeRaoTargetEdge edgeRaoSampleVar
  rw [← FDist.condLawGiven_prod_fst_event_map
    (G.conditionedEdgesOnWins n σ S hS)
    (FDist.iid edgeRaoFairBool n)
    (fun es => es i)
    (fun ev => G.edgeRaoSample n σ S i ev.1 ev.2)
    e
    he']

omit [DecidableEq A] in
/-- On positive Alice endpoint fibers, the endpoint-indexed `(A, R_{-i})` laws are canonical
conditional laws of the mask-retaining `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (hx : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p x ≠ 0) :
    G.edgeRaoARMinusGivenLeftCoord n σ S hS i x =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetLeft i rv)
        (G.edgeRaoARMinusVar n σ S i)
        x := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have hxFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => G.edgeRaoTargetLeft i rv)).p x ≠ 0 := by
    have hmarg :
        (G.edgeRaoConditionedSource n σ S hS).map
            (fun rv => G.edgeRaoTargetLeft i rv) =
          (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left := by
      unfold edgeRaoTargetLeft
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    simpa [hmarg] using hx
  unfold edgeRaoARMinusGivenLeftCoord
  rw [G.edgeRaoSampleGivenLeftCoord_eq_condLawGiven_left_of_pos n σ S hS i x hx]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := fun rv => G.edgeRaoTargetLeft i rv)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoARMinusOfSample n)
    (f := x)
    hxFine]
  rfl

omit [DecidableEq A] in
/-- On positive Bob endpoint fibers, the endpoint-indexed `(A, R_{-i})` laws are canonical
conditional laws of the mask-retaining `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenRightCoord_eq_condLawGiven_right_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (hy : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p y ≠ 0) :
    G.edgeRaoARMinusGivenRightCoord n σ S hS i y =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetRight i rv)
        (G.edgeRaoARMinusVar n σ S i)
        y := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have hyFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => G.edgeRaoTargetRight i rv)).p y ≠ 0 := by
    have hmarg :
        (G.edgeRaoConditionedSource n σ S hS).map
            (fun rv => G.edgeRaoTargetRight i rv) =
          (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right := by
      unfold edgeRaoTargetRight
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    simpa [hmarg] using hy
  unfold edgeRaoARMinusGivenRightCoord
  rw [G.edgeRaoSampleGivenRightCoord_eq_condLawGiven_right_of_pos n σ S hS i y hy]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := fun rv => G.edgeRaoTargetRight i rv)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoARMinusOfSample n)
    (f := y)
    hyFine]
  rfl

omit [DecidableEq A] in
/-- On positive full-edge fibers, the true `(A, R_{-i})` reference law is the canonical
conditional law of the mask-retaining `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0) :
    G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        (G.edgeRaoARMinusVar n σ S i)
        e := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have heFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (edgeRaoTargetEdge (E := E) i)).p e ≠ 0 := by
    rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
    exact he
  unfold edgeRaoARMinusTrueReferenceLaw
  rw [G.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := edgeRaoTargetEdge (E := E) i)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoARMinusOfSample n)
    (f := e)
    heFine]
  rfl

omit [DecidableEq A] in
/-- Positivity in the true full-edge `(A, R_{-i})` reference law gives positivity of the
corresponding joint `(E_i, A, R_{-i})` source fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
      (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
        (e, ζ) ≠ 0 := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) := G.edgeRaoARMinusNonempty n
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have heFine : (μ.map Fine).p e ≠ 0 := by
    dsimp [μ, Fine]
    rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
    exact he
  have hζBase : (FDist.condLawGiven μ Fine Base e).p ζ ≠ 0 := by
    dsimp [μ, Fine, Base]
    rw [← G.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    exact hζ
  exact FDist.pair_map_ne_zero_of_condLawGiven_ne_zero μ Fine Base e ζ heFine hζBase

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber has positive unconditioned public
`(E_i, R_{-i})` mass. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hd' : ((μ.cond W hW).map Fine).p (e, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hfineEvent : μ.probNNReal (fun rv => W rv ∧ Fine rv = (e, ζ)) ≠ 0 := by
    intro hzero
    apply hd'
    rw [FDist.cond_map_apply μ W hW Fine (e, ζ)]
    simp [hzero]
  have hpublic :
      μ.probNNReal (fun rv => Cvar rv = (e, ζ.2)) ≠ 0 := by
    exact FDist.probNNReal_ne_zero_of_mono μ
      (fun rv => W rv ∧ Fine rv = (e, ζ))
      (fun rv => Cvar rv = (e, ζ.2))
      (by
        intro rv hrv
        rcases hrv with ⟨_hWrv, hfine⟩
        have htarget : edgeRaoTargetEdge (E := E) i rv = e := (Prod.ext_iff.mp hfine).1
        have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
        have hr : (G.edgeRaoARMinusVar n σ S i rv).2 = ζ.2 := congrArg Prod.snd hζrv
        apply Prod.ext
        · simpa [Cvar, edgeRaoEdgePublicVar] using htarget
        · simpa [Cvar, edgeRaoEdgePublicVar, edgeRaoARMinusVar,
            edgeRaoARMinusOfSample, edgeRaoSampleVar, edgeRaoSample] using hr)
      hfineEvent
  dsimp [μ, Cvar] at hpublic
  rw [FDist.map_apply]
  exact hpublic

/-- A positive true full-edge `(A, R_{-i})` fiber makes Rao's public projection event positive. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAnswerProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (e, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hd' : ((μ.cond W hW).map Fine).p (e, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (e, ζ.2) ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (e, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoEdgePublic_answerProjection_iff_target_arMinus_wins
          n σ S i e ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have htarget : edgeRaoTargetEdge (E := E) i rv = e := (Prod.ext_iff.mp hfine).1
      have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoEdgePublic_answerProjection_iff_target_arMinus_wins
          n σ S i e ζ rv).mpr ⟨htarget, hζrv, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hpos :=
    FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (e, ζ.2)) (d := (e, ζ)) (E := Eevent)
      hW hd' hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hpos

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber is positive in Alice's endpoint
`(X_i, A, R_{-i})` law. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e)).p ζ ≠ 0 := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) := G.edgeRaoARMinusNonempty n
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let FineLeft : ((Fin n → E) × (Fin n → Bool)) → X := fun rv => G.edgeRaoTargetLeft i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have hleft :
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p (G.left e) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.left he
  have hleftFine : (μ.map FineLeft).p (G.left e) ≠ 0 := by
    have hmap : μ.map FineLeft = (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left := by
      dsimp [μ, FineLeft, edgeRaoTargetLeft]
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    rw [hmap]
    exact hleft
  have hedgePair :
      (μ.map fun rv => (Fine rv, Base rv)).p (e, ζ) ≠ 0 := by
    dsimp [μ, Fine, Base]
    exact G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hleftPair : (μ.map fun rv => (FineLeft rv, Base rv)).p (G.left e, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (μ.map fun rv => (Fine rv, Base rv))
        (fun p : E × ((Fin n → Option A) × EdgeRaoR G n) => (G.left p.1, p.2))
        hedgePair
    simpa [Fine, FineLeft, Base, edgeRaoTargetLeft, FDist.map_map] using hmap
  have hcond :=
    FDist.condLawGiven_ne_zero_of_pair_map_ne_zero
      μ FineLeft Base (G.left e) ζ hleftFine hleftPair
  rw [G.edgeRaoARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos
    n σ S hS i (G.left e) hleft]
  exact hcond

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber is positive in Bob's endpoint
`(Y_i, A, R_{-i})` law. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)).p ζ ≠ 0 := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) := G.edgeRaoARMinusNonempty n
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let FineRight : ((Fin n → E) × (Fin n → Bool)) → Y := fun rv => G.edgeRaoTargetRight i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have hright :
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p (G.right e) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.right he
  have hrightFine : (μ.map FineRight).p (G.right e) ≠ 0 := by
    have hmap : μ.map FineRight = (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right := by
      dsimp [μ, FineRight, edgeRaoTargetRight]
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    rw [hmap]
    exact hright
  have hedgePair :
      (μ.map fun rv => (Fine rv, Base rv)).p (e, ζ) ≠ 0 := by
    dsimp [μ, Fine, Base]
    exact G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hrightPair : (μ.map fun rv => (FineRight rv, Base rv)).p (G.right e, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (μ.map fun rv => (Fine rv, Base rv))
        (fun p : E × ((Fin n → Option A) × EdgeRaoR G n) => (G.right p.1, p.2))
        hedgePair
    simpa [Fine, FineRight, Base, edgeRaoTargetRight, FDist.map_map] using hmap
  have hcond :=
    FDist.condLawGiven_ne_zero_of_pair_map_ne_zero
      μ FineRight Base (G.right e) ζ hrightFine hrightPair
  rw [G.edgeRaoARMinusGivenRightCoord_eq_condLawGiven_right_of_pos
    n σ S hS i (G.right e) hright]
  exact hcond

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber gives a positive canonical
`(X_i, A, R_{-i})` pair fiber under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pair_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
      (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
        (G.left e, ζ) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let FineLeft : ((Fin n → E) × (Fin n → Bool)) → X := fun rv => G.edgeRaoTargetLeft i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have hedgePair :
      (μ.map fun rv => (Fine rv, Base rv)).p (e, ζ) ≠ 0 := by
    dsimp [μ, Fine, Base]
    exact G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hmap :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (μ.map fun rv => (Fine rv, Base rv))
      (fun p : E × ((Fin n → Option A) × EdgeRaoR G n) => (G.left p.1, p.2))
      hedgePair
  simpa [Fine, FineLeft, Base, edgeRaoTargetLeft, FDist.map_map] using hmap

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber gives a positive canonical
`(Y_i, A, R_{-i})` pair fiber under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pair_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
      (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
        (G.right e, ζ) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let FineRight : ((Fin n → E) × (Fin n → Bool)) → Y := fun rv => G.edgeRaoTargetRight i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have hedgePair :
      (μ.map fun rv => (Fine rv, Base rv)).p (e, ζ) ≠ 0 := by
    dsimp [μ, Fine, Base]
    exact G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  have hmap :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (μ.map fun rv => (Fine rv, Base rv))
      (fun p : E × ((Fin n → Option A) × EdgeRaoR G n) => (G.right p.1, p.2))
      hedgePair
  simpa [Fine, FineRight, Base, edgeRaoTargetRight, FDist.map_map] using hmap

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber has positive unconditioned Alice-endpoint
public `(X_i,R_{-i})` mass. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublic_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (G.left e, ζ.2) ≠ 0 := by
  classical
  have hedgePublic :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have hmap :=
    FDist.map_point_ne_zero_of_point_ne_zero
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i))
      (fun c : E × EdgeRaoR G n => (G.left c.1, c.2))
      (a := (e, ζ.2))
      hedgePublic
  simpa [FDist.map_map, edgeRaoEdgePublicVar, edgeRaoLeftPublicVar, edgeRaoTargetLeft]
    using hmap

omit [DecidableEq A] in
/-- A positive true full-edge `(A, R_{-i})` fiber has positive unconditioned Bob-endpoint
public `(Y_i,R_{-i})` mass. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublic_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (G.right e, ζ.2) ≠ 0 := by
  classical
  have hedgePublic :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have hmap :=
    FDist.map_point_ne_zero_of_point_ne_zero
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i))
      (fun c : E × EdgeRaoR G n => (G.right c.1, c.2))
      (a := (e, ζ.2))
      hedgePublic
  simpa [FDist.map_map, edgeRaoEdgePublicVar, edgeRaoRightPublicVar, edgeRaoTargetRight]
    using hmap

omit [DecidableEq A] in
/-- Alice's AR-minus completion kernel is the canonical conditional law of Alice's completed
view after conditioning on `(X_i, A, R_{-i})` under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusLeftViewKernel_eq_condLawGiven_left_arMinus_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hx : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p x ≠ 0)
    (hζ : (G.edgeRaoARMinusGivenLeftCoord n σ S hS i x).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => x⟩
    G.edgeRaoARMinusLeftViewKernel n σ S hS i x ζ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => (G.parallelRepeat n).left rv.1)
        (x, ζ) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => x⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → X := fun rv => G.edgeRaoTargetLeft i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → X :=
    fun rv => (G.parallelRepeat n).left rv.1
  let PhiZ : ((Fin n → E) × (Fin n → Bool)) → Fin n → X :=
    fun rv => G.edgeRaoPhi n i x (G.edgeRaoSampleVar n σ S i rv)
  have hxFine : (μ.map Fine).p x ≠ 0 := by
    have hmap : μ.map Fine = (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left := by
      dsimp [μ, Fine, edgeRaoTargetLeft]
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    rw [hmap]
    exact hx
  have hζBase : (FDist.condLawGiven μ Fine Base x).p ζ ≠ 0 := by
    dsimp [μ, Fine, Base]
    rw [← G.edgeRaoARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos n σ S hS i x hx]
    exact hζ
  have hphi :
      FDist.condLawGiven μ Fine (fun rv => (Base rv, PhiZ rv)) x =
        FDist.condLawGiven μ Fine (fun rv => (Base rv, Zvar rv)) x := by
    unfold FDist.condLawGiven
    exact FDist.condFst_congr_on_fiber_of_marginal_ne_zero
      (μ := μ) (Cvar := Fine)
      (Zvar := fun rv => (Base rv, PhiZ rv))
      (Zvar' := fun rv => (Base rv, Zvar rv))
      x hxFine (by
        intro rv hrv
        apply Prod.ext
        · rfl
        · dsimp [Fine, PhiZ, Zvar, edgeRaoTargetLeft] at hrv ⊢
          rw [← hrv]
          exact G.edgeRaoPhi_sample_left n σ S i rv.1 rv.2)
  unfold edgeRaoARMinusLeftViewKernel
  rw [G.edgeRaoSampleGivenLeftCoord_eq_condLawGiven_left_of_pos n σ S hS i x hx]
  change ((FDist.condLawGiven μ Fine (G.edgeRaoSampleVar n σ S i) x).map
      (fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPhi n i x ω))).condFst ζ =
    FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (x, ζ)
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ) (Fine := Fine) (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPhi n i x ω))
    (f := x) hxFine]
  change (FDist.condLawGiven μ Fine (fun rv => (Base rv, PhiZ rv)) x).condFst ζ =
    FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (x, ζ)
  rw [hphi]
  exact FDist.condLawGiven_pair_condFst_eq μ Fine Base Zvar x ζ hxFine hζBase

omit [DecidableEq A] in
/-- Bob's AR-minus completion kernel is the canonical conditional law of Bob's completed view
after conditioning on `(Y_i, A, R_{-i})` under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusRightViewKernel_eq_condLawGiven_right_arMinus_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hy : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p y ≠ 0)
    (hζ : (G.edgeRaoARMinusGivenRightCoord n σ S hS i y).p ζ ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => y⟩
    G.edgeRaoARMinusRightViewKernel n σ S hS i y ζ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => (G.parallelRepeat n).right rv.1)
        (y, ζ) := by
  classical
  let : Nonempty (Fin n → Y) := ⟨fun _ => y⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → Y := fun rv => G.edgeRaoTargetRight i rv
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Y :=
    fun rv => (G.parallelRepeat n).right rv.1
  let PsiZ : ((Fin n → E) × (Fin n → Bool)) → Fin n → Y :=
    fun rv => G.edgeRaoPsi n i y (G.edgeRaoSampleVar n σ S i rv)
  have hyFine : (μ.map Fine).p y ≠ 0 := by
    have hmap : μ.map Fine = (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right := by
      dsimp [μ, Fine, edgeRaoTargetRight]
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    rw [hmap]
    exact hy
  have hζBase : (FDist.condLawGiven μ Fine Base y).p ζ ≠ 0 := by
    dsimp [μ, Fine, Base]
    rw [← G.edgeRaoARMinusGivenRightCoord_eq_condLawGiven_right_of_pos n σ S hS i y hy]
    exact hζ
  have hpsi :
      FDist.condLawGiven μ Fine (fun rv => (Base rv, PsiZ rv)) y =
        FDist.condLawGiven μ Fine (fun rv => (Base rv, Zvar rv)) y := by
    unfold FDist.condLawGiven
    exact FDist.condFst_congr_on_fiber_of_marginal_ne_zero
      (μ := μ) (Cvar := Fine)
      (Zvar := fun rv => (Base rv, PsiZ rv))
      (Zvar' := fun rv => (Base rv, Zvar rv))
      y hyFine (by
        intro rv hrv
        apply Prod.ext
        · rfl
        · dsimp [Fine, PsiZ, Zvar, edgeRaoTargetRight] at hrv ⊢
          rw [← hrv]
          exact G.edgeRaoPsi_sample_right n σ S i rv.1 rv.2)
  unfold edgeRaoARMinusRightViewKernel
  rw [G.edgeRaoSampleGivenRightCoord_eq_condLawGiven_right_of_pos n σ S hS i y hy]
  change ((FDist.condLawGiven μ Fine (G.edgeRaoSampleVar n σ S i) y).map
      (fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPsi n i y ω))).condFst ζ =
    FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (y, ζ)
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ) (Fine := Fine) (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPsi n i y ω))
    (f := y) hyFine]
  change (FDist.condLawGiven μ Fine (fun rv => (Base rv, PsiZ rv)) y).condFst ζ =
    FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (y, ζ)
  rw [hpsi]
  exact FDist.condLawGiven_pair_condFst_eq μ Fine Base Zvar y ζ hyFine hζBase

omit [DecidableEq A] in
/-- The true full-edge Rao sample law, conditioned further on `(A, R_{-i})`, is the canonical
conditional law of the full endpoint-view pair given `(E_i, A, R_{-i})` under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoTrueReferenceLaw_views_condFst_eq_condLawGiven_edge_arMinus_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty ((Fin n → X) × (Fin n → Y)) :=
      ⟨(fun _ => G.left e, fun _ => G.right e)⟩
    ((G.edgeRaoTrueReferenceLaw n σ S hS i e).map fun ω =>
      (G.edgeRaoARMinusOfSample n ω,
        (G.edgeRaoPhi n i (G.left e) ω, G.edgeRaoPsi n i (G.right e) ω))).condFst ζ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) := by
  classical
  let : Nonempty ((Fin n → X) × (Fin n → Y)) :=
    ⟨(fun _ => G.left e, fun _ => G.right e)⟩
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) := G.edgeRaoARMinusNonempty n
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let OutZ : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv =>
      (G.edgeRaoPhi n i (G.left e) (G.edgeRaoSampleVar n σ S i rv),
        G.edgeRaoPsi n i (G.right e) (G.edgeRaoSampleVar n σ S i rv))
  have heFine : (μ.map Fine).p e ≠ 0 := by
    dsimp [μ, Fine]
    rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
    exact he
  have hζBase : (FDist.condLawGiven μ Fine Base e).p ζ ≠ 0 := by
    dsimp [μ, Fine, Base]
    rw [← G.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    exact hζ
  have hout :
      FDist.condLawGiven μ Fine (fun rv => (Base rv, OutZ rv)) e =
        FDist.condLawGiven μ Fine (fun rv => (Base rv, Zvar rv)) e := by
    unfold FDist.condLawGiven
    exact FDist.condFst_congr_on_fiber_of_marginal_ne_zero
      (μ := μ) (Cvar := Fine)
      (Zvar := fun rv => (Base rv, OutZ rv))
      (Zvar' := fun rv => (Base rv, Zvar rv))
      e heFine (by
        intro rv hrv
        dsimp [Fine, OutZ, Zvar]
        rw [← hrv]
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · dsimp [edgeRaoSampleVar, edgeRaoTargetEdge]
            exact G.edgeRaoPhi_sample_left n σ S i rv.1 rv.2
          · dsimp [edgeRaoSampleVar, edgeRaoTargetEdge]
            exact G.edgeRaoPsi_sample_right n σ S i rv.1 rv.2)
  rw [G.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ) (Fine := Fine) (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := fun ω =>
      (G.edgeRaoARMinusOfSample n ω,
        (G.edgeRaoPhi n i (G.left e) ω, G.edgeRaoPsi n i (G.right e) ω)))
    (f := e) heFine]
  change (FDist.condLawGiven μ Fine (fun rv => (Base rv, OutZ rv)) e).condFst ζ =
    FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (e, ζ)
  rw [hout]
  exact FDist.condLawGiven_pair_condFst_eq μ Fine Base Zvar e ζ heFine hζBase

omit [DecidableEq A] in
/-- The canonical Alice conditional-fiber TV for the mask-retaining `(A, R_{-i})` variable is the
weighted endpoint/full-edge TV expression from Rao's fixed-event statement. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftARMinusCondFiberTv_eq_weighted_arMinus_true_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftARMinusCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e))
          (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e) := by
  classical
  unfold edgeRaoLeftARMinusCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hleft :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p (G.left e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.left
        he
    rw [G.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    rw [G.edgeRaoARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos
      n σ S hS i (G.left e) hleft]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoARMinusVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.left
              (G.edgeRaoARMinusVar n σ S i)
              (G.left e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetLeft i rv)
              (G.edgeRaoARMinusVar n σ S i)
              (G.left e))
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoARMinusVar n σ S i)
              e)
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.left
            (G.edgeRaoARMinusVar n σ S i)
            (G.left e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetLeft i rv)
            (G.edgeRaoARMinusVar n σ S i)
            (G.left e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]
    rw [FDist.tv_comm]

omit [DecidableEq A] in
/-- The canonical Bob conditional-fiber TV for the mask-retaining `(A, R_{-i})` variable is the
weighted full-edge/endpoint TV expression from Rao's fixed-event statement. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightARMinusCondFiberTv_eq_weighted_true_arMinus_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightARMinusCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
          (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)) := by
  classical
  unfold edgeRaoRightARMinusCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hright :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p (G.right e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.right
        he
    rw [G.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    rw [G.edgeRaoARMinusGivenRightCoord_eq_condLawGiven_right_of_pos
      n σ S hS i (G.right e) hright]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoARMinusVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.right
              (G.edgeRaoARMinusVar n σ S i)
              (G.right e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoARMinusVar n σ S i)
              e)
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetRight i rv)
              (G.edgeRaoARMinusVar n σ S i)
              (G.right e))
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.right
            (G.edgeRaoARMinusVar n σ S i)
            (G.right e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetRight i rv)
            (G.edgeRaoARMinusVar n σ S i)
            (G.right e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]

omit [DecidableEq A] in
/-- The canonical Alice conditional-fiber TV is exactly the weighted endpoint/reference
Rao-sample TV expression.  It combines the conditioned-source marginal identity with the
fine/coarse conditional-law identifications. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCondFiberTv_eq_weighted_sample_true_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
          (G.edgeRaoTrueReferenceLaw n σ S hS i e) := by
  classical
  unfold edgeRaoLeftCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hleft :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p (G.left e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.left
        he
    rw [G.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    rw [G.edgeRaoSampleGivenLeftCoord_eq_condLawGiven_left_of_pos n σ S hS i (G.left e) hleft]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoSampleVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.left
              (G.edgeRaoSampleVar n σ S i)
              (G.left e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetLeft i rv)
              (G.edgeRaoSampleVar n σ S i)
              (G.left e))
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoSampleVar n σ S i)
              e)
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.left
            (G.edgeRaoSampleVar n σ S i)
            (G.left e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetLeft i rv)
            (G.edgeRaoSampleVar n σ S i)
            (G.left e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]
    rw [FDist.tv_comm]

omit [DecidableEq A] in
/-- The canonical Bob conditional-fiber TV is exactly the weighted reference/endpoint
Rao-sample TV expression. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCondFiberTv_eq_weighted_true_sample_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoTrueReferenceLaw n σ S hS i e)
          (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e)) := by
  classical
  unfold edgeRaoRightCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hright :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p (G.right e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.right
        he
    rw [G.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
    rw [G.edgeRaoSampleGivenRightCoord_eq_condLawGiven_right_of_pos n σ S hS i (G.right e) hright]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoSampleVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.right
              (G.edgeRaoSampleVar n σ S i)
              (G.right e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoSampleVar n σ S i)
              e)
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetRight i rv)
              (G.edgeRaoSampleVar n σ S i)
              (G.right e))
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.right
            (G.edgeRaoSampleVar n σ S i)
            (G.right e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetRight i rv)
            (G.edgeRaoSampleVar n σ S i)
            (G.right e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If every point in a finite support carries at least threshold mass, then the support-cardinality
times the threshold is at most one. -/
theorem _root_.Games.EdgeProjectionGame.fdist_card_mul_threshold_le_one_of_threshold_le_mass
    {α : Type*} [Fintype α]
    (μ : FDist α) (P : α → Prop) [DecidablePred P]
    {τ : ℝ}
    (hP : ∀ a, P a → τ ≤ (μ.p a : ℝ)) :
    (Fintype.card {a : α // P a} : ℝ) * τ ≤ 1 := by
  classical
  have hcard_sum :
      (Fintype.card {a : α // P a} : ℝ) * τ =
        ∑ a : {a : α // P a}, τ := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hthreshold_le_mass :
      (∑ a : {a : α // P a}, τ) ≤
        ∑ a : {a : α // P a}, (μ.p a.1 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro a _ha
    exact hP a.1 a.2
  have hsubtype_sum :
      (∑ a : {a : α // P a}, (μ.p a.1 : ℝ)) =
        ∑ a : α, if P a then (μ.p a : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (f := fun a : α => (μ.p a : ℝ)) (p := P)]
    simp
  have hfilter_le_full :
      (∑ a : α, if P a then (μ.p a : ℝ) else 0) ≤
        ∑ a : α, (μ.p a : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro a _ha
    by_cases hPa : P a
    · simp [hPa]
    · simp [hPa]
  calc
    (Fintype.card {a : α // P a} : ℝ) * τ =
        ∑ a : {a : α // P a}, τ := hcard_sum
    _ ≤ ∑ a : {a : α // P a}, (μ.p a.1 : ℝ) := hthreshold_le_mass
    _ = ∑ a : α, if P a then (μ.p a : ℝ) else 0 := hsubtype_sum
    _ ≤ ∑ a : α, (μ.p a : ℝ) := hfilter_le_full
    _ = 1 := μ.sum_real_p_eq_one

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Real-cardinality form of the threshold support bound. -/
theorem _root_.Games.EdgeProjectionGame.fdist_card_le_inv_threshold_of_threshold_le_mass
    {α : Type*} [Fintype α]
    (μ : FDist α) (P : α → Prop) [DecidablePred P]
    {τ : ℝ}
    (hτ : 0 < τ)
    (hP : ∀ a, P a → τ ≤ (μ.p a : ℝ)) :
    (Fintype.card {a : α // P a} : ℝ) ≤ τ⁻¹ := by
  have hmass :
      (Fintype.card {a : α // P a} : ℝ) * τ ≤ 1 :=
    fdist_card_mul_threshold_le_one_of_threshold_le_mass μ P hP
  have hinv_nonneg : 0 ≤ τ⁻¹ := le_of_lt (inv_pos.mpr hτ)
  have hmul :
      ((Fintype.card {a : α // P a} : ℝ) * τ) * τ⁻¹ ≤ 1 * τ⁻¹ :=
    mul_le_mul_of_nonneg_right hmass hinv_nonneg
  have hcard_eq :
      ((Fintype.card {a : α // P a} : ℝ) * τ) * τ⁻¹ =
        (Fintype.card {a : α // P a} : ℝ) := by
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ), mul_one]
  calc
    (Fintype.card {a : α // P a} : ℝ) =
        ((Fintype.card {a : α // P a} : ℝ) * τ) * τ⁻¹ := hcard_eq.symm
    _ ≤ 1 * τ⁻¹ := hmul
    _ = τ⁻¹ := one_mul _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value Alice heavy support has total threshold mass at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_heavy_support_mass_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (c : X × EdgeRaoR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoLeftHeavyAt n σ S i τ c a} : ℝ) *
        τ ≤ 1 := by
  classical
  let μ : FDist (Fin n → Option A) :=
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, G.edgeRaoSelectedAlice n σ S rv)).condFst c)
  exact
    fdist_card_mul_threshold_le_one_of_threshold_le_mass
      (μ := μ)
      (P := G.edgeRaoLeftHeavyAt n σ S i τ c)
      (by
        intro a ha
        simp [edgeRaoLeftHeavyAt] at ha
        exact ha)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value Alice heavy support has real cardinality at most `τ⁻¹`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_heavy_support_card_le_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (hτ : 0 < τ)
    (c : X × EdgeRaoR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoLeftHeavyAt n σ S i τ c a} : ℝ) ≤
      τ⁻¹ := by
  classical
  let μ : FDist (Fin n → Option A) :=
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, G.edgeRaoSelectedAlice n σ S rv)).condFst c)
  exact
    fdist_card_le_inv_threshold_of_threshold_le_mass
      (μ := μ)
      (P := G.edgeRaoLeftHeavyAt n σ S i τ c)
      hτ
      (by
        intro a ha
        simp [edgeRaoLeftHeavyAt] at ha
        exact ha)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value Bob heavy support has total threshold mass at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_heavy_support_mass_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (c : Y × EdgeRaoR G n) :
    (Fintype.card {b : Fin n → Option B // G.edgeRaoRightHeavyAt n σ S i τ c b} : ℝ) *
        τ ≤ 1 := by
  classical
  let μ : FDist (Fin n → Option B) :=
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, G.edgeRaoSelectedBob n σ S rv)).condFst c)
  exact
    fdist_card_mul_threshold_le_one_of_threshold_le_mass
      (μ := μ)
      (P := G.edgeRaoRightHeavyAt n σ S i τ c)
      (by
        intro b hb
        simp [edgeRaoRightHeavyAt] at hb
        exact hb)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value Bob heavy support has real cardinality at most `τ⁻¹`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_heavy_support_card_le_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (hτ : 0 < τ)
    (c : Y × EdgeRaoR G n) :
    (Fintype.card {b : Fin n → Option B // G.edgeRaoRightHeavyAt n σ S i τ c b} : ℝ) ≤
      τ⁻¹ := by
  classical
  let μ : FDist (Fin n → Option B) :=
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, G.edgeRaoSelectedBob n σ S rv)).condFst c)
  exact
    fdist_card_le_inv_threshold_of_threshold_le_mass
      (μ := μ)
      (P := G.edgeRaoRightHeavyAt n σ S i τ c)
      hτ
      (by
        intro b hb
        simp [edgeRaoRightHeavyAt] at hb
        exact hb)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value right Alice-heavy support has total threshold mass at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightAlice_heavy_support_mass_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (c : Y × EdgeRaoR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoRightAliceHeavyAt n σ S i τ c a} : ℝ) *
        τ ≤ 1 := by
  classical
  exact
    fdist_card_mul_threshold_le_one_of_threshold_le_mass
      (μ := G.edgeRaoSelectedAliceGivenRightPublic n σ S i c)
      (P := G.edgeRaoRightAliceHeavyAt n σ S i τ c)
      (by
        intro a ha
        simp [edgeRaoRightAliceHeavyAt] at ha
        exact ha)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed-public-value right Alice-heavy support has real cardinality at most `τ⁻¹`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightAlice_heavy_support_card_le_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    {τ : ℝ}
    (hτ : 0 < τ)
    (c : Y × EdgeRaoR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoRightAliceHeavyAt n σ S i τ c a} : ℝ) ≤
      τ⁻¹ := by
  classical
  exact
    fdist_card_le_inv_threshold_of_threshold_le_mass
      (μ := G.edgeRaoSelectedAliceGivenRightPublic n σ S i c)
      (P := G.edgeRaoRightAliceHeavyAt n σ S i τ c)
      hτ
      (by
        intro a ha
        simp [edgeRaoRightAliceHeavyAt] at ha
        exact ha)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed full-public Alice-heavy support has total threshold mass at most one. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_heavy_support_mass_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (r : EdgeRaoFullR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoFullAliceHeavyAt n σ S τ r a} : ℝ) *
        τ ≤ 1 := by
  classical
  exact
    fdist_card_mul_threshold_le_one_of_threshold_le_mass
      (μ := G.edgeRaoSelectedAliceGivenFullPublic n σ S r)
      (P := G.edgeRaoFullAliceHeavyAt n σ S τ r)
      (by
        intro a ha
        simp [edgeRaoFullAliceHeavyAt] at ha
        exact ha)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fixed full-public Alice-heavy support has real cardinality at most `τ⁻¹`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_heavy_support_card_le_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 < τ)
    (r : EdgeRaoFullR G n) :
    (Fintype.card {a : Fin n → Option A // G.edgeRaoFullAliceHeavyAt n σ S τ r a} : ℝ) ≤
      τ⁻¹ := by
  classical
  exact
    fdist_card_le_inv_threshold_of_threshold_le_mass
      (μ := G.edgeRaoSelectedAliceGivenFullPublic n σ S r)
      (P := G.edgeRaoFullAliceHeavyAt n σ S τ r)
      hτ
      (by
        intro a ha
        simp [edgeRaoFullAliceHeavyAt] at ha
        exact ha)

/-- A positive full-public Alice-heavy event fiber can only occur on a full-public Alice-heavy
answer. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    G.edgeRaoFullAliceHeavyAt n σ S τ r a := by
  classical
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
  let m : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  have ha' : m r a ≠ 0 := by
    simpa [m, Rvar, Avar, W] using ha
  by_contra hnot
  have hevent_zero :
      (G.edgeRaoSource n).probNNReal
          (fun rv => Rvar rv = r ∧ Avar rv = a ∧ W rv) = 0 := by
    unfold FDist.probNNReal
    apply Finset.sum_eq_zero
    intro rv _hrv
    by_cases hrv_event : Rvar rv = r ∧ Avar rv = a ∧ W rv
    · rcases hrv_event with ⟨hr, haA, _hWraw, hHeavy⟩
      have hHeavy' : G.edgeRaoFullAliceHeavyAt n σ S τ r a := by
        have hAeq : G.edgeRaoSelectedAlice n σ S rv = a := by
          simpa [Avar] using haA
        have hreq : G.edgeRaoFullR n S rv.1 rv.2 = r := by
          simpa [Rvar] using hr
        rw [edgeRaoFullAliceHeavy] at hHeavy
        rw [hreq, hAeq] at hHeavy
        exact hHeavy
      exact False.elim (hnot hHeavy')
    · simp [hrv_event]
  have hweighted :=
    FDist.publicEventFiberMass_weighted_eq_probNNReal
      (G.edgeRaoSource n) Rvar Avar W r a
  by_cases hr : ((G.edgeRaoSource n).map Rvar).p r = 0
  · have hmzero : m r a = 0 := by
      have hrprob :
          (G.edgeRaoSource n).probNNReal (fun rv => Rvar rv = r) = 0 := by
        simpa [FDist.map_apply] using hr
      simp [m, FDist.publicEventFiberMass, FDist.map_apply, hrprob]
    exact ha' hmzero
  · have hprod_zero : ((G.edgeRaoSource n).map Rvar).p r * m r a = 0 := by
      simpa [m, hevent_zero] using hweighted
    have hmzero : m r a = 0 := by
      exact (mul_eq_zero.mp hprod_zero).resolve_left hr
    exact ha' hmzero

/-- Conditioning the full-public edge-vector product fiber by Alice's selected answer and the
won-set event gives the corresponding positive `(R,A)` fiber of the full-public Alice-heavy
conditioned source.

This is the local fixed-event identity needed before applying tensorization to the target-edge
coordinate marginals.  The heavy predicate disappears inside the fiber because positivity of the
public-answer mass forces the fixed answer to be heavy. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_fullPublic_edges_cond_eq_condLawGiven_fullPublicSelectedAlice
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let base : FDist (Fin n → E) :=
      ((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r
    let Eevent : (Fin n → E) → Prop :=
      fun es =>
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
          G.rawWinsOn n σ S es
    letI : DecidablePred Eevent := Classical.decPred _
    let hE : base.probNNReal Eevent ≠ 0 := by
      let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
        fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
      let Cvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
        fun rv => G.edgeRaoFullR n S rv.1 rv.2
      let Fine : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → E := fun rv => rv.1
      have hd :
          ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map Fine).p (r, a) ≠ 0 := by
        simpa [Fine] using
          G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
            n σ S τ hH r a ha
      have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
        G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
      have hiff :
          ∀ rv,
            Cvar rv = r ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (r, a) := by
        intro rv
        constructor
        · rintro ⟨hrv, hEv⟩
          rcases hEv with ⟨hA, hraw⟩
          have hA' : G.edgeRaoSelectedAlice n σ S rv = a := by
            simpa [edgeRaoSelectedAlice] using hA
          have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
            have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
              simpa [Cvar] using hrv
            rw [edgeRaoFullAliceHeavy, hrv', hA']
            exact hheavyAt
          exact ⟨⟨hraw, hheavy⟩, by
            dsimp [Fine, Cvar]
            exact Prod.ext hrv hA'⟩
        · rintro ⟨hWrv, hfine⟩
          have hrv : Cvar rv = r := (Prod.ext_iff.mp hfine).1
          have hA' : G.edgeRaoSelectedAlice n σ S rv = a := (Prod.ext_iff.mp hfine).2
          exact ⟨hrv, by
            dsimp [Eevent, Zvar]
            exact ⟨by simpa [edgeRaoSelectedAlice] using hA', hWrv.1⟩⟩
      dsimp [base]
      exact
        FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
          (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
          (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
          hH
          (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
          hiff
    base.cond Eevent hE =
      FDist.condLawGiven
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv))
        (fun rv => rv.1)
        (r, a) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let base : FDist (Fin n → E) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r
  let Eevent : (Fin n → E) → Prop :=
    fun es =>
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
        G.rawWinsOn n σ S es
  let : DecidablePred Eevent := Classical.decPred _
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → E := fun rv => rv.1
  have hc : ((G.edgeRaoSource n).map Cvar).p r ≠ 0 := by
    simpa [Cvar] using
      G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos n σ S τ r a ha
  have hd : ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map Fine).p (r, a) ≠ 0 := by
    simpa [Fine] using
      G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
        n σ S τ hH r a ha
  have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
    G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
  have hiff :
      ∀ rv,
        Cvar rv = r ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (r, a) := by
    intro rv
    constructor
    · rintro ⟨hrv, hEv⟩
      rcases hEv with ⟨hA, hraw⟩
      have hA' : G.edgeRaoSelectedAlice n σ S rv = a := by
        simpa [edgeRaoSelectedAlice] using hA
      have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
        have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
          simpa [Cvar] using hrv
        rw [edgeRaoFullAliceHeavy, hrv', hA']
        exact hheavyAt
      exact ⟨⟨hraw, hheavy⟩, by
        dsimp [Fine, Cvar]
        exact Prod.ext hrv hA'⟩
    · rintro ⟨hWrv, hfine⟩
      have hrv : Cvar rv = r := (Prod.ext_iff.mp hfine).1
      have hA' : G.edgeRaoSelectedAlice n σ S rv = a := (Prod.ext_iff.mp hfine).2
      exact ⟨hrv, by
        dsimp [Eevent, Zvar]
        exact ⟨by simpa [edgeRaoSelectedAlice] using hA', hWrv.1⟩⟩
  have hE :
      base.probNNReal Eevent ≠ 0 := by
    dsimp [base]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
        (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
        (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
        hH
        (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
        hiff
  change base.cond Eevent hE =
    FDist.condLawGiven
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      Fine Zvar (r, a)
  exact
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_event_iff
      (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
      (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
      hH hc hE
      (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
      hiff

/-- The positive fibers of the event-mass kernel for Rao's full-public Alice-heavy event are
contained in the full-public Alice-heavy answer support. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_support_card_le_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 < τ)
    (r : EdgeRaoFullR G n) :
    (Fintype.card
      {a : Fin n → Option A //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
          r a ≠ 0} : ℝ) ≤
      τ⁻¹ := by
  classical
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
  let m : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  have hsupport :
      ∀ a : Fin n → Option A, m r a ≠ 0 →
        G.edgeRaoFullAliceHeavyAt n σ S τ r a := by
    intro a ha
    exact G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a (by
      simpa [m, Rvar, Avar, W] using ha)
  let f :
      {a : Fin n → Option A // m r a ≠ 0} →
        {a : Fin n → Option A // G.edgeRaoFullAliceHeavyAt n σ S τ r a} :=
    fun a => ⟨a.1, hsupport a.1 a.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hab
  have hcard_nat :
      Fintype.card {a : Fin n → Option A // m r a ≠ 0} ≤
        Fintype.card {a : Fin n → Option A //
          G.edgeRaoFullAliceHeavyAt n σ S τ r a} :=
    Fintype.card_le_of_injective f hf
  have hcard_real :
      (Fintype.card {a : Fin n → Option A // m r a ≠ 0} : ℝ) ≤
        (Fintype.card {a : Fin n → Option A //
          G.edgeRaoFullAliceHeavyAt n σ S τ r a} : ℝ) := by
    exact_mod_cast hcard_nat
  exact le_trans hcard_real
    (G.edgeRaoFullAlice_heavy_support_card_le_inv n σ S hτ r)

/-- Rao-threshold version of the heavy public-fiber support bound, in the `2^h` form expected by
the generic small-support tensorization theorem. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_support_card_le_pow2_log2_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (r : EdgeRaoFullR G n) :
    (Fintype.card
      {a : Fin n → Option A //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          r a ≠ 0} : ℝ) ≤
      pow2 (log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹)) := by
  classical
  have hp : 0 < G.rawWinsOnProb n σ S :=
    G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hτ : 0 < 5 * β ^ 2 * G.rawWinsOnProb n σ S := by
    positivity
  have hcard :=
    G.edgeRaoFullAlice_publicEventFiberMass_support_card_le_inv
      n σ S hτ r
  have hpow :
      pow2 (log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹)) =
        (5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹ := by
    have hx : 0 < ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) :=
      inv_pos.mpr hτ
    unfold pow2 log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show Real.log 2 *
        (Real.log ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) / Real.log 2) =
          Real.log ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) by
      field_simp [ne_of_gt (Real.log_pos one_lt_two)]]
    exact Real.exp_log hx
  rw [hpow]
  exact hcard

/-- The full-public Alice-heavy event fiber is dominated by the raw won-set event fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_le_rawWins
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A) :
    FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≤
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1)
        r a := by
  classical
  exact
    FDist.publicEventFiberMass_mono_event
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv => G.rawWinsOn n σ S rv.1)
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
      (by
        intro rv hrv
        exact hrv.1)
      r a

/-- Public-fiber event mass for the raw won-set fiber is exactly Rao's won-set probability. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMass_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    FDist.publicFiberEventMass
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1)) =
      G.rawWinsOnProb n σ S := by
  classical
  rw [FDist.publicEventFiberMass_eventMass_eq_prob]
  dsimp [FDist.prob, rawWinsOnProb]
  rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]

/-- `NNReal` version of the raw won-set public-fiber event-mass identity. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMassNNReal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1)) =
      G.rawWinsOnProbNNReal n σ S := by
  classical
  rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
  exact G.edgeRaoSource_rawWinsOnProbNNReal n σ S

/-- The raw won-set public-fiber event mass is nonzero exactly when Rao's won-set probability is
nonzero. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMassNNReal_ne_zero
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1)) ≠ 0 := by
  classical
  rw [G.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMassNNReal_eq]
  exact hS

/-- Public-fiber event mass for the full-public Alice-heavy fiber is the corresponding
unconditioned source event probability. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) :
    FDist.publicFiberEventMass
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)) =
      (G.edgeRaoSource n).prob
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  rw [FDist.publicEventFiberMass_eventMass_eq_prob]

/-- `NNReal` version of the full-public Alice-heavy public-fiber event-mass identity. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) :
    FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)) =
      (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fieldwise extensionality for full Rao public side information. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullR_ext_apply
    (G : EdgeProjectionGame X Y A B E) {n : ℕ}
    {r s : EdgeRaoFullR G n}
    (hmask : ∀ j, r.mask j = s.mask j)
    (hedge : ∀ j, r.edge j = s.edge j)
    (hside : ∀ j, r.side j = s.side j) :
    r = s := by
  cases r
  cases s
  simp only [EdgeRaoFullR.mk.injEq] at *
  exact ⟨funext hmask, funext hedge, funext hside⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Fieldwise extensionality for Rao public side information. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoR_ext_apply
    (G : EdgeProjectionGame X Y A B E) {n : ℕ}
    {r s : EdgeRaoR G n}
    (hmask : ∀ j, r.mask j = s.mask j)
    (hedge : ∀ j, r.edge j = s.edge j)
    (hside : ∀ j, r.side j = s.side j) :
    r = s := by
  cases r
  cases s
  simp only [EdgeRaoR.mk.injEq] at *
  exact ⟨funext hmask, funext hedge, funext hside⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Project full Rao public side information back to the `R_{-i}` variable `EdgeRaoR` by
forgetting the one-sided endpoint at the target coordinate. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRMinusOfFullR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (r : EdgeRaoFullR G n) : EdgeRaoR G n where
  mask := r.mask
  edge := r.edge
  side := fun j =>
    if j = i then
      if j ∈ S then r.side j else none
    else r.side j

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Erase the target mask bit from the `EdgeRaoR` encoding.

Rao's printed `R_{-i}` removes both `V_i` and `T_i`.  `EdgeRaoR` has a full `Fin n → Bool` mask
field, so Rao's printed projection is represented by setting the target mask to a canonical
value. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRDropTargetMask
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n)
    (r : EdgeRaoR G n) : EdgeRaoR G n where
  mask := fun j => if j = i then false else r.mask j
  edge := r.edge
  side := r.side

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's printed `R_{-i}` projection from full public data: forget the target endpoint and
erase the target mask bit. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperRMinusOfFullR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (r : EdgeRaoFullR G n) : EdgeRaoR G n :=
  G.edgeRaoRDropTargetMask i (G.edgeRaoRMinusOfFullR S i r)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, forgetting the target coordinate endpoint from full public data recovers
Rao's `R_{-i}` public variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRMinusOfFullR_fullR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoRMinusOfFullR S i (G.edgeRaoFullR n S rv.1 rv.2) =
      G.edgeRaoR n S i rv.1 rv.2 := by
  classical
  apply G.edgeRaoR_ext_apply
  · intro j
    simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR]
  · intro j
    simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR]
  · intro j
    by_cases hji : j = i
    · subst j
      by_cases hiS : i ∈ S
      · simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR, hiS]
      · simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR, hiS]
    · by_cases hjS : j ∈ S
      · simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR, hji, hjS]
      · by_cases hv : rv.2 j
        · simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR, hji, hjS, hv]
        · simp [edgeRaoRMinusOfFullR, edgeRaoFullR, edgeRaoR, hji, hjS, hv]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, Rao's printed `R_{-i}` is the `EdgeRaoR` encoding of `R_{-i}` with the
target mask erased. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperRMinusOfFullR_fullR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoPaperRMinusOfFullR S i (G.edgeRaoFullR n S rv.1 rv.2) =
      G.edgeRaoRDropTargetMask i (G.edgeRaoR n S i rv.1 rv.2) := by
  simp [edgeRaoPaperRMinusOfFullR, G.edgeRaoRMinusOfFullR_fullR]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Project a full-public Alice fiber `(R, A)` to the mask-retaining `(A, R_{-i})`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusOfFullPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (x : EdgeRaoFullR G n × (Fin n → Option A)) :
    (Fin n → Option A) × EdgeRaoR G n :=
  (x.2, G.edgeRaoRMinusOfFullR S i x.1)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Project a full-public Alice fiber `(R, A)` to Rao's printed `(A, R_{-i})`, erasing the
target mask bit as well as the target one-sided endpoint. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusOfFullPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (x : EdgeRaoFullR G n × (Fin n → Option A)) :
    (Fin n → Option A) × EdgeRaoR G n :=
  (x.2, G.edgeRaoPaperRMinusOfFullR S i x.1)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's printed `(A, R_{-i})` variable on source points, represented in the `EdgeRaoR` type with
a canonical erased target mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (Fin n → Option A) × EdgeRaoR G n :=
  ((G.edgeRaoARMinusVar n σ S i rv).1,
    G.edgeRaoRDropTargetMask i (G.edgeRaoARMinusVar n σ S i rv).2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's printed `(A, R_{-i})` projection of an auxiliary sample, with the target mask erased. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusOfSample
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ) (i : Fin n)
    (ω : EdgeRaoSample G n) : (Fin n → Option A) × EdgeRaoR G n :=
  (ω.a, G.edgeRaoRDropTargetMask i ω.r)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Projecting the auxiliary sample to Rao's printed `(A, R_{-i})` gives `edgeRaoPaperARMinusVar`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusOfSample_sampleVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoPaperARMinusOfSample n i (G.edgeRaoSampleVar n σ S i rv) =
      G.edgeRaoPaperARMinusVar n σ S i rv := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice endpoint law for Rao's printed `(A, R_{-i})` variable. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenLeftCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoSampleGivenLeftCoord n σ S hS i x).map
    (G.edgeRaoPaperARMinusOfSample n i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob endpoint law for Rao's printed `(A, R_{-i})` variable. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenRightCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoSampleGivenRightCoord n σ S hS i y).map
    (G.edgeRaoPaperARMinusOfSample n i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Full-edge true law for Rao's printed `(A, R_{-i})` variable. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusTrueReferenceLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoTrueReferenceLaw n σ S hS i e).map
    (G.edgeRaoPaperARMinusOfSample n i)

omit [DecidableEq A] in
/-- On positive Alice endpoint fibers, endpoint-indexed paper `(A, R_{-i})` laws are canonical
conditional laws of Rao's printed variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (hx : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p x ≠ 0) :
    G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i x =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetLeft i rv)
        (G.edgeRaoPaperARMinusVar n σ S i)
        x := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have hxFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => G.edgeRaoTargetLeft i rv)).p x ≠ 0 := by
    have hmarg :
        (G.edgeRaoConditionedSource n σ S hS).map
            (fun rv => G.edgeRaoTargetLeft i rv) =
          (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left := by
      unfold edgeRaoTargetLeft
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    simpa [hmarg] using hx
  unfold edgeRaoPaperARMinusGivenLeftCoord
  rw [G.edgeRaoSampleGivenLeftCoord_eq_condLawGiven_left_of_pos n σ S hS i x hx]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := fun rv => G.edgeRaoTargetLeft i rv)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoPaperARMinusOfSample n i)
    (f := x)
    hxFine]
  rfl

omit [DecidableEq A] in
/-- On positive Bob endpoint fibers, endpoint-indexed paper `(A, R_{-i})` laws are canonical
conditional laws of Rao's printed variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusGivenRightCoord_eq_condLawGiven_right_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (hy : ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p y ≠ 0) :
    G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i y =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => G.edgeRaoTargetRight i rv)
        (G.edgeRaoPaperARMinusVar n σ S i)
        y := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have hyFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => G.edgeRaoTargetRight i rv)).p y ≠ 0 := by
    have hmarg :
        (G.edgeRaoConditionedSource n σ S hS).map
            (fun rv => G.edgeRaoTargetRight i rv) =
          (G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right := by
      unfold edgeRaoTargetRight
      rw [← G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
      rw [FDist.map_map]
    simpa [hmarg] using hy
  unfold edgeRaoPaperARMinusGivenRightCoord
  rw [G.edgeRaoSampleGivenRightCoord_eq_condLawGiven_right_of_pos n σ S hS i y hy]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := fun rv => G.edgeRaoTargetRight i rv)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoPaperARMinusOfSample n i)
    (f := y)
    hyFine]
  rfl

omit [DecidableEq A] in
/-- On positive full-edge fibers, the true paper `(A, R_{-i})` law is the canonical conditional
law of Rao's printed variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0) :
    G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        (G.edgeRaoPaperARMinusVar n σ S i)
        e := by
  classical
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  have heFine :
      ((G.edgeRaoConditionedSource n σ S hS).map
          (edgeRaoTargetEdge (E := E) i)).p e ≠ 0 := by
    rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
    exact he
  unfold edgeRaoPaperARMinusTrueReferenceLaw
  rw [G.edgeRaoTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := G.edgeRaoConditionedSource n σ S hS)
    (Fine := edgeRaoTargetEdge (E := E) i)
    (Zvar := G.edgeRaoSampleVar n σ S i)
    (g := G.edgeRaoPaperARMinusOfSample n i)
    (f := e)
    heFine]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The `EdgeRaoR` encoding stores the target mask bit at `i`; on source points this is the
side-revealing bit `V_i`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusVar_targetMask
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (G.edgeRaoARMinusVar n σ S i rv).2.mask i = rv.2 i := by
  simp [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar, edgeRaoSample, edgeRaoR]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The target mask bit `V_i` stored in the mask-retaining `AR_{-i}` encoding is fair under the
plain won-set source.

This is the same `V_i` fairness as `edgeRaoConditionedSource_targetMask_marginal`, restated for
the variable that appears in the finite Claim-30 algebra. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_arMinusTargetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i) =
      edgeRaoFairBool := by
  classical
  have hfun :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoARMinusVar n σ S i rv).2.mask i) =
        edgeRaoTargetMask (E := E) i := by
    funext rv
    exact G.edgeRaoARMinusVar_targetMask n σ S i rv
  rw [hfun]
  exact G.edgeRaoConditionedSource_targetMask_marginal n σ S hS i

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The target hidden edge and the `V_i` bit stored in `AR_{-i}` still split under the plain
won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetEdge_arMinusTargetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => (edgeRaoTargetEdge (E := E) i rv,
          (G.edgeRaoARMinusVar n σ S i rv).2.mask i)) =
      (G.conditionedCoordinateEdgeMarginal n σ S hS i).prod edgeRaoFairBool := by
  classical
  have hfun :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          (edgeRaoTargetEdge (E := E) i rv,
            (G.edgeRaoARMinusVar n σ S i rv).2.mask i)) =
        fun rv => (edgeRaoTargetEdge (E := E) i rv, edgeRaoTargetMask (E := E) i rv) := by
    funext rv
    rw [G.edgeRaoARMinusVar_targetMask n σ S i rv]
    rfl
  rw [hfun]
  exact G.edgeRaoConditionedSource_targetEdgeMask_marginal n σ S hS i

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Each value of the target mask bit has positive mass when expressed through the mask-retaining
`AR_{-i}` variable under the plain won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
    (G.edgeRaoConditionedSource n σ S hS).probNNReal
        (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  change μ.probNNReal (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b) ≠ 0
  rw [← FDist.map_apply μ (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i) b]
  rw [G.edgeRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i]
  simp [edgeRaoFairBool, FDist.uniform_apply]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- Conditioning the plain won-set source on the `V_i` bit stored in `AR_{-i}` leaves the target
hidden-edge marginal unchanged. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_condArMinusTargetMask_targetEdge_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (b : Bool) :
    ((G.edgeRaoConditionedSource n σ S hS).cond
        (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
        (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
          n σ S hS i b)).map (edgeRaoTargetEdge (E := E) i) =
      G.conditionedCoordinateEdgeMarginal n σ S hS i := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let f : ((Fin n → E) × (Fin n → Bool)) → E := edgeRaoTargetEdge (E := E) i
  let g : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i
  have hpair :
      μ.map (fun rv => (f rv, g rv)) =
        (G.conditionedCoordinateEdgeMarginal n σ S hS i).prod edgeRaoFairBool := by
    simpa [μ, f, g] using
      G.edgeRaoConditionedSource_targetEdge_arMinusTargetMask_marginal n σ S hS i
  have hbranch : μ.probNNReal (fun rv => g rv = b) ≠ 0 := by
    simpa [μ, g] using
      G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero n σ S hS i b
  have hfair : edgeRaoFairBool.probNNReal (fun y => y = b) ≠ 0 := by
    unfold edgeRaoFairBool FDist.probNNReal
    simp [FDist.uniform_apply]
  simpa [μ, f, g] using
    FDist.cond_map_pair_snd_event_map_fst_of_eq_prod
      μ
      (G.conditionedCoordinateEdgeMarginal n σ S hS i)
      edgeRaoFairBool f g b hpair hbranch hfair

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, projecting the full-public Alice fiber gives Rao's `(A, R_{-i})`
variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusOfFullPublic_fullR_selectedAlice
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoARMinusOfFullPublic S i
        (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv) =
      G.edgeRaoARMinusVar n σ S i rv := by
  classical
  apply Prod.ext
  · simp [edgeRaoARMinusOfFullPublic, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
      edgeRaoSampleVar, edgeRaoSample, edgeRaoSelectedAlice]
  · exact G.edgeRaoRMinusOfFullR_fullR S i rv

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, projecting a full-public Alice fiber gives Rao's printed `(A, R_{-i})`
with the target mask erased. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoPaperARMinusOfFullPublic S i
        (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv) =
      G.edgeRaoPaperARMinusVar n σ S i rv := by
  classical
  apply Prod.ext
  · simp [edgeRaoPaperARMinusOfFullPublic, edgeRaoPaperARMinusVar,
      edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
      edgeRaoSample, edgeRaoSelectedAlice]
  · simp [edgeRaoPaperARMinusOfFullPublic, edgeRaoPaperARMinusVar,
      edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
      edgeRaoSample, G.edgeRaoPaperRMinusOfFullR_fullR]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Reconstruct the full public transcript from a target edge, the target mask bit, and Rao's
printed `R_{-i}`.

This is the version with explicit `V_i` of `edgeRaoFullROfTargetAndR`; it mirrors the conditioning
on `V_i = 0` or `V_i = 1` in Rao's proof of Claim 30. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullROfTargetBranchAndR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (e : E) (b : Bool) (r : EdgeRaoR G n) : EdgeRaoFullR G n where
  mask := fun j => if j = i then b else r.mask j
  edge := r.edge
  side := fun j =>
    if j = i then
      if j ∈ S then r.side j
      else if b then some (Sum.inl (G.left e))
      else some (Sum.inr (G.right e))
    else
      r.side j

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, full public data is reconstructed from the target edge, the target
mask bit, and Rao's printed `R_{-i}`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullR_eq_fullROfTargetBranchAndPaperRMinus
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoFullR n S rv.1 rv.2 =
      G.edgeRaoFullROfTargetBranchAndR S i (edgeRaoTargetEdge i rv) (rv.2 i)
        (G.edgeRaoPaperRMinusOfFullR S i (G.edgeRaoFullR n S rv.1 rv.2)) := by
  classical
  apply G.edgeRaoFullR_ext_apply
  · intro j
    by_cases hji : j = i
    · subst j
      simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
        edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR]
    · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
        edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR, hji]
  · intro j
    simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
      edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR]
  · intro j
    by_cases hji : j = i
    · subst j
      by_cases hiS : i ∈ S
      · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
          edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR,
          edgeRaoTargetEdge, hiS]
      · by_cases hv : rv.2 i
        · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
            edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR,
            edgeRaoTargetEdge, hiS, hv]
        · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
            edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR,
            edgeRaoTargetEdge, hiS, hv]
    · by_cases hjS : j ∈ S
      · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
          edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR, hji, hjS]
      · by_cases hv : rv.2 j
        · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
            edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR, hji, hjS, hv]
        · simp [edgeRaoFullROfTargetBranchAndR, edgeRaoPaperRMinusOfFullR,
            edgeRaoRDropTargetMask, edgeRaoRMinusOfFullR, edgeRaoFullR, hji, hjS, hv]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Heavy-source Claim 30 TV cost for Rao's printed `(A, R_{-i})`, comparing conditioning on
Alice's endpoint with conditioning on the full hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoPaperARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Heavy-source Claim 30 TV cost for Rao's printed `(A, R_{-i})`, comparing conditioning on
Bob's endpoint with conditioning on the full hidden edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoPaperARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Erasing the target mask from the fiber variable cannot increase the Alice endpoint
Claim-30 TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_arMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hH i ≤
      G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ hH i := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let erase : (Fin n → Option A) × EdgeRaoR G n → (Fin n → Option A) × EdgeRaoR G n :=
    fun ζ => (ζ.1, G.edgeRaoRDropTargetMask i ζ.2)
  have hmap :
      (fun rv => erase (Base rv)) = G.edgeRaoPaperARMinusVar n σ S i := by
    funext rv
    rfl
  have h :=
    FDist.condFiberTv_map_le μ Fine G.left Base erase
  simpa [edgeRaoFullAliceHeavyLeftPaperARMinusTv, edgeRaoFullAliceHeavyLeftARMinusTv,
    μ, Fine, Base, erase, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Erasing the target mask from the fiber variable cannot increase the Bob endpoint Claim-30
TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyRightPaperARMinusTv_le_arMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hH i ≤
      G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ hH i := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let erase : (Fin n → Option A) × EdgeRaoR G n → (Fin n → Option A) × EdgeRaoR G n :=
    fun ζ => (ζ.1, G.edgeRaoRDropTargetMask i ζ.2)
  have hmap :
      (fun rv => erase (Base rv)) = G.edgeRaoPaperARMinusVar n σ S i := by
    funext rv
    rfl
  have h :=
    FDist.condFiberTv_map_le μ Fine G.right Base erase
  simpa [edgeRaoFullAliceHeavyRightPaperARMinusTv, edgeRaoFullAliceHeavyRightARMinusTv,
    μ, Fine, Base, erase, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Won-source conditional-fiber TV cost for Rao's printed `(A, R_{-i})`, with the target mask
bit erased.  This is the variable of Rao's Claim 30. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftPaperARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoPaperARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Won-source conditional-fiber TV cost for Rao's printed `(A, R_{-i})`, with the target mask
bit erased, for Bob's endpoint coarsening. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightPaperARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoPaperARMinusVar n σ S i)

omit [DecidableEq A] in
/-- The canonical Alice conditional-fiber TV for Rao's printed `(A, R_{-i})` variable is the
weighted endpoint/full-edge TV expression from Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftPaperARMinusCondFiberTv_eq_weighted_paper_arMinus_true_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoPaperARMinusGivenLeftCoord n σ S hS i (G.left e))
          (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e) := by
  classical
  unfold edgeRaoLeftPaperARMinusCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hleft :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p (G.left e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.left
        he
    rw [G.edgeRaoPaperARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos
      n σ S hS i e he]
    rw [G.edgeRaoPaperARMinusGivenLeftCoord_eq_condLawGiven_left_of_pos
      n σ S hS i (G.left e) hleft]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoPaperARMinusVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.left
              (G.edgeRaoPaperARMinusVar n σ S i)
              (G.left e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetLeft i rv)
              (G.edgeRaoPaperARMinusVar n σ S i)
              (G.left e))
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoPaperARMinusVar n σ S i)
              e)
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.left
            (G.edgeRaoPaperARMinusVar n σ S i)
            (G.left e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetLeft i rv)
            (G.edgeRaoPaperARMinusVar n σ S i)
            (G.left e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]
    rw [FDist.tv_comm]

omit [DecidableEq A] in
/-- The canonical Bob conditional-fiber TV for Rao's printed `(A, R_{-i})` variable is the
weighted full-edge/endpoint TV expression from Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightPaperARMinusCondFiberTv_eq_weighted_true_paper_arMinus_tv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i =
      ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
        FDist.tv
          (G.edgeRaoPaperARMinusTrueReferenceLaw n σ S hS i e)
          (G.edgeRaoPaperARMinusGivenRightCoord n σ S hS i (G.right e)) := by
  classical
  unfold edgeRaoRightPaperARMinusCondFiberTv FDist.condFiberTv FDist.fiberTv
  rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  refine Finset.sum_congr rfl ?_
  intro e _he_mem
  by_cases he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e = 0
  · simp [he]
  · have hright :
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p (G.right e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.right
        he
    rw [G.edgeRaoPaperARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos
      n σ S hS i e he]
    rw [G.edgeRaoPaperARMinusGivenRightCoord_eq_condLawGiven_right_of_pos
      n σ S hS i (G.right e) hright]
    change
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoPaperARMinusVar n σ S i)
              e)
            (FDist.condLawGivenCoarse
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              G.right
              (G.edgeRaoPaperARMinusVar n σ S i)
              (G.right e)) =
        ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (edgeRaoTargetEdge (E := E) i)
              (G.edgeRaoPaperARMinusVar n σ S i)
              e)
            (FDist.condLawGiven
              (G.edgeRaoConditionedSource n σ S hS)
              (fun rv => G.edgeRaoTargetRight i rv)
              (G.edgeRaoPaperARMinusVar n σ S i)
              (G.right e))
    have hcoarse :
        FDist.condLawGivenCoarse
            (G.edgeRaoConditionedSource n σ S hS)
            (edgeRaoTargetEdge (E := E) i)
            G.right
            (G.edgeRaoPaperARMinusVar n σ S i)
            (G.right e) =
          FDist.condLawGiven
            (G.edgeRaoConditionedSource n σ S hS)
            (fun rv => G.edgeRaoTargetRight i rv)
            (G.edgeRaoPaperARMinusVar n σ S i)
            (G.right e) := by
      rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
      rfl
    rw [hcoarse]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Erasing the target mask from the won-source fiber variable cannot increase the Alice
endpoint Claim-30 TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftPaperARMinusCondFiberTv_le_arMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoLeftARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let erase : (Fin n → Option A) × EdgeRaoR G n → (Fin n → Option A) × EdgeRaoR G n :=
    fun ζ => (ζ.1, G.edgeRaoRDropTargetMask i ζ.2)
  have hmap :
      (fun rv => erase (Base rv)) = G.edgeRaoPaperARMinusVar n σ S i := by
    funext rv
    rfl
  have h :=
    FDist.condFiberTv_map_le μ Fine G.left Base erase
  simpa [edgeRaoLeftPaperARMinusCondFiberTv, edgeRaoLeftARMinusCondFiberTv,
    μ, Fine, Base, erase, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Erasing the target mask from the won-source fiber variable cannot increase the Bob endpoint
Claim-30 TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightPaperARMinusCondFiberTv_le_arMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoRightARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let erase : (Fin n → Option A) × EdgeRaoR G n → (Fin n → Option A) × EdgeRaoR G n :=
    fun ζ => (ζ.1, G.edgeRaoRDropTargetMask i ζ.2)
  have hmap :
      (fun rv => erase (Base rv)) = G.edgeRaoPaperARMinusVar n σ S i := by
    funext rv
    rfl
  have h :=
    FDist.condFiberTv_map_le μ Fine G.right Base erase
  simpa [edgeRaoRightPaperARMinusCondFiberTv, edgeRaoRightARMinusCondFiberTv,
    μ, Fine, Base, erase, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Restore the target mask bit erased from Rao's printed `R_{-i}` representation. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRRestoreTargetMask
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n) (b : Bool)
    (r : EdgeRaoR G n) : EdgeRaoR G n where
  mask := fun j => if j = i then b else r.mask j
  edge := r.edge
  side := r.side

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Restore the mask-retaining `AR_{-i}` encoding from Rao's printed `(A, R_{-i})` and the erased
target mask bit. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusOfBranchPaper
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n)
    (z : ((Fin n → Option A) × EdgeRaoR G n) × Bool) :
    (Fin n → Option A) × EdgeRaoR G n :=
  (z.1.1, G.edgeRaoRRestoreTargetMask i z.2 z.1.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's printed `(A, R_{-i})` together with the erased target mask bit. -/
def _root_.Games.EdgeProjectionGame.edgeRaoBranchPaperARMinusVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
  (G.edgeRaoPaperARMinusVar n σ S i rv,
    (G.edgeRaoARMinusVar n σ S i rv).2.mask i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Under the won-set source, Rao's printed `(A, R_{-i})` variable is independent of the erased
target mask bit `V_i`.

The event `W_S` conditions only the hidden edge vector.  The side mask remains an iid fair vector,
and erasing coordinate `i` splits that iid vector into the erased mask and the original target
bit. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_paperARMinus_targetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => (G.edgeRaoPaperARMinusVar n σ S i rv,
          edgeRaoTargetMask (E := E) i rv)) =
      ((G.edgeRaoConditionedSource n σ S hS).map
          (G.edgeRaoPaperARMinusVar n σ S i)).prod edgeRaoFairBool := by
  classical
  let μE : FDist (Fin n → E) := G.conditionedEdgesOnWins n σ S hS
  let masks : FDist (Fin n → Bool) := FDist.iid edgeRaoFairBool n
  let drop : (Fin n → Bool) → Fin n → Bool :=
    fun ms => Function.update ms i false
  let paper : (Fin n → E) → (Fin n → Bool) → (Fin n → Option A) × EdgeRaoR G n :=
    fun es ms => (G.edgeRaoA n σ S es, G.edgeRaoRDropTargetMask i (G.edgeRaoR n S i es ms))
  have hpaper_update :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          G.edgeRaoPaperARMinusVar n σ S i rv) =
        fun rv => paper rv.1 (drop rv.2) := by
    funext rv
    dsimp [paper, drop]
    apply Prod.ext
    · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
        edgeRaoSampleVar, edgeRaoSample]
    · apply G.edgeRaoR_ext_apply
      · intro j
        by_cases hji : j = i
        · subst j
          simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
        · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR, hji]
      · intro j
        simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
          edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
      · intro j
        by_cases hji : j = i
        · subst j
          simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
        · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR, hji]
  have hjoint_fun :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoPaperARMinusVar n σ S i rv, edgeRaoTargetMask (E := E) i rv)) =
        fun rv => (paper rv.1 (drop rv.2), rv.2 i) := by
    funext rv
    simp [hpaper_update, edgeRaoTargetMask]
  have hsplit :
      (μE.prod masks).map (fun rv => (paper rv.1 (drop rv.2), rv.2 i)) =
        ((μE.prod (masks.map drop)).map fun rv => paper rv.1 rv.2).prod edgeRaoFairBool := by
    simpa [masks, drop] using
      FDist.prod_iid_map_update_right_prod μE edgeRaoFairBool n i false paper
  have hpaper :
      (μE.prod masks).map (G.edgeRaoPaperARMinusVar n σ S i) =
        (μE.prod (masks.map drop)).map fun rv => paper rv.1 rv.2 := by
    calc
      (μE.prod masks).map (G.edgeRaoPaperARMinusVar n σ S i) =
        (μE.prod masks).map
          (fun rv : (Fin n → E) × (Fin n → Bool) =>
            G.edgeRaoPaperARMinusVar n σ S i rv) := rfl
      _ =
        (μE.prod masks).map (fun rv => paper rv.1 (drop rv.2)) := by
          rw [hpaper_update]
      _ =
        (μE.prod (masks.map drop)).map fun rv => paper rv.1 rv.2 :=
          FDist.prod_map_fst_right_fn μE masks drop paper
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  rw [hjoint_fun, hsplit, hpaper]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The stronger joint form of
`edgeRaoConditionedSource_paperARMinus_targetMask_marginal`: the erased target mask bit is
independent even after retaining the target hidden edge together with Rao's printed
`(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_targetEdge_paperARMinus_targetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => ((edgeRaoTargetEdge (E := E) i rv,
          G.edgeRaoPaperARMinusVar n σ S i rv), edgeRaoTargetMask (E := E) i rv)) =
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => (edgeRaoTargetEdge (E := E) i rv,
            G.edgeRaoPaperARMinusVar n σ S i rv))).prod edgeRaoFairBool := by
  classical
  let μE : FDist (Fin n → E) := G.conditionedEdgesOnWins n σ S hS
  let masks : FDist (Fin n → Bool) := FDist.iid edgeRaoFairBool n
  let drop : (Fin n → Bool) → Fin n → Bool :=
    fun ms => Function.update ms i false
  let paper : (Fin n → E) → (Fin n → Bool) → (Fin n → Option A) × EdgeRaoR G n :=
    fun es ms => (G.edgeRaoA n σ S es, G.edgeRaoRDropTargetMask i (G.edgeRaoR n S i es ms))
  let base :
      (Fin n → E) → (Fin n → Bool) → E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun es ms => (es i, paper es ms)
  have hpaper_update :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          G.edgeRaoPaperARMinusVar n σ S i rv) =
        fun rv => paper rv.1 (drop rv.2) := by
    funext rv
    dsimp [paper, drop]
    apply Prod.ext
    · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
        edgeRaoSampleVar, edgeRaoSample]
    · apply G.edgeRaoR_ext_apply
      · intro j
        by_cases hji : j = i
        · subst j
          simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
        · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR, hji]
      · intro j
        simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
          edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
      · intro j
        by_cases hji : j = i
        · subst j
          simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR]
        · simp [edgeRaoPaperARMinusVar, edgeRaoARMinusVar, edgeRaoARMinusOfSample,
            edgeRaoSampleVar, edgeRaoSample, edgeRaoRDropTargetMask, edgeRaoR, hji]
  have hbase_update :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv)) =
        fun rv => base rv.1 (drop rv.2) := by
    funext rv
    simp [base, hpaper_update, edgeRaoTargetEdge]
  have hjoint_fun :
      (fun rv : (Fin n → E) × (Fin n → Bool) =>
          ((edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv),
            edgeRaoTargetMask (E := E) i rv)) =
        fun rv => (base rv.1 (drop rv.2), rv.2 i) := by
    funext rv
    simp [base, hpaper_update, edgeRaoTargetEdge, edgeRaoTargetMask]
  have hsplit :
      (μE.prod masks).map (fun rv => (base rv.1 (drop rv.2), rv.2 i)) =
        ((μE.prod (masks.map drop)).map fun rv => base rv.1 rv.2).prod edgeRaoFairBool := by
    simpa [masks, drop] using
      FDist.prod_iid_map_update_right_prod μE edgeRaoFairBool n i false base
  have hbase :
      (μE.prod masks).map
          (fun rv => (edgeRaoTargetEdge (E := E) i rv,
            G.edgeRaoPaperARMinusVar n σ S i rv)) =
        (μE.prod (masks.map drop)).map fun rv => base rv.1 rv.2 := by
    calc
      (μE.prod masks).map
          (fun rv => (edgeRaoTargetEdge (E := E) i rv,
            G.edgeRaoPaperARMinusVar n σ S i rv)) =
        (μE.prod masks).map (fun rv => base rv.1 (drop rv.2)) := by
          rw [hbase_update]
      _ =
        (μE.prod (masks.map drop)).map fun rv => base rv.1 rv.2 :=
          FDist.prod_map_fst_right_fn μE masks drop base
  rw [G.edgeRaoConditionedSource_eq_conditionedEdgesOnWins_prod_mask n σ S hS]
  rw [hjoint_fun, hsplit, hbase]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Postprocessing the target edge in the joint factorization preserves independence of the
erased target mask bit. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
    (G : EdgeProjectionGame X Y A B E)
    {C0 : Type*} [Fintype C0] [DecidableEq C0]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (φ : E → C0) :
    (G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => ((φ (edgeRaoTargetEdge (E := E) i rv),
          G.edgeRaoPaperARMinusVar n σ S i rv), edgeRaoTargetMask (E := E) i rv)) =
      ((G.edgeRaoConditionedSource n σ S hS).map
          (fun rv => (φ (edgeRaoTargetEdge (E := E) i rv),
            G.edgeRaoPaperARMinusVar n σ S i rv))).prod edgeRaoFairBool := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Base : ((Fin n → E) × (Fin n → Bool)) →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv)
  let Full : ((Fin n → E) × (Fin n → Bool)) →
      (E × ((Fin n → Option A) × EdgeRaoR G n)) × Bool :=
    fun rv => (Base rv, edgeRaoTargetMask (E := E) i rv)
  let coarsen :
      E × ((Fin n → Option A) × EdgeRaoR G n) →
        C0 × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun z => (φ z.1, z.2)
  let coarsenFull :
      (E × ((Fin n → Option A) × EdgeRaoR G n)) × Bool →
        (C0 × ((Fin n → Option A) × EdgeRaoR G n)) × Bool :=
    fun z => (coarsen z.1, z.2)
  have htarget :
      μ.map Full = (μ.map Base).prod edgeRaoFairBool := by
    simpa [μ, Base, Full] using
      G.edgeRaoConditionedSource_targetEdge_paperARMinus_targetMask_marginal n σ S hS i
  calc
    μ.map
        (fun rv => ((φ (edgeRaoTargetEdge (E := E) i rv),
          G.edgeRaoPaperARMinusVar n σ S i rv), edgeRaoTargetMask (E := E) i rv)) =
      (μ.map Full).map coarsenFull := by
        rw [FDist.map_map]
    _ =
      ((μ.map Base).prod edgeRaoFairBool).map coarsenFull := by
        rw [htarget]
    _ =
      ((μ.map Base).map coarsen).prod (edgeRaoFairBool.map id) := by
        exact FDist.prod_map_pair (μ.map Base) edgeRaoFairBool coarsen id
    _ =
      ((μ.map Base).map coarsen).prod edgeRaoFairBool := by
        simp
    _ =
      (μ.map
          (fun rv => (φ (edgeRaoTargetEdge (E := E) i rv),
            G.edgeRaoPaperARMinusVar n σ S i rv))).prod edgeRaoFairBool := by
        rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditional laws of the printed `(A, R_{-i})` with explicit `V_i` are the corresponding printed
conditional laws multiplied by the independent erased mask bit. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
    (G : EdgeProjectionGame X Y A B E)
    {C0 : Type*} [Fintype C0] [DecidableEq C0]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (φ : E → C0) (c : C0)
    (hc : ((G.edgeRaoConditionedSource n σ S hS).map
        (fun rv => φ (edgeRaoTargetEdge (E := E) i rv))).p c ≠ 0) :
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => φ (edgeRaoTargetEdge (E := E) i rv))
        (G.edgeRaoBranchPaperARMinusVar n σ S i)
        c =
      (FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => φ (edgeRaoTargetEdge (E := E) i rv))
        (G.edgeRaoPaperARMinusVar n σ S i)
        c).prod edgeRaoFairBool := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → C0 :=
    fun rv => φ (edgeRaoTargetEdge (E := E) i rv)
  let Bvar : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Vvar : ((Fin n → E) × (Fin n → Bool)) → Bool :=
    edgeRaoTargetMask (E := E) i
  have hbranch :
      G.edgeRaoBranchPaperARMinusVar n σ S i =
        fun rv => (Bvar rv, Vvar rv) := by
    funext rv
    apply Prod.ext
    · rfl
    · exact G.edgeRaoARMinusVar_targetMask n σ S i rv
  have hjoint :
      μ.map (fun rv => ((Cvar rv, Bvar rv), Vvar rv)) =
        (μ.map fun rv => (Cvar rv, Bvar rv)).prod edgeRaoFairBool := by
    simpa [μ, Cvar, Bvar, Vvar] using
      G.edgeRaoConditionedSource_coarseTarget_paperARMinus_targetMask_marginal
        n σ S hS i φ
  have hc' : (μ.map Cvar).p c ≠ 0 := by
    simpa [μ, Cvar] using hc
  rw [hbranch]
  exact
    FDist.condLawGiven_pair_prod_of_joint_prod
      μ Cvar Bvar Vvar edgeRaoFairBool hjoint c hc'

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The printed `(A, R_{-i})` with explicit `V_i` reconstructs the mask-retaining `AR_{-i}`
encoding. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusOfBranchPaper_branchPaperARMinusVar
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoARMinusOfBranchPaper i (G.edgeRaoBranchPaperARMinusVar n σ S i rv) =
      G.edgeRaoARMinusVar n σ S i rv := by
  classical
  apply Prod.ext
  · simp [edgeRaoARMinusOfBranchPaper, edgeRaoBranchPaperARMinusVar, edgeRaoPaperARMinusVar]
  · apply G.edgeRaoR_ext_apply
    · intro j
      by_cases hji : j = i
      · subst j
        simp [edgeRaoARMinusOfBranchPaper, edgeRaoBranchPaperARMinusVar,
          edgeRaoPaperARMinusVar, edgeRaoRRestoreTargetMask]
      · simp [edgeRaoARMinusOfBranchPaper, edgeRaoBranchPaperARMinusVar,
          edgeRaoPaperARMinusVar, edgeRaoRRestoreTargetMask, edgeRaoRDropTargetMask, hji]
    · intro j
      simp [edgeRaoARMinusOfBranchPaper, edgeRaoBranchPaperARMinusVar,
        edgeRaoPaperARMinusVar, edgeRaoRRestoreTargetMask, edgeRaoRDropTargetMask]
    · intro j
      simp [edgeRaoARMinusOfBranchPaper, edgeRaoBranchPaperARMinusVar,
        edgeRaoPaperARMinusVar, edgeRaoRRestoreTargetMask, edgeRaoRDropTargetMask]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Won-source conditional-fiber TV cost for the printed `(A, R_{-i})` with explicit `V_i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftBranchPaperARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.left
    (G.edgeRaoBranchPaperARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Won-source conditional-fiber TV cost for the printed `(A, R_{-i})` with explicit `V_i`, using
Bob's endpoint coarsening. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightBranchPaperARMinusCondFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  FDist.condFiberTv
    (G.edgeRaoConditionedSource n σ S hS)
    (edgeRaoTargetEdge (E := E) i)
    G.right
    (G.edgeRaoBranchPaperARMinusVar n σ S i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Adding the erased independent target mask bit to Rao's printed `(A, R_{-i})` variable does not
increase the Alice conditional-fiber TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftBranchPaperARMinusCondFiberTv_le_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftBranchPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Full : ((Fin n → E) × (Fin n → Bool)) →
      ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let K : ((Fin n → Option A) × EdgeRaoR G n) → FDist Bool :=
    fun _ => edgeRaoFairBool
  have hFine :
      ∀ e, (μ.map Fine).p e ≠ 0 →
        FDist.condLawGiven μ Fine Full e =
          (FDist.condLawGiven μ Fine Base e).bind fun b =>
            (K b).map fun v => (b, v) := by
    intro e he
    have hprod :=
      G.edgeRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
        n σ S hS i id e (by
          simpa [μ, Fine] using he)
    simpa [μ, Fine, Base, Full, K, FDist.prod] using hprod
  have hCoarse :
      ∀ e, (μ.map Fine).p e ≠ 0 →
        FDist.condLawGivenCoarse μ Fine G.left Full (G.left e) =
          (FDist.condLawGivenCoarse μ Fine G.left Base (G.left e)).bind fun b =>
            (K b).map fun v => (b, v) := by
    intro e he
    have hleft : ((μ.map Fine).map G.left).p (G.left e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero (μ.map Fine) G.left he
    have hprod :=
      G.edgeRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
        n σ S hS i G.left (G.left e) (by
          simpa [μ, Fine, FDist.map_map] using hleft)
    rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
    rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
    simpa [μ, Fine, Base, Full, K, FDist.prod] using hprod
  have h :=
    FDist.condFiberTv_bind_right_le μ Fine G.left Base Full K hFine hCoarse
  simpa [edgeRaoLeftBranchPaperARMinusCondFiberTv, edgeRaoLeftPaperARMinusCondFiberTv,
    μ, Fine, Base, Full, K] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Adding the erased independent target mask bit to Rao's printed `(A, R_{-i})` variable does not
increase the Bob conditional-fiber TV cost. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightBranchPaperARMinusCondFiberTv_le_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightBranchPaperARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoPaperARMinusVar n σ S i
  let Full : ((Fin n → E) × (Fin n → Bool)) →
      ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let K : ((Fin n → Option A) × EdgeRaoR G n) → FDist Bool :=
    fun _ => edgeRaoFairBool
  have hFine :
      ∀ e, (μ.map Fine).p e ≠ 0 →
        FDist.condLawGiven μ Fine Full e =
          (FDist.condLawGiven μ Fine Base e).bind fun b =>
            (K b).map fun v => (b, v) := by
    intro e he
    have hprod :=
      G.edgeRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
        n σ S hS i id e (by
          simpa [μ, Fine] using he)
    simpa [μ, Fine, Base, Full, K, FDist.prod] using hprod
  have hCoarse :
      ∀ e, (μ.map Fine).p e ≠ 0 →
        FDist.condLawGivenCoarse μ Fine G.right Full (G.right e) =
          (FDist.condLawGivenCoarse μ Fine G.right Base (G.right e)).bind fun b =>
            (K b).map fun v => (b, v) := by
    intro e he
    have hright : ((μ.map Fine).map G.right).p (G.right e) ≠ 0 :=
      FDist.map_point_ne_zero_of_point_ne_zero (μ.map Fine) G.right he
    have hprod :=
      G.edgeRaoBranchPaperARMinus_condLawGiven_coarseTarget_eq_paper_prod
        n σ S hS i G.right (G.right e) (by
          simpa [μ, Fine, FDist.map_map] using hright)
    rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
    rw [FDist.condLawGivenCoarse_eq_condLawGiven_coarseVar]
    simpa [μ, Fine, Base, Full, K, FDist.prod] using hprod
  have h :=
    FDist.condFiberTv_bind_right_le μ Fine G.right Base Full K hFine hCoarse
  simpa [edgeRaoRightBranchPaperARMinusCondFiberTv, edgeRaoRightPaperARMinusCondFiberTv,
    μ, Fine, Base, Full, K] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Alice TV cost of the mask-retaining `AR_{-i}` encoding is at most that of the printed
`(A, R_{-i})` with explicit `V_i`, of which it is a deterministic projection. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftARMinusCondFiberTv_le_branchPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoLeftBranchPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Branch :
      ((Fin n → E) × (Fin n → Bool)) →
        ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let restore :
      (((Fin n → Option A) × EdgeRaoR G n) × Bool) →
        (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusOfBranchPaper i
  have hmap : (fun rv => restore (Branch rv)) = G.edgeRaoARMinusVar n σ S i := by
    funext rv
    exact G.edgeRaoARMinusOfBranchPaper_branchPaperARMinusVar n σ S i rv
  have h := FDist.condFiberTv_map_le μ Fine G.left Branch restore
  simpa [edgeRaoLeftARMinusCondFiberTv, edgeRaoLeftBranchPaperARMinusCondFiberTv,
    μ, Fine, Branch, restore, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Bob TV cost of the mask-retaining `AR_{-i}` encoding is at most that of the printed
`(A, R_{-i})` with explicit `V_i`, of which it is a deterministic projection. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightARMinusCondFiberTv_le_branchPaperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoRightBranchPaperARMinusCondFiberTv n σ S hS i := by
  classical
  let : Nonempty (((Fin n → Option A) × EdgeRaoR G n) × Bool) :=
    ⟨((fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none }), false)⟩
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Branch :
      ((Fin n → E) × (Fin n → Bool)) →
        ((Fin n → Option A) × EdgeRaoR G n) × Bool :=
    G.edgeRaoBranchPaperARMinusVar n σ S i
  let restore :
      (((Fin n → Option A) × EdgeRaoR G n) × Bool) →
        (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusOfBranchPaper i
  have hmap : (fun rv => restore (Branch rv)) = G.edgeRaoARMinusVar n σ S i := by
    funext rv
    exact G.edgeRaoARMinusOfBranchPaper_branchPaperARMinusVar n σ S i rv
  have h := FDist.condFiberTv_map_le μ Fine G.right Branch restore
  simpa [edgeRaoRightARMinusCondFiberTv, edgeRaoRightBranchPaperARMinusCondFiberTv,
    μ, Fine, Branch, restore, hmap] using h

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Alice TV cost of the mask-retaining `AR_{-i}` encoding is controlled by Rao's printed
`(A, R_{-i})`: the only extra datum is the independent erased mask bit. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftARMinusCondFiberTv_le_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoLeftARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i :=
  le_trans
    (G.edgeRaoLeftARMinusCondFiberTv_le_branchPaperARMinusTv n σ S hS i)
    (G.edgeRaoLeftBranchPaperARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-side analogue of `edgeRaoLeftARMinusCondFiberTv_le_paperARMinusTv`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightARMinusCondFiberTv_le_paperARMinusTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoRightARMinusCondFiberTv n σ S hS i ≤
      G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i :=
  le_trans
    (G.edgeRaoRightARMinusCondFiberTv_le_branchPaperARMinusTv n σ S hS i)
    (G.edgeRaoRightBranchPaperARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On source points, the full public variable is reconstructed exactly from the target edge
and the `R_{-i}` public variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullR_eq_fullROfTargetAndR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoFullR n S rv.1 rv.2 =
      G.edgeRaoFullROfTargetAndR S i (edgeRaoTargetEdge i rv)
        (G.edgeRaoR n S i rv.1 rv.2) := by
  classical
  apply G.edgeRaoFullR_ext_apply
  · intro j
    simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR]
  · intro j
    simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR]
  · intro j
    by_cases hji : j = i
    · subst j
      by_cases hiS : i ∈ S
      · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, edgeRaoTargetEdge, hiS]
      · by_cases hv : rv.2 i
        · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, edgeRaoTargetEdge, hiS, hv]
        · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, edgeRaoTargetEdge, hiS, hv]
    · by_cases hjS : j ∈ S
      · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, hji, hjS]
      · by_cases hv : rv.2 j
        · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, hji, hjS, hv]
        · simp [edgeRaoFullROfTargetAndR, edgeRaoFullR, edgeRaoR, hji, hjS, hv]

/-- The full-public Alice-heavy posterior, projected to the mask-retaining `(A, R_{-i})`,
is the corresponding heavy-source law of `edgeRaoARMinusVar`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_map_arMinusOfFullPublic_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    (FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)).map (G.edgeRaoARMinusOfFullPublic S i) =
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map
        (G.edgeRaoARMinusVar n σ S i) := by
  classical
  rw [G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map n σ S τ hH]
  rw [FDist.map_map]
  apply FDist.ext
  intro ζ
  rw [FDist.map_apply, FDist.map_apply]
  apply FDist.probNNReal_congr
  intro rv
  rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]

/-- Sampling a target edge from the true full-public Alice-heavy fiber and then projecting
`(R, A)` to `(A, R_{-i})` reconstructs the true joint law of `(E_i, A, R_{-i})` under the
heavy source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_trueTarget_map_arMinus_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    (FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)).bind
        (fun x =>
          (FDist.condLawGiven
            (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
            (fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv))
            (edgeRaoTargetEdge (E := E) i)
            x).map fun e => (e, G.edgeRaoARMinusOfFullPublic S i x)) =
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Xvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    μ.map fun rv => (Xvar rv, Evar rv)
  have hpost : post = μ.map Xvar := by
    dsimp [post, μ, Xvar]
    exact G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map n σ S τ hH
  have hJfst : J.map Prod.fst = μ.map Xvar := by
    dsimp [J, Xvar]
    rw [FDist.map_map]
  have hjoint :
      (μ.map Xvar).bind
          (fun x => (FDist.condLawGiven μ Xvar Evar x).map fun e => (x, e)) =
        J := by
    dsimp [FDist.condLawGiven, J, Xvar, Evar]
    rw [← hJfst]
    exact FDist.bind_fst_condFst J
  calc
    post.bind
        (fun x =>
          (FDist.condLawGiven μ Xvar Evar x).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x))
        =
      (post.bind
        (fun x =>
          (FDist.condLawGiven μ Xvar Evar x).map fun e => (x, e))).map
        (fun y => (y.2, G.edgeRaoARMinusOfFullPublic S i y.1)) := by
          symm
          rw [FDist.map_bind]
          congr
          funext x
          rw [FDist.map_map]
    _ =
      ((μ.map Xvar).bind
        (fun x =>
          (FDist.condLawGiven μ Xvar Evar x).map fun e => (x, e))).map
        (fun y => (y.2, G.edgeRaoARMinusOfFullPublic S i y.1)) := by
          rw [hpost]
    _ = J.map (fun y => (y.2, G.edgeRaoARMinusOfFullPublic S i y.1)) := by
          rw [hjoint]
    _ = μ.map (fun rv => (Evar rv, G.edgeRaoARMinusOfFullPublic S i (Xvar rv))) := by
          dsimp [J]
          rw [FDist.map_map]
    _ = μ.map fun rv => (Evar rv, G.edgeRaoARMinusVar n σ S i rv) := by
          apply FDist.ext
          intro z
          rw [FDist.map_apply, FDist.map_apply]
          apply FDist.probNNReal_congr
          intro rv
          rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
    _ =
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv) := by
          rfl

/-- Rao's endpoint-coarse ideal full-public joint, written as a kernel over the full-public
Alice-heavy posterior.

This is the Bayes/disintegration rewriting needed before applying the full-public
public-fiber tensorization theorem: the ideal law that samples `E_i` and then resamples `(R,A)`
from the endpoint-coarse fiber has the same `(R,A)` marginal as the Alice-heavy public posterior,
so it can equivalently be expressed as that posterior followed by a conditional target-edge
kernel. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_coarseTargetCondFst_eq
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    (FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)).bind
        (fun x => (J.condFst x).map fun e => (x, e)) =
      J := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  have hpost : post = μ.map Xvar := by
    dsimp [post, μ, Xvar]
    exact G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map n σ S τ hH
  have hgeneric :
      (μ.map Xvar).bind (fun x => (J.condFst x).map fun e => (x, e)) = J := by
    dsimp [J]
    exact FDist.bind_fine_condLawGivenCoarse_swap_eq_marginal_bind_condFst
      (μ := μ) (Fine := Evar) (Coarse := Coarse) (Zvar := Xvar)
  calc
    post.bind (fun x => (J.condFst x).map fun e => (x, e))
        =
      (μ.map Xvar).bind (fun x => (J.condFst x).map fun e => (x, e)) := by
        rw [hpost]
    _ = J := hgeneric

/-- Full-public fixed-event form of the endpoint-coarse disintegration identity.

The true joint of the full-public fiber `(R,A)` with the target edge `E_i` and the endpoint-coarse
ideal joint have the same `(R,A)` marginal.  Therefore their TV is exactly the `(R,A)`-fiber
average of the true target-edge posterior versus the ideal endpoint-coarse posterior. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_target_coarseTarget_tv_eq_publicFiber_fiberTv
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    FDist.tv (μ.map fun rv => (Xvar rv, Evar rv)) J =
      FDist.fiberTv post
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  have hpost : post = μ.map Xvar := by
    dsimp [post, μ, Xvar]
    exact G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map
      n σ S τ hH
  have hgeneric :=
    FDist.tv_true_fine_coarseIdeal_eq_fiberTv_condLawGiven
      (μ := μ) (Fine := Evar) (Coarse := Coarse) (Zvar := Xvar)
  calc
    FDist.tv (μ.map fun rv => (Xvar rv, Evar rv)) J =
      FDist.fiberTv (μ.map Xvar)
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
        simpa [J, Evar, Xvar, μ] using hgeneric
    _ =
      FDist.fiberTv post
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
        rw [hpost]

/-- The full-public target-edge fiber average is exactly the conditional-fiber TV of the
full-public observable against the endpoint-coarse hidden edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiber_target_fiberTv_eq_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    FDist.fiberTv post
      (fun x => FDist.condLawGiven μ Xvar Evar x)
      (fun x => J.condFst x) =
      FDist.condFiberTv μ Evar Coarse Xvar := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  have hpost : post = μ.map Xvar := by
    dsimp [post, μ, Xvar]
    exact G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_eq_conditioned_map
      n σ S τ hH
  have hgeneric :=
    FDist.fiberTv_true_fine_coarseIdeal_eq_condFiberTv
      (μ := μ) (Fine := Evar) (Coarse := Coarse) (Zvar := Xvar)
  calc
    FDist.fiberTv post
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x)
        =
      FDist.fiberTv (μ.map Xvar)
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
        rw [hpost]
    _ = FDist.condFiberTv μ Evar Coarse Xvar := by
        simpa [J, μ, Evar, Xvar] using hgeneric

/-- Coarse endpoint fibers commute with the deterministic projection from full-public Alice
fibers `(R,A)` to the mask-retaining `(A,R_{-i})`.

This is the ideal-side analogue of
`edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_trueTarget_map_arMinus_eq`; specializing
`Coarse` to `G.left` or `G.right` gives the coarse laws appearing in the two Claim 30 endpoint
TV statements. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_bind_coarseFullPublic_map_arMinus_eq
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C] [DecidableEq C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Avar : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoARMinusVar n σ S i
    (μ.map Evar).bind
        (fun e =>
          (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)) =
      (μ.map Evar).bind
        (fun e =>
          (FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e)).map fun ζ =>
            (e, ζ)) := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Avar : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let φ : EdgeRaoFullR G n × (Fin n → Option A) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusOfFullPublic S i
  refine FDist.bind_congr_of_pos _ _ _ ?_
  intro e he
  have hcoarse : ((μ.map Evar).map Coarse).p (Coarse e) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero (μ.map Evar) Coarse he
  have hcoarse' : (μ.map fun rv => Coarse (Evar rv)).p (Coarse e) ≠ 0 := by
    simpa [FDist.map_map] using hcoarse
  have hmap :
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map φ =
        FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e) := by
    rw [FDist.condLawGivenCoarse_map_of_coarse_pos
      (μ := μ) (Fine := Evar) (Coarse := Coarse) (Zvar := Xvar)
      (g := φ) (c := Coarse e) hcoarse]
    change
      ((μ.map fun rv => (Coarse (Evar rv), φ (Xvar rv))).condFst (Coarse e)) =
        ((μ.map fun rv => (Coarse (Evar rv), Avar rv)).condFst (Coarse e))
    exact
      FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := μ)
        (Cvar := fun rv => Coarse (Evar rv))
        (Zvar := fun rv => φ (Xvar rv))
        (Zvar' := Avar)
        (c := Coarse e)
        hcoarse'
        (by
          intro rv _hrv
          exact G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv)
  calc
    (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map
        (fun x => (e, G.edgeRaoARMinusOfFullPublic S i x))
        =
      ((FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map φ).map
        (fun ζ => (e, ζ)) := by
          rw [FDist.map_map]
    _ =
      (FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e)).map fun ζ =>
        (e, ζ) := by
          rw [hmap]

/-- Endpoint-coarse ideal target-edge kernels over full-public fibers project to the
mask-retaining `(E_i, A, R_{-i})` endpoint-coarse ideal joint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_coarseTargetCondFst_map_arMinus_eq
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C] [DecidableEq C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Avar : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoARMinusVar n σ S i
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    (FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)).bind
        (fun x => (J.condFst x).map fun e => (e, G.edgeRaoARMinusOfFullPublic S i x)) =
      (μ.map Evar).bind
        (fun e =>
          (FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e)).map fun ζ =>
            (e, ζ)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Avar : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  let ψ : (EdgeRaoFullR G n × (Fin n → Option A)) × E →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun y => (y.2, G.edgeRaoARMinusOfFullPublic S i y.1)
  have hpack :
      post.bind (fun x => (J.condFst x).map fun e => (x, e)) = J := by
    simpa [post, μ, Evar, Xvar, J] using
      G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_coarseTargetCondFst_eq
        (C := C) n σ S τ hH i Coarse
  calc
    post.bind
        (fun x => (J.condFst x).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i x))
        =
      (post.bind (fun x => (J.condFst x).map fun e => (x, e))).map ψ := by
        symm
        dsimp [ψ]
        rw [FDist.map_bind]
        congr
        funext x
        rw [FDist.map_map]
    _ = J.map ψ := by
        rw [hpack]
    _ =
      (μ.map Evar).bind
        (fun e =>
          (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)) := by
        dsimp [J, ψ]
        rw [FDist.map_bind]
        congr
        funext e
        rw [FDist.map_map]
    _ =
      (μ.map Evar).bind
        (fun e =>
          (FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e)).map fun ζ =>
            (e, ζ)) := by
        exact G.edgeRaoFullAliceHeavy_bind_coarseFullPublic_map_arMinus_eq
          (C := C) n σ S τ hH i Coarse

/-- The mask-retaining endpoint comparison for `(A, R_{-i})` is a deterministic projection of the
full-public target-edge comparison.

This data-processing step turns the full-public fixed-event tensorization problem into Rao's
Claim-30 `R_{-i}` TV statement. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_arMinusCondFiberTv_le_target_coarseTarget_tv
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C] [DecidableEq C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Avar : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoARMinusVar n σ S i
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    FDist.condFiberTv μ Evar Coarse Avar ≤
      FDist.tv (μ.map fun rv => (Xvar rv, Evar rv)) J := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Avar : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let P : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    μ.map fun rv => (Xvar rv, Evar rv)
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  let ψ : (EdgeRaoFullR G n × (Fin n → Option A)) × E →
      E × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun y => (y.2, G.edgeRaoARMinusOfFullPublic S i y.1)
  let Q : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Avar (Coarse e)).map fun ζ => (e, ζ)
  have hPmap :
      P.map ψ = μ.map fun rv => (Evar rv, Avar rv) := by
    calc
      P.map ψ = μ.map (fun rv => ψ (Xvar rv, Evar rv)) := by
        dsimp [P]
        rw [FDist.map_map]
      _ = μ.map fun rv => (Evar rv, Avar rv) := by
        apply FDist.ext
        intro z
        rw [FDist.map_apply, FDist.map_apply]
        apply FDist.probNNReal_congr
        intro rv
        dsimp [ψ, Xvar, Evar, Avar]
        rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i rv]
  have hJmap_left :
      J.map ψ =
        (μ.map Evar).bind
          (fun e =>
            (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x =>
              (e, G.edgeRaoARMinusOfFullPublic S i x)) := by
    dsimp [J, ψ]
    rw [FDist.map_bind]
    congr
    funext e
    rw [FDist.map_map]
  have hJmap : J.map ψ = Q := by
    rw [hJmap_left]
    dsimp [Q, μ, Evar, Xvar, Avar]
    exact G.edgeRaoFullAliceHeavy_bind_coarseFullPublic_map_arMinus_eq
      (C := C) n σ S τ hH i Coarse
  have hcond :
      FDist.condFiberTv μ Evar Coarse Avar =
        FDist.tv (μ.map fun rv => (Evar rv, Avar rv)) Q := by
    dsimp [Q]
    exact FDist.condFiberTv_eq_tv_joint_bind_coarse μ Evar Coarse Avar
  calc
    FDist.condFiberTv μ Evar Coarse Avar =
        FDist.tv (P.map ψ) (J.map ψ) := by
          rw [hcond, hPmap, hJmap]
    _ ≤ FDist.tv P J := by
          exact FDist.tv_map_le P J ψ

/-- Full-public fiber version of the previous data-processing step: the mask-retaining
`R_{-i}` endpoint TV is bounded by the `(R,A)`-fiber average of the target-edge posterior
comparison. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_arMinusCondFiberTv_le_publicFiber_target_fiberTv
    (G : EdgeProjectionGame X Y A B E)
    {C : Type*} [Fintype C] [DecidableEq C]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n)
    (Coarse : E → C) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Avar : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      G.edgeRaoARMinusVar n σ S i
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
      (μ.map Evar).bind fun e =>
        (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
    FDist.condFiberTv μ Evar Coarse Avar ≤
      FDist.fiberTv post
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let Avar : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  let J : FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) :=
    (μ.map Evar).bind fun e =>
      (FDist.condLawGivenCoarse μ Evar Coarse Xvar (Coarse e)).map fun x => (x, e)
  have hproj :=
    G.edgeRaoFullAliceHeavy_arMinusCondFiberTv_le_target_coarseTarget_tv
      (C := C) n σ S τ hH i Coarse
  have hfiber :=
    G.edgeRaoFullAliceHeavy_target_coarseTarget_tv_eq_publicFiber_fiberTv
      (C := C) n σ S τ hH i Coarse
  calc
    FDist.condFiberTv μ Evar Coarse Avar ≤
        FDist.tv (μ.map fun rv => (Xvar rv, Evar rv)) J := by
          simpa [μ, Evar, Xvar, Avar, J] using hproj
    _ =
      FDist.fiberTv
        (FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv))
          (by
            rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
            exact hH))
        (fun x => FDist.condLawGiven μ Xvar Evar x)
        (fun x => J.condFst x) := by
          simpa [μ, Evar, Xvar, J] using hfiber

omit [DecidableEq A] in
/-- On a positive target-edge fiber, adjoining the reconstructed full public value to the
mask-retaining `(A, R_{-i})` law gives the same conditional law as adjoining the full public
value on the conditioned source.

This deterministic identity connects the Claim 30 variable `(A, R_{-i})` to the full-public
factorization used in Rao's product-completion step. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_map_fullROfTargetAndR_eq_condLawGiven_edge_fullPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0) :
    (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).map
        (fun ζ => (ζ, G.edgeRaoFullROfTargetAndR S i e ζ.2)) =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (edgeRaoTargetEdge (E := E) i)
        (fun rv =>
          (G.edgeRaoARMinusVar n σ S i rv,
            G.edgeRaoFullR n S rv.1 rv.2))
        e := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) := G.edgeRaoARMinusNonempty n
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) → E :=
    edgeRaoTargetEdge (E := E) i
  let Base : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusVar n σ S i
  have heFine : (μ.map Fine).p e ≠ 0 := by
    dsimp [μ, Fine]
    rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
    exact he
  rw [G.edgeRaoARMinusTrueReferenceLaw_eq_condLawGiven_edge_of_pos n σ S hS i e he]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ)
    (Fine := Fine)
    (Zvar := Base)
    (g := fun ζ => (ζ, G.edgeRaoFullROfTargetAndR S i e ζ.2))
    (f := e)
    heFine]
  unfold FDist.condLawGiven
  exact
    FDist.condFst_congr_on_fiber_of_marginal_ne_zero
      (μ := μ)
      (Cvar := Fine)
      (Zvar := fun rv => (Base rv, G.edgeRaoFullROfTargetAndR S i e (Base rv).2))
      (Zvar' := fun rv => (Base rv, G.edgeRaoFullR n S rv.1 rv.2))
      e
      heFine
      (by
        intro rv hrv
        apply Prod.ext
        · rfl
        · dsimp
          rw [G.edgeRaoFullR_eq_fullROfTargetAndR S i rv]
          simp [Base, edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
            edgeRaoSample, Fine, hrv])

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The global `(target edge, R_{-i})` public value is exactly equivalent, on source points, to
its coordinatewise recoding. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoordPublic_eq_public_iff
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : E × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (fun j => G.edgeRaoEdgeCoordPublic S i j (rv.1 j, rv.2 j)) =
        G.edgeRaoEdgeCoordPublicOfPublic i c ↔
      G.edgeRaoEdgePublicVar n S i rv = c := by
  constructor
  · intro h
    have htarget : rv.1 i = c.1 := by
      have hi := congrArg EdgeRaoEdgeCoordPublic.targetEdge (congrFun h i)
      simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic] at hi
      exact hi
    refine Prod.ext ?_ ?_
    · simpa [edgeRaoEdgePublicVar, edgeRaoTargetEdge] using htarget
    · apply G.edgeRaoR_ext_apply
      · intro j
        exact congrArg EdgeRaoEdgeCoordPublic.mask (congrFun h j)
      · intro j
        exact congrArg EdgeRaoEdgeCoordPublic.edge (congrFun h j)
      · intro j
        exact congrArg EdgeRaoEdgeCoordPublic.side (congrFun h j)
  · intro h
    subst c
    funext j
    by_cases hji : j = i
    · subst j
      simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic,
        edgeRaoEdgePublicVar, edgeRaoR, edgeRaoTargetEdge]
    · by_cases hjS : j ∈ S
      · simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic,
          edgeRaoEdgePublicVar, edgeRaoR, hji, hjS]
      · by_cases hv : rv.2 j
        · simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic,
            edgeRaoEdgePublicVar, edgeRaoR, hji, hjS, hv]
        · simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic,
            edgeRaoEdgePublicVar, edgeRaoR, hji, hjS, hv]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Coordinatewise recoding of full public Rao data. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullCoordPublicOfPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ}
    (r : EdgeRaoFullR G n) (j : Fin n) : EdgeRaoCoordPublic G where
  mask := r.mask j
  edge := r.edge j
  side := r.side j
  targetLeft := none
  targetRight := none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Full-public coordinate variable for the iid `(edge, mask)` source. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullCoordPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (ev : E × Bool) : EdgeRaoCoordPublic G where
  mask := ev.2
  edge := if j ∈ S then some ev.1 else none
  side :=
    if j ∈ S then none
    else if ev.2 then some (Sum.inl (G.left ev.1))
    else some (Sum.inr (G.right ev.1))
  targetLeft := none
  targetRight := none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The full public value is exactly equivalent, on source points, to its coordinatewise
recoding. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullCoordPublic_eq_public_iff
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (fun j => G.edgeRaoFullCoordPublic S j (rv.1 j, rv.2 j)) =
        G.edgeRaoFullCoordPublicOfPublic r ↔
      G.edgeRaoFullR n S rv.1 rv.2 = r := by
  constructor
  · intro h
    exact
      G.edgeRaoFullR_ext_apply
        (fun j => congrArg EdgeRaoCoordPublic.mask (congrFun h j))
        (fun j => congrArg EdgeRaoCoordPublic.edge (congrFun h j))
        (fun j => congrArg EdgeRaoCoordPublic.side (congrFun h j))
  · intro h
    subst r
    funext j
    simp [edgeRaoFullCoordPublic, edgeRaoFullCoordPublicOfPublic, edgeRaoFullR]

omit [DecidableEq A] in
/-- One-coordinate endpoint fiber factorization for the `(target edge, R_{-i})` public variable. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoord_endpoint_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    [Nonempty X] [Nonempty Y]
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : EdgeRaoEdgeCoordPublic G)
    (hc :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoEdgeCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoEdgeCoordPublic S i j ev, (G.left ev.1, G.right ev.1))).condFst c) =
      ((((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoEdgeCoordPublic S i j ev, G.left ev.1)).condFst c).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoEdgeCoordPublic S i j ev, G.right ev.1)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoEdgeCoordPublic S i j)
      (Avar := fun ev : E × Bool => G.left ev.1)
      (Bvar := fun ev : E × Bool => G.right ev.1)
      c hc (match c.edge with | some e => G.left e | none => Classical.choice inferInstance) ?_
    intro ev hev
    have hedge := congrArg EdgeRaoEdgeCoordPublic.edge hev
    simp [edgeRaoEdgeCoordPublic, hjS] at hedge
    cases hce : c.edge with
    | none => simp [hce] at hedge
    | some e =>
        simp [hce] at hedge
        simp [hedge]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoEdgeCoordPublic S i j)
        (Avar := fun ev : E × Bool => G.left ev.1)
        (Bvar := fun ev : E × Bool => G.right ev.1)
        c hc
        (match c.targetEdge with
          | some e => G.left e
          | none => Classical.choice inferInstance) ?_
      intro ev hev
      have htarget := congrArg EdgeRaoEdgeCoordPublic.targetEdge hev
      simp [edgeRaoEdgeCoordPublic, hji] at htarget
      cases hce : c.targetEdge with
      | none => simp [hce] at htarget
      | some e =>
          simp [hce] at htarget
          simp [htarget]
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoEdgeCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoEdgeCoordPublic.mask hev
        have hside := congrArg EdgeRaoEdgeCoordPublic.side hev
        simp [edgeRaoEdgeCoordPublic, hjS, hji] at hmask_ev hside
        have hevtrue : ev.2 = true := hmask_ev.trans hmask
        simp [hevtrue] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x =>
                simp [hcs] at hside
                exact hside
            | inr y =>
                simp [hcs] at hside
      · refine FDist.condFst_pair_eq_prod_of_right_determined
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoEdgeCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoEdgeCoordPublic.mask hev
        have hside := congrArg EdgeRaoEdgeCoordPublic.side hev
        simp [edgeRaoEdgeCoordPublic, hjS, hji] at hmask_ev hside
        have hcfalse : c.mask = false := Bool.eq_false_iff.mpr hmask
        have hevfalse : ev.2 = false := hmask_ev.trans hcfalse
        simp [hevfalse] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x => simp [hcs] at hside
            | inr y =>
                simp [hcs] at hside
                exact hside

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Recode global Alice-side public data `(X_i, R_i)` as the coordinatewise public vector used by
the iid edge/mask disintegration lemma. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftCoordPublicOfPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n)
    (c : X × EdgeRaoR G n) (j : Fin n) : EdgeRaoCoordPublic G where
  mask := c.2.mask j
  edge := c.2.edge j
  side := c.2.side j
  targetLeft := if j = i then some c.1 else none
  targetRight := none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Recode global Bob-side public data `(Y_i, R_i)` as the coordinatewise public vector used by
the iid edge/mask disintegration lemma. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightCoordPublicOfPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (i : Fin n)
    (c : Y × EdgeRaoR G n) (j : Fin n) : EdgeRaoCoordPublic G where
  mask := c.2.mask j
  edge := c.2.edge j
  side := c.2.side j
  targetLeft := none
  targetRight := if j = i then some c.1 else none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The global Alice-side public value is exactly equivalent, on source points, to its
coordinatewise recoding. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCoordPublic_eq_public_iff
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : X × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (fun j => G.edgeRaoLeftCoordPublic S i j (rv.1 j, rv.2 j)) =
        G.edgeRaoLeftCoordPublicOfPublic i c ↔
      G.edgeRaoLeftPublicVar n S i rv = c := by
  simp [edgeRaoLeftCoordPublic, edgeRaoLeftCoordPublicOfPublic, edgeRaoLeftPublicVar,
    edgeRaoR, edgeRaoTargetLeft, edgeRaoTargetEdge, Prod.ext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := (h i).2.2.2
      simp at hi
      exact hi
    · exact
        G.edgeRaoR_ext_apply
          (fun j => (h j).1)
          (fun j => (h j).2.1)
          (fun j => (h j).2.2.1)
  · intro h j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (congrArg EdgeRaoR.mask h.2) j
    · exact congrFun (congrArg EdgeRaoR.edge h.2) j
    · exact congrFun (congrArg EdgeRaoR.side h.2) j
    · by_cases hji : j = i
      · subst j
        simp [h.1]
      · simp [hji]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The global Bob-side public value is exactly equivalent, on source points, to its
coordinatewise recoding. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCoordPublic_eq_public_iff
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : Y × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (fun j => G.edgeRaoRightCoordPublic S i j (rv.1 j, rv.2 j)) =
        G.edgeRaoRightCoordPublicOfPublic i c ↔
      G.edgeRaoRightPublicVar n S i rv = c := by
  simp [edgeRaoRightCoordPublic, edgeRaoRightCoordPublicOfPublic, edgeRaoRightPublicVar,
    edgeRaoR, edgeRaoTargetRight, edgeRaoTargetEdge, Prod.ext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := (h i).2.2.2
      simp at hi
      exact hi
    · exact
        G.edgeRaoR_ext_apply
          (fun j => (h j).1)
          (fun j => (h j).2.1)
          (fun j => (h j).2.2.1)
  · intro h j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (congrArg EdgeRaoR.mask h.2) j
    · exact congrFun (congrArg EdgeRaoR.edge h.2) j
    · exact congrFun (congrArg EdgeRaoR.side h.2) j
    · by_cases hji : j = i
      · subst j
        simp [h.1]
      · simp [hji]

omit [DecidableEq A] in
/-- At one coordinate, replacing the full target edge public datum by Alice's target endpoint does
not change the conditional law of Alice's endpoint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoord_left_condFst_eq_leftCoord_left_condFst
    (G : EdgeProjectionGame X Y A B E)
    [Nonempty X]
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (e : E) (r : EdgeRaoR G n)
    (hedge :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoEdgeCoordPublic S i j)).p
        (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j) ≠ 0))
    (hleft :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoLeftCoordPublic S i j)).p
        (G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) j) ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoEdgeCoordPublic S i j ev, G.left ev.1)).condFst
        (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j)) =
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoLeftCoordPublic S i j ev, G.left ev.1)).condFst
          (G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) j)) := by
  classical
  by_cases hji : j = i
  · subst j
    have hedgeConst :
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoEdgeCoordPublic S i i ev, G.left ev.1)).condFst
            (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)) =
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoEdgeCoordPublic S i i ev, G.left e)).condFst
              (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoEdgeCoordPublic S i i)
        (Zvar := fun ev : E × Bool => G.left ev.1)
        (Zvar' := fun _ : E × Bool => G.left e)
        (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)
        hedge ?_
      intro ev hev
      have htarget := congrArg EdgeRaoEdgeCoordPublic.targetEdge hev
      simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic] at htarget
      exact congrArg G.left htarget
    have hleftConst :
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoLeftCoordPublic S i i ev, G.left ev.1)).condFst
            (G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) i)) =
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoLeftCoordPublic S i i ev, G.left e)).condFst
              (G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoLeftCoordPublic S i i)
        (Zvar := fun ev : E × Bool => G.left ev.1)
        (Zvar' := fun _ : E × Bool => G.left e)
        (c := G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) i)
        hleft ?_
      intro ev hev
      have htarget := congrArg EdgeRaoCoordPublic.targetLeft hev
      simp [edgeRaoLeftCoordPublic, edgeRaoLeftCoordPublicOfPublic] at htarget
      exact htarget
    rw [hedgeConst, hleftConst]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoEdgeCoordPublic S i i)
      (a0 := G.left e)
      (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)
      hedge]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoLeftCoordPublic S i i)
      (a0 := G.left e)
      (c := G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) i)
      hleft]
  · exact
      FDist.condFst_eq_of_public_event_iff
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoEdgeCoordPublic S i j)
        (Cvar' := G.edgeRaoLeftCoordPublic S i j)
        (Zvar := fun ev : E × Bool => G.left ev.1)
        (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j)
        (c' := G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r) j)
        hedge
        (by
          intro ev
          simp [edgeRaoEdgeCoordPublic, edgeRaoLeftCoordPublic,
            edgeRaoEdgeCoordPublicOfPublic, edgeRaoLeftCoordPublicOfPublic, hji])

omit [DecidableEq A] in
/-- At one coordinate, replacing the full target edge public datum by Bob's target endpoint does
not change the conditional law of Bob's endpoint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgeCoord_right_condFst_eq_rightCoord_right_condFst
    (G : EdgeProjectionGame X Y A B E)
    [Nonempty Y]
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (e : E) (r : EdgeRaoR G n)
    (hedge :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoEdgeCoordPublic S i j)).p
        (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j) ≠ 0))
    (hright :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoRightCoordPublic S i j)).p
        (G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) j) ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoEdgeCoordPublic S i j ev, G.right ev.1)).condFst
        (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j)) =
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoRightCoordPublic S i j ev, G.right ev.1)).condFst
          (G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) j)) := by
  classical
  by_cases hji : j = i
  · subst j
    have hedgeConst :
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoEdgeCoordPublic S i i ev, G.right ev.1)).condFst
            (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)) =
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoEdgeCoordPublic S i i ev, G.right e)).condFst
              (G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoEdgeCoordPublic S i i)
        (Zvar := fun ev : E × Bool => G.right ev.1)
        (Zvar' := fun _ : E × Bool => G.right e)
        (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)
        hedge ?_
      intro ev hev
      have htarget := congrArg EdgeRaoEdgeCoordPublic.targetEdge hev
      simp [edgeRaoEdgeCoordPublic, edgeRaoEdgeCoordPublicOfPublic] at htarget
      exact congrArg G.right htarget
    have hrightConst :
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoRightCoordPublic S i i ev, G.right ev.1)).condFst
            (G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) i)) =
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoRightCoordPublic S i i ev, G.right e)).condFst
              (G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoRightCoordPublic S i i)
        (Zvar := fun ev : E × Bool => G.right ev.1)
        (Zvar' := fun _ : E × Bool => G.right e)
        (c := G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) i)
        hright ?_
      intro ev hev
      have htarget := congrArg EdgeRaoCoordPublic.targetRight hev
      simp [edgeRaoRightCoordPublic, edgeRaoRightCoordPublicOfPublic] at htarget
      exact htarget
    rw [hedgeConst, hrightConst]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoEdgeCoordPublic S i i)
      (a0 := G.right e)
      (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) i)
      hedge]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoRightCoordPublic S i i)
      (a0 := G.right e)
      (c := G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) i)
      hright]
  · exact
      FDist.condFst_eq_of_public_event_iff
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoEdgeCoordPublic S i j)
        (Cvar' := G.edgeRaoRightCoordPublic S i j)
        (Zvar := fun ev : E × Bool => G.right ev.1)
        (c := G.edgeRaoEdgeCoordPublicOfPublic i (e, r) j)
        (c' := G.edgeRaoRightCoordPublicOfPublic i (G.right e, r) j)
        hedge
        (by
          intro ev
          simp [edgeRaoEdgeCoordPublic, edgeRaoRightCoordPublic,
            edgeRaoEdgeCoordPublicOfPublic, edgeRaoRightCoordPublicOfPublic, hji])

omit [DecidableEq A] in
/-- One-coordinate full-public endpoint fiber factorization. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullCoord_endpoint_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    [Nonempty X] [Nonempty Y]
    {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (c : EdgeRaoCoordPublic G)
    (hc :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoFullCoordPublic S j)).p c ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S j ev, (G.left ev.1, G.right ev.1))).condFst c) =
      ((((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, G.left ev.1)).condFst c).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S j ev, G.right ev.1)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoFullCoordPublic S j)
      (Avar := fun ev : E × Bool => G.left ev.1)
      (Bvar := fun ev : E × Bool => G.right ev.1)
      c hc (match c.edge with | some e => G.left e | none => Classical.choice inferInstance) ?_
    intro ev hev
    have hedge := congrArg EdgeRaoCoordPublic.edge hev
    simp [edgeRaoFullCoordPublic, hjS] at hedge
    cases hce : c.edge with
    | none => simp [hce] at hedge
    | some e =>
        simp [hce] at hedge
        simp [hedge]
  · by_cases hmask : c.mask = true
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoFullCoordPublic S j)
        (Avar := fun ev : E × Bool => G.left ev.1)
        (Bvar := fun ev : E × Bool => G.right ev.1)
        c hc
        (match c.side with
          | some (Sum.inl x) => x
          | _ => Classical.choice inferInstance) ?_
      intro ev hev
      have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
      have hside := congrArg EdgeRaoCoordPublic.side hev
      simp [edgeRaoFullCoordPublic, hjS] at hmask_ev hside
      have hevtrue : ev.2 = true := hmask_ev.trans hmask
      simp [hevtrue] at hside
      cases hcs : c.side with
      | none => simp [hcs] at hside
      | some s =>
          cases s with
          | inl x =>
              simp [hcs] at hside
              exact hside
          | inr y =>
              simp [hcs] at hside
    · refine FDist.condFst_pair_eq_prod_of_right_determined
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoFullCoordPublic S j)
        (Avar := fun ev : E × Bool => G.left ev.1)
        (Bvar := fun ev : E × Bool => G.right ev.1)
        c hc
        (match c.side with
          | some (Sum.inr y) => y
          | _ => Classical.choice inferInstance) ?_
      intro ev hev
      have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
      have hside := congrArg EdgeRaoCoordPublic.side hev
      simp [edgeRaoFullCoordPublic, hjS] at hmask_ev hside
      have hcfalse : c.mask = false := Bool.eq_false_iff.mpr hmask
      have hevfalse : ev.2 = false := hmask_ev.trans hcfalse
      simp [hevfalse] at hside
      cases hcs : c.side with
      | none => simp [hcs] at hside
      | some s =>
          cases s with
          | inl x => simp [hcs] at hside
          | inr y =>
              simp [hcs] at hside
              exact hside

omit [DecidableEq A] in
/-- Rao's full-public conditional product law for selected answer tuples in a fixed public
fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFull_selectedAnswers_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (hr : ((G.edgeRaoSource n).map (fun rv => G.edgeRaoFullR n S rv.1 rv.2)).p r ≠ 0) :
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2,
        (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))).condFst r) =
      ((G.edgeRaoSelectedAliceGivenFullPublic n σ S r).bind fun a =>
        (G.edgeRaoSelectedBobGivenFullPublic n σ S r).map fun b => (a, b)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoFullCoordPublic S j (z j)
  let rvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoFullCoordPublicOfPublic r
  let Avar : (Fin n → E × Bool) → Fin n → Option A :=
    fun z => edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (z j).1)
  let Bvar : (Fin n → E × Bool) → Fin n → Option B :=
    fun z => edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (z j).1)
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = r ↔ Cvec z = rvec := by
    intro z
    exact (G.edgeRaoFullCoordPublic_eq_public_iff S r (pack z)).symm
  have hrpack : ((μ.map fun z => Cglob (pack z)).p r ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hr
  have hprob :
      (μ.map Cvec).p rvec = (μ.map fun z => Cglob (pack z)).p r := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hrvec : (μ.map Cvec).p rvec ≠ 0 := by
    rw [hprob]
    exact hrpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Avar z, Bvar z))).condFst rvec) =
        (((μ.map fun z => (Cvec z, Avar z)).condFst rvec).bind fun a =>
          ((μ.map fun z => (Cvec z, Bvar z)).condFst rvec).map fun b => (a, b))) := by
    dsimp [μ, Cvec, Avar, Bvar]
    exact
      FDist.pi_condFst_private_maps_eq_prod_of_local
        (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
        (Cvar := fun j => G.edgeRaoFullCoordPublic S j)
        (Uvar := fun _ ev => G.left ev.1)
        (Vvar := fun _ ev => G.right ev.1)
        (Amap := edgeRaoSelectedAliceFromLeftViews n σ S)
        (Bmap := edgeRaoSelectedBobFromRightViews n σ S)
        (fun j cj hcj => G.edgeRaoFullCoord_endpoint_condIndep_givenPublic S j cj hcj)
        rvec hrvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Avar z, Bvar z)) r rvec hrpack hiff
  have hA :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Avar) r rvec hrpack hiff
  have hB :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Bvar) r rvec hrpack hiff
  unfold edgeRaoSelectedAliceGivenFullPublic edgeRaoSelectedBobGivenFullPublic
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Avar z, Bvar z))).condFst r) =
    (((μ.map fun z => (Cglob (pack z), Avar z)).condFst r).bind fun a =>
      ((μ.map fun z => (Cglob (pack z), Bvar z)).condFst r).map fun b => (a, b)))
  rw [hjoint, hA, hB]
  exact hvec

omit [DecidableEq A] in
/-- Full-public mixture product law for Rao selected answer tuples. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFull_selectedAnswers_productLaw_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    (G.edgeRaoSource n).map (fun rv =>
        (G.edgeRaoFullR n S rv.1 rv.2,
          (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))) =
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).bind fun r =>
        (G.edgeRaoSelectedAliceGivenFullPublic n σ S r).bind fun a =>
          (G.edgeRaoSelectedBobGivenFullPublic n σ S r).map fun b => (r, (a, b)) := by
  classical
  exact
    FDist.public_pair_productLaw_of_condFst_eq_prod_of_pos
      (μ := G.edgeRaoSource n)
      (Cvar := fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (Avar := G.edgeRaoSelectedAlice n σ S)
      (Bvar := G.edgeRaoSelectedBob n σ S)
      (G.edgeRaoFull_selectedAnswers_condIndep_givenPublic n σ S)

omit [DecidableEq A] in
/-- Rao's full-public conditional product law for the full endpoint-view vectors in a fixed
public fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFull_views_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (hr : ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst r) =
      ((((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).left rv.1)).condFst r).bind
        fun xs =>
          (((G.edgeRaoSource n).map fun rv =>
            (G.edgeRaoFullR n S rv.1 rv.2,
              (G.parallelRepeat n).right rv.1)).condFst r).map
            fun ys => (xs, ys)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoFullCoordPublic S j (z j)
  let rvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoFullCoordPublicOfPublic r
  let Uvar : (Fin n → E × Bool) → Fin n → X := fun z j => G.left (z j).1
  let Vvar : (Fin n → E × Bool) → Fin n → Y := fun z j => G.right (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = r ↔ Cvec z = rvec := by
    intro z
    exact (G.edgeRaoFullCoordPublic_eq_public_iff S r (pack z)).symm
  have hrpack : ((μ.map fun z => Cglob (pack z)).p r ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hr
  have hprob :
      (μ.map Cvec).p rvec = (μ.map fun z => Cglob (pack z)).p r := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hrvec : (μ.map Cvec).p rvec ≠ 0 := by
    rw [hprob]
    exact hrpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst rvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst rvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst rvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact
      FDist.pi_condFst_private_maps_eq_prod_of_local
        (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
        (Cvar := fun j => G.edgeRaoFullCoordPublic S j)
        (Uvar := fun _ ev => G.left ev.1)
        (Vvar := fun _ ev => G.right ev.1)
        (Amap := id)
        (Bmap := id)
        (fun j cj hcj => G.edgeRaoFullCoord_endpoint_condIndep_givenPublic S j cj hcj)
        rvec hrvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) r rvec hrpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) r rvec hrpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) r rvec hrpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst r) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst r).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst r).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [DecidableEq A] in
/-- Rao's full-public fiber law for the hidden edge vector is a coordinatewise product.

This is the product source underneath the fixed-event small-support theorem: after fixing the
full public transcript `R`, each hidden coordinate edge is distributed according to its
one-coordinate public fiber, independently across coordinates. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFull_edges_condFst_eq_pi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (hr : ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r) =
      FDist.pi (fun j : Fin n =>
        ((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic r j)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoFullCoordPublic S j (z j)
  let rvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoFullCoordPublicOfPublic r
  let Evec : (Fin n → E × Bool) → Fin n → E := fun z j => (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = r ↔ Cvec z = rvec := by
    intro z
    exact (G.edgeRaoFullCoordPublic_eq_public_iff S r (pack z)).symm
  have hrpack : ((μ.map fun z => Cglob (pack z)).p r ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hr
  have hprob :
      (μ.map Cvec).p rvec = (μ.map fun z => Cglob (pack z)).p r := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hrvec : (μ.map Cvec).p rvec ≠ 0 := by
    rw [hprob]
    exact hrpack
  have hedges :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Evec) r rvec hrpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), Evec z)).condFst r) =
    FDist.pi (fun j : Fin n =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic r j)))
  rw [hedges]
  apply FDist.ext
  intro es
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
    (Cvar := fun j => G.edgeRaoFullCoordPublic S j)
    (Zvar := fun _ ev => ev.1)
    rvec hrvec es]
  rw [FDist.pi_apply]

/-- The fixed Alice-heavy public-answer event has positive mass under the coordinatewise product
fiber determined by a positive full-public `(R,A)` atom. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_fullPublic_pi_event_ne_zero
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let κ : Fin n → FDist E := fun j =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic r j)
    let Eevent : (Fin n → E) → Prop :=
      fun es =>
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
          G.rawWinsOn n σ S es
    letI : DecidablePred Eevent := Classical.decPred _
    (FDist.pi κ).probNNReal Eevent ≠ 0 := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let κ : Fin n → FDist E := fun j =>
    ((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic r j)
  let Eevent : (Fin n → E) → Prop :=
    fun es =>
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
        G.rawWinsOn n σ S es
  let : DecidablePred Eevent := Classical.decPred _
  let base : FDist (Fin n → E) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r
  have hc : ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0 :=
    G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos n σ S τ r a ha
  have hbase :
      base = FDist.pi κ := by
    simpa [base, κ] using G.edgeRaoFull_edges_condFst_eq_pi n S r hc
  have hEbase :
      base.probNNReal Eevent ≠ 0 := by
    let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
      fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
    let Cvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
      fun rv => G.edgeRaoFullR n S rv.1 rv.2
    let Fine : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → E := fun rv => rv.1
    have hd :
        ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map Fine).p (r, a) ≠ 0 := by
      simpa [Fine] using
        G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
          n σ S τ hH r a ha
    have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
      G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
    have hiff :
        ∀ rv,
          Cvar rv = r ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (r, a) := by
      intro rv
      constructor
      · rintro ⟨hrv, hEv⟩
        rcases hEv with ⟨hA, hraw⟩
        have hA' : G.edgeRaoSelectedAlice n σ S rv = a := by
          simpa [edgeRaoSelectedAlice] using hA
        have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
          have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
            simpa [Cvar] using hrv
          rw [edgeRaoFullAliceHeavy, hrv', hA']
          exact hheavyAt
        exact ⟨⟨hraw, hheavy⟩, by
          dsimp [Fine, Cvar]
          exact Prod.ext hrv hA'⟩
      · rintro ⟨hWrv, hfine⟩
        have hrv : Cvar rv = r := (Prod.ext_iff.mp hfine).1
        have hA' : G.edgeRaoSelectedAlice n σ S rv = a := (Prod.ext_iff.mp hfine).2
        exact ⟨hrv, by
          dsimp [Eevent, Zvar]
          exact ⟨by simpa [edgeRaoSelectedAlice] using hA', hWrv.1⟩⟩
    dsimp [base]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
        (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
          (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
          hH
          (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
          hiff
  simpa [hbase, Eevent, κ] using hEbase

/-- The product-fiber fixed event probability is exactly Rao's full-public Alice-heavy
public-answer fiber mass. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_fullPublic_pi_event_prob_eq_publicEventFiberMass
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let κ : Fin n → FDist E := fun j =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic r j)
    let Eevent : (Fin n → E) → Prop :=
      fun es =>
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
          G.rawWinsOn n σ S es
    letI : DecidablePred Eevent := Classical.decPred _
    (FDist.pi κ).prob Eevent =
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a : ℝ) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let κ : Fin n → FDist E := fun j =>
    ((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic r j)
  let Eevent : (Fin n → E) → Prop :=
    fun es =>
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
        G.rawWinsOn n σ S es
  let : DecidablePred Eevent := Classical.decPred _
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
  let base : FDist (Fin n → E) :=
    ((G.edgeRaoSource n).map fun rv => (Rvar rv, rv.1)).condFst r
  have hc : ((G.edgeRaoSource n).map Rvar).p r ≠ 0 := by
    simpa [Rvar] using
      G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos n σ S τ r a ha
  have hbase :
      base = FDist.pi κ := by
    simpa [base, Rvar, κ] using G.edgeRaoFull_edges_condFst_eq_pi n S r (by
      simpa [Rvar] using hc)
  have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
    G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
  have hiff :
      ∀ rv,
        Rvar rv = r ∧ Eevent rv.1 ↔ Rvar rv = r ∧ Avar rv = a ∧ W rv := by
    intro rv
    constructor
    · rintro ⟨hrv, hEv⟩
      rcases hEv with ⟨hA, hraw⟩
      have hA' : Avar rv = a := by
        simpa [Avar, edgeRaoSelectedAlice] using hA
      have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
        have hAeq : G.edgeRaoSelectedAlice n σ S rv = a := by
          simpa [Avar] using hA'
        have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
          simpa [Rvar] using hrv
        rw [edgeRaoFullAliceHeavy, hrv', hAeq]
        exact hheavyAt
      exact ⟨hrv, hA', hraw, hheavy⟩
    · rintro ⟨hrv, hA', hraw, _hheavy⟩
      exact ⟨hrv, by
        dsimp [Eevent]
        exact ⟨by simpa [Avar, edgeRaoSelectedAlice] using hA', hraw⟩⟩
  have hbase_prob :
      base.probNNReal Eevent =
        FDist.publicEventFiberMass
          (G.edgeRaoSource n) Rvar Avar W r a := by
    dsimp [base]
    have hjointc :
        (((G.edgeRaoSource n).map fun rv => (Rvar rv, rv.1)).map Prod.fst).p r ≠ 0 := by
      simpa [FDist.map_map, Rvar] using hc
    rw [FDist.condFst_probNNReal_eq_of_marginal_ne_zero
      (((G.edgeRaoSource n).map fun rv => (Rvar rv, rv.1))) r Eevent hjointc]
    have hnum :
        ((G.edgeRaoSource n).map fun rv => (Rvar rv, rv.1)).probNNReal
            (fun z : EdgeRaoFullR G n × (Fin n → E) => z.1 = r ∧ Eevent z.2) =
          (G.edgeRaoSource n).probNNReal (fun rv => Rvar rv = r ∧ Avar rv = a ∧ W rv) := by
      rw [FDist.probNNReal_map_preimage]
      exact (G.edgeRaoSource n).probNNReal_congr hiff
    rw [hnum]
    have hweighted :=
      FDist.publicEventFiberMass_weighted_eq_probNNReal
        (G.edgeRaoSource n) Rvar Avar W r a
    rw [← hweighted]
    have hden :
        (((G.edgeRaoSource n).map fun rv => (Rvar rv, rv.1)).map Prod.fst).p r =
          ((G.edgeRaoSource n).map Rvar).p r := by
      simp [FDist.map_map]
    rw [hden]
    field_simp [hc]
  change (FDist.pi κ).prob Eevent =
    (FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W r a : ℝ)
  rw [← hbase]
  simpa [FDist.prob] using congrArg (fun x : NNReal => (x : ℝ)) hbase_prob

/-- Positive full-public Alice-heavy `(R,A)` fibers are conditioned coordinatewise products of
hidden edge vectors.

This is the product-measure form of the local fixed-event law.  The next tensorization step can
take coordinate marginals of this identity and compare them to the unconditioned coordinate
kernels. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edges_eq_pi_cond
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let κ : Fin n → FDist E := fun j =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic r j)
    let Eevent : (Fin n → E) → Prop :=
      fun es =>
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
          G.rawWinsOn n σ S es
    letI : DecidablePred Eevent := Classical.decPred _
    let hE : (FDist.pi κ).probNNReal Eevent ≠ 0 := by
      let base : FDist (Fin n → E) :=
        ((G.edgeRaoSource n).map fun rv =>
          (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r
      have hc : ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0 :=
        G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos n σ S τ r a ha
      have hbase :
          base = FDist.pi κ := by
        simpa [base, κ] using G.edgeRaoFull_edges_condFst_eq_pi n S r hc
      have hEbase :
          base.probNNReal Eevent ≠ 0 := by
        let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
          fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
        let Cvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
          fun rv => G.edgeRaoFullR n S rv.1 rv.2
        let Fine : ((Fin n → E) × (Fin n → Bool)) →
            EdgeRaoFullR G n × (Fin n → Option A) :=
          fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
        let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → E := fun rv => rv.1
        have hd :
            ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map Fine).p (r, a) ≠ 0 := by
          simpa [Fine] using
            G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
              n σ S τ hH r a ha
        have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
          G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
        have hiff :
            ∀ rv,
              Cvar rv = r ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (r, a) := by
          intro rv
          constructor
          · rintro ⟨hrv, hEv⟩
            rcases hEv with ⟨hA, hraw⟩
            have hA' : G.edgeRaoSelectedAlice n σ S rv = a := by
              simpa [edgeRaoSelectedAlice] using hA
            have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
              have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
                simpa [Cvar] using hrv
              rw [edgeRaoFullAliceHeavy, hrv', hA']
              exact hheavyAt
            exact ⟨⟨hraw, hheavy⟩, by
              dsimp [Fine, Cvar]
              exact Prod.ext hrv hA'⟩
          · rintro ⟨hWrv, hfine⟩
            have hrv : Cvar rv = r := (Prod.ext_iff.mp hfine).1
            have hA' : G.edgeRaoSelectedAlice n σ S rv = a := (Prod.ext_iff.mp hfine).2
            exact ⟨hrv, by
              dsimp [Eevent, Zvar]
              exact ⟨by simpa [edgeRaoSelectedAlice] using hA', hWrv.1⟩⟩
        dsimp [base]
        exact
          FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
            (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
            (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
            hH
            (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
            hiff
      simpa [hbase] using hEbase
    FDist.condLawGiven
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv))
        (fun rv => rv.1)
        (r, a) =
      (FDist.pi κ).cond Eevent hE := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let κ : Fin n → FDist E := fun j =>
    ((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic r j)
  let Eevent : (Fin n → E) → Prop :=
    fun es =>
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
        G.rawWinsOn n σ S es
  let : DecidablePred Eevent := Classical.decPred _
  let base : FDist (Fin n → E) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoFullR n S rv.1 rv.2, rv.1)).condFst r
  have hc : ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2).p r ≠ 0 :=
    G.edgeRaoFullAlice_publicEventFiberMass_pos_to_fullPublic_pos n σ S τ r a ha
  have hbase :
      base = FDist.pi κ := by
    simpa [base, κ] using G.edgeRaoFull_edges_condFst_eq_pi n S r hc
  have hEbase :
      base.probNNReal Eevent ≠ 0 := by
    let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
      fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
    let Cvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
      fun rv => G.edgeRaoFullR n S rv.1 rv.2
    let Fine : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let Zvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → E := fun rv => rv.1
    have hd : ((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map Fine).p (r, a) ≠ 0 := by
      simpa [Fine] using
        G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
          n σ S τ hH r a ha
    have hheavyAt : G.edgeRaoFullAliceHeavyAt n σ S τ r a :=
      G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt n σ S τ r a ha
    have hiff :
        ∀ rv,
          Cvar rv = r ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (r, a) := by
      intro rv
      constructor
      · rintro ⟨hrv, hEv⟩
        rcases hEv with ⟨hA, hraw⟩
        have hA' : G.edgeRaoSelectedAlice n σ S rv = a := by
          simpa [edgeRaoSelectedAlice] using hA
        have hheavy : G.edgeRaoFullAliceHeavy n σ S τ rv := by
          have hrv' : G.edgeRaoFullR n S rv.1 rv.2 = r := by
            simpa [Cvar] using hrv
          rw [edgeRaoFullAliceHeavy, hrv', hA']
          exact hheavyAt
        exact ⟨⟨hraw, hheavy⟩, by
          dsimp [Fine, Cvar]
          exact Prod.ext hrv hA'⟩
      · rintro ⟨hWrv, hfine⟩
        have hrv : Cvar rv = r := (Prod.ext_iff.mp hfine).1
        have hA' : G.edgeRaoSelectedAlice n σ S rv = a := (Prod.ext_iff.mp hfine).2
        exact ⟨hrv, by
          dsimp [Eevent, Zvar]
          exact ⟨by simpa [edgeRaoSelectedAlice] using hA', hWrv.1⟩⟩
    dsimp [base]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
        (μ := G.edgeRaoSource n) (W := W) (Cvar := Cvar) (Fine := Fine)
        (Zvar := Zvar) (c := r) (d := (r, a)) (E := Eevent)
        hH
        (by simpa [W, Fine, edgeRaoFullAliceHeavyConditionedSource] using hd)
        hiff
  have hcond :=
    G.edgeRaoFullAliceHeavy_fullPublic_edges_cond_eq_condLawGiven_fullPublicSelectedAlice
      n σ S τ hH r a ha
  have hEpi : (FDist.pi κ).probNNReal Eevent ≠ 0 := by
    simpa [hbase] using hEbase
  calc
    FDist.condLawGiven
        (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
        (fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv))
        (fun rv => rv.1)
        (r, a)
        =
      base.cond Eevent hEbase := by
        simpa [base, Eevent] using hcond.symm
    _ = (FDist.pi κ).cond Eevent hEpi := by
        simp [hbase]

/-- True target-edge fibers over a positive full-public `(R,A)` atom are controlled by the
coordinatewise product tensorization bound.

This is the true-kernel half of the fixed-event AR-minus local estimate: after identifying the
hidden edge-vector law with a product conditioned on the fixed event, the outside-coordinate TV
sum is bounded with the outside cardinality, not with all `n` coordinates. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edge_tv_sum_le_pi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (ha :
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        r a ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let κ : Fin n → FDist E := fun j =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic r j)
    let Eevent : (Fin n → E) → Prop :=
      fun es =>
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
          G.rawWinsOn n σ S es
    letI : DecidablePred Eevent := Classical.decPred _
    let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    (∑ i : I,
      FDist.tv
        (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) (r, a))
        (κ i.1)) ≤
      Real.sqrt
        ((Fintype.card I : ℝ) *
          log2 ((mH r a : ℝ)⁻¹)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let κ : Fin n → FDist E := fun j =>
    ((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S j ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic r j)
  let Eevent : (Fin n → E) → Prop :=
    fun es =>
      edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) = a ∧
        G.rawWinsOn n σ S es
  let : DecidablePred Eevent := Classical.decPred _
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
  let hE : (FDist.pi κ).probNNReal Eevent ≠ 0 :=
    G.edgeRaoFullAliceHeavy_fullPublic_pi_event_ne_zero n σ S τ hH r a ha
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hxpos : (μ.map Xvar).p (r, a) ≠ 0 := by
    dsimp [μ, Xvar]
    exact
      G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
        n σ S τ hH r a ha
  have hvec :
      FDist.condLawGiven μ Xvar (fun rv => rv.1) (r, a) =
        (FDist.pi κ).cond Eevent hE := by
    simpa [μ, Xvar, κ, Eevent] using
      G.edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edges_eq_pi_cond
        n σ S τ hH r a ha
  have hpoint :
      ∀ i : I,
        FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) (r, a) =
          ((FDist.pi κ).cond Eevent hE).map fun es => es i.1 := by
    intro i
    have hmap :=
      FDist.condLawGiven_map_of_fine_pos
        (μ := μ) (Fine := Xvar) (Zvar := fun rv => rv.1)
        (g := fun es : Fin n → E => es i.1) (f := (r, a)) hxpos
    calc
      FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) (r, a)
          =
        (FDist.condLawGiven μ Xvar (fun rv => rv.1) (r, a)).map
          (fun es : Fin n → E => es i.1) := by
          rw [hmap]
          rfl
      _ = ((FDist.pi κ).cond Eevent hE).map fun es => es i.1 := by
          rw [hvec]
  have htv :=
    FDist.conditioned_piFin_product_tv_sum_bound_finset
      κ Eevent hE ((Finset.univ : Finset (Fin n)) \ S)
  calc
    (∑ i : I,
      FDist.tv
        (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) (r, a))
        (κ i.1))
        =
      ∑ i : I,
        FDist.tv (((FDist.pi κ).cond Eevent hE).map fun es => es i.1) (κ i.1) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [hpoint i]
    _ ≤
      Real.sqrt
        ((Fintype.card I : ℝ) *
          log2 (((FDist.pi κ).prob Eevent)⁻¹)) := by
        change
          (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (((FDist.pi κ).cond Eevent hE).map fun es => es i.1) (κ i.1)) ≤
            Real.sqrt
              ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
                log2 (((FDist.pi κ).prob Eevent)⁻¹))
        simpa using htv
    _ =
      Real.sqrt
        ((Fintype.card I : ℝ) *
          log2 ((mH r a : ℝ)⁻¹)) := by
        have hprob :=
          G.edgeRaoFullAliceHeavy_fullPublic_pi_event_prob_eq_publicEventFiberMass
            n σ S τ r a ha
        simpa [mH, κ, Eevent] using congrArg
          (fun p : ℝ => Real.sqrt ((Fintype.card I : ℝ) * log2 p⁻¹)) hprob

omit [DecidableEq A] in
/-- Rao's conditional product law for the full endpoint-view vectors after fixing the target edge
and `R_{-i}`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdge_views_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : E × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p c ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c) =
      ((((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c).bind
        fun xs =>
          (((G.edgeRaoSource n).map fun rv =>
            (G.edgeRaoEdgePublicVar n S i rv,
              (G.parallelRepeat n).right rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoEdgeCoordPublic G :=
    fun z j => G.edgeRaoEdgeCoordPublic S i j (z j)
  let cvec : Fin n → EdgeRaoEdgeCoordPublic G :=
    G.edgeRaoEdgeCoordPublicOfPublic i c
  let Uvar : (Fin n → E × Bool) → Fin n → X := fun z j => G.left (z j).1
  let Vvar : (Fin n → E × Bool) → Fin n → Y := fun z j => G.right (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (G.edgeRaoEdgeCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst cvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst cvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact
      FDist.pi_condFst_private_maps_eq_prod_of_local
        (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
        (Cvar := fun j => G.edgeRaoEdgeCoordPublic S i j)
        (Uvar := fun _ ev => G.left ev.1)
        (Vvar := fun _ ev => G.right ev.1)
        (Amap := id)
        (Bmap := id)
        (fun j cj hcj => G.edgeRaoEdgeCoord_endpoint_condIndep_givenPublic S i j cj hcj)
        cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) c cvec hcpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) c cvec hcpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst c).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst c).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [DecidableEq A] in
/-- The Alice-view fiber does not change when the full target edge in the public datum is
coarsened to Alice's target endpoint.  This is the exact finite version of Rao's observation
that, after fixing `X_i` and the public side information, the hidden `Y_i` is irrelevant to
`X^n`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_leftViews_condFst_eq_leftPublic_leftViews_condFst
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (r : EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, r) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, r)) =
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (G.left e, r)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let CEdgeGlob : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  let CLeftGlob : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let CEdgeVec : (Fin n → E × Bool) → Fin n → EdgeRaoEdgeCoordPublic G :=
    fun z j => G.edgeRaoEdgeCoordPublic S i j (z j)
  let CLeftVec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoLeftCoordPublic S i j (z j)
  let edgeVec : Fin n → EdgeRaoEdgeCoordPublic G :=
    G.edgeRaoEdgeCoordPublicOfPublic i (e, r)
  let leftVec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoLeftCoordPublicOfPublic i (G.left e, r)
  let Uvar : (Fin n → E × Bool) → Fin n → X := fun z j => G.left (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hEdgeIff : ∀ z, CEdgeGlob (pack z) = (e, r) ↔ CEdgeVec z = edgeVec := by
    intro z
    exact (G.edgeRaoEdgeCoordPublic_eq_public_iff S i (e, r) (pack z)).symm
  have hLeftIff : ∀ z, CLeftGlob (pack z) = (G.left e, r) ↔ CLeftVec z = leftVec := by
    intro z
    exact (G.edgeRaoLeftCoordPublic_eq_public_iff S i (G.left e, r) (pack z)).symm
  have hcpack : ((μ.map fun z => CEdgeGlob (pack z)).p (e, r) ≠ 0) := by
    simpa [hsource, μ, pack, CEdgeGlob, FDist.map_map] using hc
  have hEdgeProb :
      (μ.map CEdgeVec).p edgeVec ≠ 0 := by
    have hprob :
        (μ.map CEdgeVec).p edgeVec = (μ.map fun z => CEdgeGlob (pack z)).p (e, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hEdgeIff z).symm
    rw [hprob]
    exact hcpack
  have hleftPublic :
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (G.left e, r) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i))
        (fun c : E × EdgeRaoR G n => (G.left c.1, c.2))
        (a := (e, r))
        hc
    simpa [FDist.map_map, edgeRaoEdgePublicVar, edgeRaoLeftPublicVar, edgeRaoTargetLeft]
      using hmap
  have hleftpack : ((μ.map fun z => CLeftGlob (pack z)).p (G.left e, r) ≠ 0) := by
    simpa [hsource, μ, pack, CLeftGlob, FDist.map_map] using hleftPublic
  have hLeftProb :
      (μ.map CLeftVec).p leftVec ≠ 0 := by
    have hprob :
        (μ.map CLeftVec).p leftVec =
          (μ.map fun z => CLeftGlob (pack z)).p (G.left e, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hLeftIff z).symm
    rw [hprob]
    exact hleftpack
  have hEdge :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CEdgeGlob (pack z)) (Cvar' := CEdgeVec)
      (Zvar := Uvar) (c := (e, r)) (c' := edgeVec) hcpack hEdgeIff
  have hLeft :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CLeftGlob (pack z)) (Cvar' := CLeftVec)
      (Zvar := Uvar) (c := (G.left e, r)) (c' := leftVec) hleftpack hLeftIff
  apply FDist.ext
  intro xs
  rw [hsource]
  repeat rw [FDist.map_map]
  change
    (((μ.map fun z => (CEdgeGlob (pack z), Uvar z)).condFst (e, r)).p xs) =
      (((μ.map fun z => (CLeftGlob (pack z), Uvar z)).condFst (G.left e, r)).p xs)
  rw [hEdge, hLeft]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
    (Cvar := fun j => G.edgeRaoEdgeCoordPublic S i j)
    (Zvar := fun _ ev => G.left ev.1)
    edgeVec hEdgeProb xs]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
    (Cvar := fun j => G.edgeRaoLeftCoordPublic S i j)
    (Zvar := fun _ ev => G.left ev.1)
    leftVec hLeftProb xs]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  have hEdgeLocal :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoEdgeCoordPublic S i j)).p
        (edgeVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoEdgeCoordPublic S i j)
      edgeVec hEdgeProb j
  have hLeftLocal :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoLeftCoordPublic S i j)).p
        (leftVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoLeftCoordPublic S i j)
      leftVec hLeftProb j
  have hlocal :=
    G.edgeRaoEdgeCoord_left_condFst_eq_leftCoord_left_condFst
      S i j e r hEdgeLocal hLeftLocal
  exact congrArg (fun ν : FDist X => ν.p (xs j)) hlocal

/-- Conditioning the previous coarsening equality on Alice's selected answer event preserves the
same Alice-view fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_leftAnswer_cond_eq_leftPublicAnswer_cond
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0)
    (haEdge :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (haLeft :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (G.left e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, ζ.2)).cond
        (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) haEdge =
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (G.left e, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) haLeft := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let Ledge : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, ζ.2)
  let Lleft : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.left e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  have hbase : Ledge = Lleft := by
    dsimp [Ledge, Lleft]
    exact G.edgeRaoEdgePublic_leftViews_condFst_eq_leftPublic_leftViews_condFst
      n S i e ζ.2 hc
  change Ledge.cond Aevent haEdge = Lleft.cond Aevent haLeft
  apply FDist.ext
  intro xs
  by_cases hxs : Aevent xs
  · rw [FDist.cond_apply_of_mem Ledge Aevent haEdge hxs]
    rw [FDist.cond_apply_of_mem Lleft Aevent haLeft hxs]
    rw [hbase]
  · rw [FDist.cond_apply_of_not_mem Ledge Aevent haEdge hxs]
    rw [FDist.cond_apply_of_not_mem Lleft Aevent haLeft hxs]

omit [DecidableEq A] in
/-- The Bob-view fiber does not change when the full target edge in the public datum is coarsened
to Bob's target endpoint. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_rightViews_condFst_eq_rightPublic_rightViews_condFst
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (r : EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, r) ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, r)) =
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (G.right e, r)) := by
  classical
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let CEdgeGlob : ((Fin n → E) × (Fin n → Bool)) → E × EdgeRaoR G n :=
    G.edgeRaoEdgePublicVar n S i
  let CRightGlob : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let CEdgeVec : (Fin n → E × Bool) → Fin n → EdgeRaoEdgeCoordPublic G :=
    fun z j => G.edgeRaoEdgeCoordPublic S i j (z j)
  let CRightVec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoRightCoordPublic S i j (z j)
  let edgeVec : Fin n → EdgeRaoEdgeCoordPublic G :=
    G.edgeRaoEdgeCoordPublicOfPublic i (e, r)
  let rightVec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoRightCoordPublicOfPublic i (G.right e, r)
  let Vvar : (Fin n → E × Bool) → Fin n → Y := fun z j => G.right (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hEdgeIff : ∀ z, CEdgeGlob (pack z) = (e, r) ↔ CEdgeVec z = edgeVec := by
    intro z
    exact (G.edgeRaoEdgeCoordPublic_eq_public_iff S i (e, r) (pack z)).symm
  have hRightIff :
      ∀ z, CRightGlob (pack z) = (G.right e, r) ↔ CRightVec z = rightVec := by
    intro z
    exact (G.edgeRaoRightCoordPublic_eq_public_iff S i (G.right e, r) (pack z)).symm
  have hcpack : ((μ.map fun z => CEdgeGlob (pack z)).p (e, r) ≠ 0) := by
    simpa [hsource, μ, pack, CEdgeGlob, FDist.map_map] using hc
  have hEdgeProb :
      (μ.map CEdgeVec).p edgeVec ≠ 0 := by
    have hprob :
        (μ.map CEdgeVec).p edgeVec = (μ.map fun z => CEdgeGlob (pack z)).p (e, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hEdgeIff z).symm
    rw [hprob]
    exact hcpack
  have hrightPublic :
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (G.right e, r) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i))
        (fun c : E × EdgeRaoR G n => (G.right c.1, c.2))
        (a := (e, r))
        hc
    simpa [FDist.map_map, edgeRaoEdgePublicVar, edgeRaoRightPublicVar, edgeRaoTargetRight]
      using hmap
  have hrightpack : ((μ.map fun z => CRightGlob (pack z)).p (G.right e, r) ≠ 0) := by
    simpa [hsource, μ, pack, CRightGlob, FDist.map_map] using hrightPublic
  have hRightProb :
      (μ.map CRightVec).p rightVec ≠ 0 := by
    have hprob :
        (μ.map CRightVec).p rightVec =
          (μ.map fun z => CRightGlob (pack z)).p (G.right e, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hRightIff z).symm
    rw [hprob]
    exact hrightpack
  have hEdge :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CEdgeGlob (pack z)) (Cvar' := CEdgeVec)
      (Zvar := Vvar) (c := (e, r)) (c' := edgeVec) hcpack hEdgeIff
  have hRight :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CRightGlob (pack z)) (Cvar' := CRightVec)
      (Zvar := Vvar) (c := (G.right e, r)) (c' := rightVec) hrightpack hRightIff
  apply FDist.ext
  intro ys
  rw [hsource]
  repeat rw [FDist.map_map]
  change
    (((μ.map fun z => (CEdgeGlob (pack z), Vvar z)).condFst (e, r)).p ys) =
      (((μ.map fun z => (CRightGlob (pack z), Vvar z)).condFst (G.right e, r)).p ys)
  rw [hEdge, hRight]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
    (Cvar := fun j => G.edgeRaoEdgeCoordPublic S i j)
    (Zvar := fun _ ev => G.right ev.1)
    edgeVec hEdgeProb ys]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
    (Cvar := fun j => G.edgeRaoRightCoordPublic S i j)
    (Zvar := fun _ ev => G.right ev.1)
    rightVec hRightProb ys]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  have hEdgeLocal :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoEdgeCoordPublic S i j)).p
        (edgeVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoEdgeCoordPublic S i j)
      edgeVec hEdgeProb j
  have hRightLocal :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoRightCoordPublic S i j)).p
        (rightVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoRightCoordPublic S i j)
      rightVec hRightProb j
  have hlocal :=
    G.edgeRaoEdgeCoord_right_condFst_eq_rightCoord_right_condFst
      S i j e r hEdgeLocal hRightLocal
  exact congrArg (fun ν : FDist Y => ν.p (ys j)) hlocal

/-- Conditioning the Bob-view coarsening equality on the projection event preserves the same
Bob-view fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgePublic_rightProjection_cond_eq_rightPublicProjection_cond
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0)
    (hbEdge :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hbRight :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (G.right e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, ζ.2)).cond
        (fun ys =>
          ζ.1 = G.edgeRaoProjectionOnS S ζ.2
            (edgeRaoSelectedBobFromRightViews n σ S ys)) hbEdge =
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (G.right e, ζ.2)).cond
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) hbRight := by
  classical
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let Redge : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, ζ.2)
  let Rright : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.right e, ζ.2)
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hbase : Redge = Rright := by
    dsimp [Redge, Rright]
    exact G.edgeRaoEdgePublic_rightViews_condFst_eq_rightPublic_rightViews_condFst
      n S i e ζ.2 hc
  change Redge.cond Bevent hbEdge = Rright.cond Bevent hbRight
  apply FDist.ext
  intro ys
  by_cases hys : Bevent ys
  · rw [FDist.cond_apply_of_mem Redge Bevent hbEdge hys]
    rw [FDist.cond_apply_of_mem Rright Bevent hbRight hys]
    rw [hbase]
  · rw [FDist.cond_apply_of_not_mem Redge Bevent hbEdge hys]
    rw [FDist.cond_apply_of_not_mem Rright Bevent hbRight hys]

/-- The Alice-side selected-answer event in the public `(E_i, R_{-i})` fiber is positive on
positive true full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAliceAnswer_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, ζ.2)).probNNReal
        (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoEdge_views_condIndep_givenPublic n S i (e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change L.probNNReal Aevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

/-- The Bob-side projection event in the public `(E_i, R_{-i})` fiber is positive on positive
true full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicBobProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, ζ.2)).probNNReal
        (fun ys =>
          ζ.1 = G.edgeRaoProjectionOnS S ζ.2
            (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoEdge_views_condIndep_givenPublic n S i (e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change R.probNNReal Bevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The coordinatewise projection of Bob's stored answers on the selected set, using the hidden
edges stored in the full public value. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullProjectionOnS
    (G : EdgeProjectionGame X Y A B E)
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (b : Fin n → Option B) : Fin n → Option A :=
  fun j =>
    if j ∈ S then
      match r.edge j, b j with
      | some e, some bj => some (G.proj e bj)
      | _, _ => none
    else
      none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Reconstructing the full public target-side datum does not change the projection constraint
on the already conditioned coordinates. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullProjectionOnS_fullROfTargetAndR
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (e : E) (r : EdgeRaoR G n) (b : Fin n → Option B) :
    G.edgeRaoFullProjectionOnS S (G.edgeRaoFullROfTargetAndR S i e r) b =
      G.edgeRaoProjectionOnS S r b := by
  funext j
  by_cases hjS : j ∈ S
  · simp [edgeRaoFullProjectionOnS, edgeRaoProjectionOnS, edgeRaoFullROfTargetAndR, hjS]
    rfl
  · simp [edgeRaoFullProjectionOnS, edgeRaoProjectionOnS, hjS]

/-- Product-completion form after fixing the target edge, `R_{-i}`, Alice's selected answer tuple,
and the projection/win condition determined by Bob's selected tuple.

This is the fixed-fiber version of Rao's final Lemma 28 observation for the exact public value
used by Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdge_views_condIndep_givenPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : E × EdgeRaoR G n)
    (a : Fin n → Option A)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p c ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst c).probNNReal
          (fun ys =>
            a = G.edgeRaoProjectionOnS S c.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (hJ :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
              a = G.edgeRaoProjectionOnS S c.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0) →
    (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c).cond
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
            a = G.edgeRaoProjectionOnS S c.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2))
        hJ =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst c).cond
            (fun ys =>
              a = G.edgeRaoProjectionOnS S c.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  intro hJ
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst c
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoEdgePublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      a = G.edgeRaoProjectionOnS S c.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoEdge_views_condIndep_givenPublic n S i c hc
  change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) _ =
    (L.cond Aevent ha).prod (R.cond Bevent hb)
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [FDist.probNNReal_prod_event]
    exact mul_ne_zero ha hb
  have hcond :
      J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
        (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
    ext views
    by_cases hviews : Aevent views.1 ∧ Bevent views.2
    · simp [FDist.cond_apply_of_mem, hviews, hprod]
    · simp [FDist.cond_apply_of_not_mem, hviews]
  rw [hcond]
  exact FDist.cond_prod_event L R Aevent Bevent ha hb

/-- Rao's fixed target-edge `(A, R_{-i})` conditional view fiber factors once the won-set event is
rewritten as a projection condition.

This is the source-level product-completion theorem before identifying the two public-fiber
marginals with the endpoint-local completion kernels. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdge_arMinus_views_condIndep_givenPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (e : E) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (e, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (e, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
            (e, ζ.2)).cond
            (fun ys =>
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  have hbridge :=
    G.edgeRaoEdgePublic_answerProjection_cond_eq_condLawGiven_edge_arMinus
      n σ S hS i e ζ hc hJ hd
  have hprod :=
    G.edgeRaoEdge_views_condIndep_givenPublicAnswerProjection
      n σ S i (e, ζ.2) ζ.1 hc ha hb hJ
  rw [← hbridge]
  exact hprod

/-- Source-level product completion with the positivity hypotheses generated from the positive
true full-edge `(A, R_{-i})` fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdge_arMinus_views_condIndep_givenPublicAnswerProjection_of_trueReferenceLaw_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    let ha :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 :=
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAliceAnswer_pos n σ S hS i e ζ he hζ
    let hb :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 :=
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicBobProjection_pos n σ S hS i e ζ he hζ
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
            (e, ζ.2)).cond
            (fun ys =>
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let ha :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAliceAnswer_pos n σ S hS i e ζ he hζ
  let hb :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicBobProjection_pos n σ S hS i e ζ he hζ
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have hJ :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (e, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAnswerProjection_pos
      n σ S hS i e ζ he hζ
  have hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edge_arMinus_pos n σ S hS i e ζ he hζ
  change
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
            (e, ζ.2)).cond
            (fun ys =>
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb)
  exact
    G.edgeRaoEdge_arMinus_views_condIndep_givenPublicAnswerProjection
      n σ S i e ζ hc ha hb hJ hS hd

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Winning on `S` forces Alice's selected answer tuple to be the full-public projection of
Bob's selected answer tuple. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_implies_edgeRaoA_eq_fullProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) (v : Fin n → Bool)
    (hW : G.rawWinsOn n σ S es) :
    G.edgeRaoA n σ S es =
      G.edgeRaoFullProjectionOnS S (G.edgeRaoFullR n S es v) (G.edgeRaoB n σ S es) := by
  funext j
  by_cases hj : j ∈ S
  · have hcoord := hW j hj
    unfold rawCoordinateWins wins at hcoord
    simp [edgeRaoA, edgeRaoB, edgeRaoFullProjectionOnS, edgeRaoFullR, hj]
    simpa using hcoord
  · simp [edgeRaoA, edgeRaoFullProjectionOnS, hj]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Full-public version of the projection characterization of the won-set event. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_iff_edgeRaoA_eq_fullProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) (v : Fin n → Bool) :
    G.rawWinsOn n σ S es ↔
      G.edgeRaoA n σ S es =
        G.edgeRaoFullProjectionOnS S (G.edgeRaoFullR n S es v) (G.edgeRaoB n σ S es) := by
  constructor
  · exact G.rawWinsOn_implies_edgeRaoA_eq_fullProjection n σ S es v
  · intro h j hj
    have hj_eq := congrFun h j
    unfold rawCoordinateWins wins
    simp [edgeRaoA, edgeRaoB, edgeRaoFullProjectionOnS, edgeRaoFullR, hj] at hj_eq
    exact hj_eq

/-- Full-public product-completion form of Rao's final Lemma 28 step.

Once the full public value `R`, Alice's selected answer tuple `A`, and the projection/win
condition determined by `A` and Bob's selected tuple are fixed, the full Alice and Bob endpoint
views remain a product distribution.  This is the finite version of the paper's statement that,
after fixing `i, x, y, a, r_{-i}`, the remaining questions can be completed independently. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFull_views_condIndep_givenPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (r : EdgeRaoFullR G n)
    (a : Fin n → Option A)
    (hr :
      ((G.edgeRaoSource n).map
        (fun rv : (Fin n → E) × (Fin n → Bool) => G.edgeRaoFullR n S rv.1 rv.2)).p r ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).left rv.1)).condFst r).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).right rv.1)).condFst r).probNNReal
          (fun ys =>
            a = G.edgeRaoFullProjectionOnS S r
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (hJ :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoFullR n S rv.1 rv.2,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst r).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
              a = G.edgeRaoFullProjectionOnS S r
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0) →
    (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoFullR n S rv.1 rv.2,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst r).cond
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
            a = G.edgeRaoFullProjectionOnS S r
              (edgeRaoSelectedBobFromRightViews n σ S views.2))
        hJ =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).left rv.1)).condFst r).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).right rv.1)).condFst r).cond
            (fun ys =>
              a = G.edgeRaoFullProjectionOnS S r
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  intro hJ
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).left rv.1)).condFst r
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoFullR n S rv.1 rv.2, (G.parallelRepeat n).right rv.1)).condFst r
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoFullR n S rv.1 rv.2,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst r
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = a
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      a = G.edgeRaoFullProjectionOnS S r
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoFull_views_condIndep_givenPublic n S r hr
  change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) _ =
    (L.cond Aevent ha).prod (R.cond Bevent hb)
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [FDist.probNNReal_prod_event]
    exact mul_ne_zero ha hb
  have hcond :
      J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
        (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
    ext views
    by_cases hviews : Aevent views.1 ∧ Bevent views.2
    · simp [FDist.cond_apply_of_mem, hviews, hprod]
    · simp [FDist.cond_apply_of_not_mem, hviews]
  rw [hcond]
  exact FDist.cond_prod_event L R Aevent Bevent ha hb

omit [DecidableEq A] in
/-- Rao's Alice-side conditional product law for selected answer tuples in a fixed public fiber.

Given Alice-side public data `(X_i, R_i)`, the selected Alice answer tuple `A_S` and the
selected Bob answer tuple `B_S` are conditionally independent.  The proof is the coordinatewise
Rao fiber factorization: on every outside coordinate the public mask reveals exactly one endpoint,
so Alice's unrevealed coordinates and Bob's unrevealed coordinates are drawn from disjoint
coordinate factors. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_selectedAnswers_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : X × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p c ≠ 0) :
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))).condFst c) =
      ((G.edgeRaoSelectedAliceGivenLeftPublic n σ S i c).bind fun a =>
        (G.edgeRaoSelectedBobGivenLeftPublic n σ S i c).map fun b => (a, b)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoLeftCoordPublic S i j (z j)
  let cvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoLeftCoordPublicOfPublic i c
  let Avar : (Fin n → E × Bool) → Fin n → Option A :=
    fun z => edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (z j).1)
  let Bvar : (Fin n → E × Bool) → Fin n → Option B :=
    fun z => edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (z j).1)
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (G.edgeRaoLeftCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Avar z, Bvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Avar z)).condFst cvec).bind fun a =>
          ((μ.map fun z => (Cvec z, Bvar z)).condFst cvec).map fun b => (a, b))) := by
    dsimp [μ, Cvec, Avar, Bvar]
    exact G.edgeRaoLeftCoordPublic_selectedAnswers_condIndep n σ S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Avar z, Bvar z)) c cvec hcpack hiff
  have hA :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Avar) c cvec hcpack hiff
  have hB :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Bvar) c cvec hcpack hiff
  unfold edgeRaoSelectedAliceGivenLeftPublic edgeRaoSelectedBobGivenLeftPublic
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Avar z, Bvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Avar z)).condFst c).bind fun a =>
      ((μ.map fun z => (Cglob (pack z), Bvar z)).condFst c).map fun b => (a, b)))
  rw [hjoint, hA, hB]
  exact hvec

omit [DecidableEq A] in
/-- Alice-side public-mixture product law for Rao selected answer tuples. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_selectedAnswers_productLaw_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    (G.edgeRaoSource n).map (fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv,
          (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))) =
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).bind fun c =>
        (G.edgeRaoSelectedAliceGivenLeftPublic n σ S i c).bind fun a =>
          (G.edgeRaoSelectedBobGivenLeftPublic n σ S i c).map fun b => (c, (a, b)) := by
  classical
  exact
    FDist.public_pair_productLaw_of_condFst_eq_prod_of_pos
      (μ := G.edgeRaoSource n)
      (Cvar := G.edgeRaoLeftPublicVar n S i)
      (Avar := G.edgeRaoSelectedAlice n σ S)
      (Bvar := G.edgeRaoSelectedBob n σ S)
      (G.edgeRaoLeft_selectedAnswers_condIndep_givenPublic n σ S i)

omit [DecidableEq A] in
/-- Rao's Alice-side conditional product law for the full endpoint-view vectors in a fixed public
fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_views_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : X × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p c ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c) =
      ((((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c).bind
        fun xs =>
          (((G.edgeRaoSource n).map fun rv =>
            (G.edgeRaoLeftPublicVar n S i rv,
              (G.parallelRepeat n).right rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoLeftCoordPublic S i j (z j)
  let cvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoLeftCoordPublicOfPublic i c
  let Uvar : (Fin n → E × Bool) → Fin n → X := fun z j => G.left (z j).1
  let Vvar : (Fin n → E × Bool) → Fin n → Y := fun z j => G.right (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (G.edgeRaoLeftCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst cvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst cvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact G.edgeRaoLeftCoordPublic_views_condIndep n S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) c cvec hcpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) c cvec hcpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst c).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst c).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice-endpoint public version of the projection characterization of the won-set event. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftPublic_answerProjection_iff_left_arMinus_wins
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (x : X) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoLeftPublicVar n S i rv = (x, ζ.2) ∧
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) ↔
      G.edgeRaoTargetLeft i rv = x ∧
        G.edgeRaoARMinusVar n σ S i rv = ζ ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hc, hA, hproj⟩
    have hleft : G.edgeRaoTargetLeft i rv = x := by
      have h := congrArg Prod.fst hc
      simpa [edgeRaoLeftPublicVar] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hc
      simpa [edgeRaoLeftPublicVar] using h
    have hζ : G.edgeRaoARMinusVar n σ S i rv = ζ := by
      apply Prod.ext
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hA
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hr
    have hW : G.rawWinsOn n σ S rv.1 := by
      rw [G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv]
      rw [hζ]
      simpa [edgeRaoSelectedBob] using hproj
    exact ⟨hleft, hζ, hW⟩
  · rintro ⟨hleft, hζ, hW⟩
    have hA : edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) =
        ζ.1 := by
      have h := congrArg Prod.fst hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hproj : ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) := by
      have hw := (G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv).mp hW
      rw [hζ] at hw
      simpa [edgeRaoSelectedBob] using hw
    refine ⟨?_, hA, hproj⟩
    apply Prod.ext
    · simpa [edgeRaoLeftPublicVar, edgeRaoTargetLeft] using hleft
    · simpa [edgeRaoLeftPublicVar] using hr

/-- The Alice-endpoint public-fiber/projection conditioning is the canonical
`(X_i, A, R_{-i})` conditional view fiber under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftPublic_answerProjection_cond_eq_condLawGiven_left_arMinus
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (x : X) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc :
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (x, ζ.2) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoLeftPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (x, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (x, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (x, ζ.2)).cond
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2))
        hJ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (x, ζ) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      X × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd' : ((μ.cond W hW).map Fine).p (x, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (x, ζ.2) ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (x, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoLeftPublic_answerProjection_iff_left_arMinus_wins
          n σ S i x ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have hleft : G.edgeRaoTargetLeft i rv = x := (Prod.ext_iff.mp hfine).1
      have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoLeftPublic_answerProjection_iff_left_arMinus_wins
          n σ S i x ζ rv).mpr ⟨hleft, hζrv, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (x, ζ.2)) (d := (x, ζ)) (E := Eevent)
      hW
      (by simpa [μ, Cvar] using hc)
      (by simpa [μ, Cvar, Zvar, Eevent] using hJ)
      hd'
      hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hbridge

/-- Alice-endpoint product completion after fixing `(X_i, A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_arMinus_views_condIndep_givenPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (x : X) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (x, ζ.2) ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (x, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (x, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (x, ζ) =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (x, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
            (x, ζ.2)).cond
            (fun ys =>
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  have hbridge :=
    G.edgeRaoLeftPublic_answerProjection_cond_eq_condLawGiven_left_arMinus
      n σ S hS i x ζ hc hJ hd
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (x, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (x, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (x, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoLeft_views_condIndep_givenPublic n S i (x, ζ.2) hc
  change
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (x, ζ) =
      (L.cond Aevent ha).prod (R.cond Bevent hb)
  rw [← hbridge]
  change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) _ =
    (L.cond Aevent ha).prod (R.cond Bevent hb)
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [FDist.probNNReal_prod_event]
    exact mul_ne_zero ha hb
  have hcond :
      J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
        (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
    ext views
    by_cases hviews : Aevent views.1 ∧ Bevent views.2
    · simp [FDist.cond_apply_of_mem, hviews, hprod]
    · simp [FDist.cond_apply_of_not_mem, hviews]
  rw [hcond]
  exact FDist.cond_prod_event L R Aevent Bevent ha hb

/-- Alice's completed-view fiber after fixing `(X_i, A, R_{-i})` is the Alice public factor
conditioned on the selected answer tuple. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_arMinus_leftViews_eq_leftPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (x : X) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (x, ζ.2) ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (x, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (x, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => (G.parallelRepeat n).left rv.1)
        (x, ζ) =
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (x, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      X × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Full : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (x, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (x, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hfull :=
    G.edgeRaoLeft_arMinus_views_condIndep_givenPublicAnswerProjection
      n σ S i x ζ hc ha hb hJ hS hd
  have hleftMap :
      (FDist.condLawGiven μ Fine Full (x, ζ)).map Prod.fst =
        FDist.condLawGiven μ Fine (fun rv => (G.parallelRepeat n).left rv.1) (x, ζ) := by
    exact FDist.condLawGiven_map_of_fine_pos
      (μ := μ) (Fine := Fine) (Zvar := Full)
      (g := Prod.fst) (f := (x, ζ)) hd
  have hprodMap := congrArg (fun ν : FDist ((Fin n → X) × (Fin n → Y)) =>
    ν.map Prod.fst) hfull
  change
      (FDist.condLawGiven μ Fine Full (x, ζ)).map Prod.fst =
        ((L.cond Aevent ha).prod (R.cond Bevent hb)).map Prod.fst at hprodMap
  rw [hleftMap, FDist.prod_map_fst] at hprodMap
  simpa [μ, Fine, Full, L, Aevent] using hprodMap

omit [DecidableEq A] in
/-- Rao's Bob-side conditional product law for the full endpoint-view vectors in a fixed public
fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_views_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Y × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p c ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst c) =
      ((((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst c).bind
        fun xs =>
          (((G.edgeRaoSource n).map fun rv =>
            (G.edgeRaoRightPublicVar n S i rv,
              (G.parallelRepeat n).right rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoRightCoordPublic S i j (z j)
  let cvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoRightCoordPublicOfPublic i c
  let Uvar : (Fin n → E × Bool) → Fin n → X := fun z j => G.left (z j).1
  let Vvar : (Fin n → E × Bool) → Fin n → Y := fun z j => G.right (z j).1
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (G.edgeRaoRightCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst cvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst cvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact G.edgeRaoRightCoordPublic_views_condIndep n S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) c cvec hcpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) c cvec hcpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst c).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst c).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-endpoint public version of the projection characterization of the won-set event. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightPublic_answerProjection_iff_right_arMinus_wins
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (y : Y) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    G.edgeRaoRightPublicVar n S i rv = (y, ζ.2) ∧
        edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) ↔
      G.edgeRaoTargetRight i rv = y ∧
        G.edgeRaoARMinusVar n σ S i rv = ζ ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hc, hA, hproj⟩
    have hright : G.edgeRaoTargetRight i rv = y := by
      have h := congrArg Prod.fst hc
      simpa [edgeRaoRightPublicVar] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hc
      simpa [edgeRaoRightPublicVar] using h
    have hζ : G.edgeRaoARMinusVar n σ S i rv = ζ := by
      apply Prod.ext
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hA
      · simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
          edgeRaoSample] using hr
    have hW : G.rawWinsOn n σ S rv.1 := by
      rw [G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv]
      rw [hζ]
      simpa [edgeRaoSelectedBob] using hproj
    exact ⟨hright, hζ, hW⟩
  · rintro ⟨hright, hζ, hW⟩
    have hA : edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left rv.1) =
        ζ.1 := by
      have h := congrArg Prod.fst hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hr : G.edgeRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hζ
      simpa [edgeRaoARMinusVar, edgeRaoARMinusOfSample, edgeRaoSampleVar,
        edgeRaoSample] using h
    have hproj : ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right rv.1)) := by
      have hw := (G.rawWinsOn_iff_edgeRaoARMinus_projection n σ S i rv).mp hW
      rw [hζ] at hw
      simpa [edgeRaoSelectedBob] using hw
    refine ⟨?_, hA, hproj⟩
    apply Prod.ext
    · simpa [edgeRaoRightPublicVar, edgeRaoTargetRight] using hright
    · simpa [edgeRaoRightPublicVar] using hr

/-- A positive true full-edge `(A, R_{-i})` fiber makes the Alice-endpoint public projection event
positive. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAnswerProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.left e, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      X × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (G.left e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pair_pos n σ S hS i e ζ he hζ
  have hd' : ((μ.cond W hW).map Fine).p (G.left e, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (G.left e, ζ.2) ∧ Eevent (Zvar rv) ↔
          W rv ∧ Fine rv = (G.left e, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoLeftPublic_answerProjection_iff_left_arMinus_wins
          n σ S i (G.left e) ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have hleft : G.edgeRaoTargetLeft i rv = G.left e := (Prod.ext_iff.mp hfine).1
      have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoLeftPublic_answerProjection_iff_left_arMinus_wins
          n σ S i (G.left e) ζ rv).mpr ⟨hleft, hζrv, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hpos :=
    FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (G.left e, ζ.2)) (d := (G.left e, ζ)) (E := Eevent)
      hW hd' hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hpos

/-- A positive true full-edge `(A, R_{-i})` fiber makes the Bob-endpoint public projection event
positive. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAnswerProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.right e, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      Y × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (G.right e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pair_pos n σ S hS i e ζ he hζ
  have hd' : ((μ.cond W hW).map Fine).p (G.right e, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (G.right e, ζ.2) ∧ Eevent (Zvar rv) ↔
          W rv ∧ Fine rv = (G.right e, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoRightPublic_answerProjection_iff_right_arMinus_wins
          n σ S i (G.right e) ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have hright : G.edgeRaoTargetRight i rv = G.right e := (Prod.ext_iff.mp hfine).1
      have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoRightPublic_answerProjection_iff_right_arMinus_wins
          n σ S i (G.right e) ζ rv).mpr ⟨hright, hζrv, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hpos :=
    FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (G.right e, ζ.2)) (d := (G.right e, ζ)) (E := Eevent)
      hW hd' hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hpos

/-- The Alice-side selected-answer event in the Alice-endpoint public fiber is positive on
positive true full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAliceAnswer_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.left e, ζ.2)).probNNReal
        (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.left e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.left e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.left e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (G.left e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoLeft_views_condIndep_givenPublic n S i (G.left e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change L.probNNReal Aevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

/-- The Bob-side projection event in the Alice-endpoint public fiber is positive on positive
true full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicBobProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.left e, ζ.2)).probNNReal
        (fun ys =>
          ζ.1 = G.edgeRaoProjectionOnS S ζ.2
            (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.left e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.left e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoLeftPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.left e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (G.left e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoLeft_views_condIndep_givenPublic n S i (G.left e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change R.probNNReal Bevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

/-- The Alice-side selected-answer event in the Bob-endpoint public fiber is positive on positive
true full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAliceAnswer_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.right e, ζ.2)).probNNReal
        (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.right e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.right e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.right e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (G.right e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoRight_views_condIndep_givenPublic n S i (G.right e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change L.probNNReal Aevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

/-- The Bob-side projection event in the Bob-endpoint public fiber is positive on positive true
full-edge `(A, R_{-i})` fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicBobProjection_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.right e, ζ.2)).probNNReal
        (fun ys =>
          ζ.1 = G.edgeRaoProjectionOnS S ζ.2
            (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (G.right e, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (G.right e, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (G.right e, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hc :
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (G.right e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublic_pos n σ S hS i e ζ he hζ
  have hJ :
      J.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [J, Aevent, Bevent]
    exact
      G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAnswerProjection_pos
        n σ S hS i e ζ he hζ
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoRight_views_condIndep_givenPublic n S i (G.right e, ζ.2) hc
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hJ
  rw [FDist.probNNReal_prod_event] at hp
  change R.probNNReal Bevent ≠ 0
  intro hzero
  exact hp (by simp [hzero])

/-- The Bob-endpoint public-fiber/projection conditioning is the canonical
`(Y_i, A, R_{-i})` conditional view fiber under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightPublic_answerProjection_cond_eq_condLawGiven_right_arMinus
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (y : Y) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc :
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (y, ζ.2) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv =>
        (G.edgeRaoRightPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (y, ζ.2)).probNNReal
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (y, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (y, ζ.2)).cond
        (fun views =>
          edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S views.2))
        hJ =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (y, ζ) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let Cvar : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      Y × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Zvar : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let Eevent : ((Fin n → X) × (Fin n → Y)) → Prop :=
    fun views =>
      edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        ζ.1 = G.edgeRaoProjectionOnS S ζ.2
          (edgeRaoSelectedBobFromRightViews n σ S views.2)
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hd' : ((μ.cond W hW).map Fine).p (y, ζ) ≠ 0 := by
    simpa [μ, W, Fine, edgeRaoConditionedSource] using hd
  have hiff :
      ∀ rv,
        Cvar rv = (y, ζ.2) ∧ Eevent (Zvar rv) ↔ W rv ∧ Fine rv = (y, ζ) := by
    intro rv
    constructor
    · rintro ⟨hcvar, hEevent⟩
      rcases hEevent with ⟨hA, hproj⟩
      have hraw :=
        (G.edgeRaoRightPublic_answerProjection_iff_right_arMinus_wins
          n σ S i y ζ rv).mp ⟨by simpa [Cvar] using hcvar, hA, hproj⟩
      exact ⟨by simpa [W] using hraw.2.2, by
        dsimp [Fine]
        exact Prod.ext hraw.1 hraw.2.1⟩
    · rintro ⟨hWrv, hfine⟩
      have hright : G.edgeRaoTargetRight i rv = y := (Prod.ext_iff.mp hfine).1
      have hζrv : G.edgeRaoARMinusVar n σ S i rv = ζ := (Prod.ext_iff.mp hfine).2
      have hpublic :=
        (G.edgeRaoRightPublic_answerProjection_iff_right_arMinus_wins
          n σ S i y ζ rv).mpr ⟨hright, hζrv, by simpa [W] using hWrv⟩
      exact ⟨by simpa [Cvar] using hpublic.1, by
        dsimp [Eevent, Zvar]
        exact ⟨hpublic.2.1, hpublic.2.2⟩⟩
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_event_iff
      (μ := μ) (W := W) (Cvar := Cvar) (Fine := Fine) (Zvar := Zvar)
      (c := (y, ζ.2)) (d := (y, ζ)) (E := Eevent)
      hW
      (by simpa [μ, Cvar] using hc)
      (by simpa [μ, Cvar, Zvar, Eevent] using hJ)
      hd'
      hiff
  simpa [μ, W, Cvar, Fine, Zvar, Eevent, edgeRaoConditionedSource] using hbridge

/-- Bob-endpoint product completion after fixing `(Y_i, A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_arMinus_views_condIndep_givenPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (y : Y) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (y, ζ.2) ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (y, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (y, ζ) ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (y, ζ) =
      ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (y, ζ.2)).cond
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
        ((((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
          (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
            (y, ζ.2)).cond
            (fun ys =>
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S ys)) hb) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  have hbridge :=
    G.edgeRaoRightPublic_answerProjection_cond_eq_condLawGiven_right_arMinus
      n σ S hS i y ζ hc hJ hd
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (y, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (y, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoRightPublicVar n S i rv,
        ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
          (y, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.edgeRaoRight_views_condIndep_givenPublic n S i (y, ζ.2) hc
  change
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (y, ζ) =
      (L.cond Aevent ha).prod (R.cond Bevent hb)
  rw [← hbridge]
  change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) _ =
    (L.cond Aevent ha).prod (R.cond Bevent hb)
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [FDist.probNNReal_prod_event]
    exact mul_ne_zero ha hb
  have hcond :
      J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
        (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
    ext views
    by_cases hviews : Aevent views.1 ∧ Bevent views.2
    · simp [FDist.cond_apply_of_mem, hviews, hprod]
    · simp [FDist.cond_apply_of_not_mem, hviews]
  rw [hcond]
  exact FDist.cond_prod_event L R Aevent Bevent ha hb

/-- Bob's completed-view fiber after fixing `(Y_i, A, R_{-i})` is the Bob public factor
conditioned on the projection event. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_arMinus_rightViews_eq_rightPublicAnswerProjection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (y : Y) (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (y, ζ.2) ≠ 0)
    (ha :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0)
    (hJ :
      letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
      letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (y, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hd :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (y, ζ) ≠ 0) :
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => (G.parallelRepeat n).right rv.1)
        (y, ζ) =
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (y, ζ.2)).cond
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) hb := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoConditionedSource n σ S hS
  let Fine : ((Fin n → E) × (Fin n → Bool)) →
      Y × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun rv => (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)
  let Full : ((Fin n → E) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1)
  let L : FDist (Fin n → X) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
        (y, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
      (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
        (y, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys =>
      ζ.1 = G.edgeRaoProjectionOnS S ζ.2
        (edgeRaoSelectedBobFromRightViews n σ S ys)
  have hfull :=
    G.edgeRaoRight_arMinus_views_condIndep_givenPublicAnswerProjection
      n σ S i y ζ hc ha hb hJ hS hd
  have hrightMap :
      (FDist.condLawGiven μ Fine Full (y, ζ)).map Prod.snd =
        FDist.condLawGiven μ Fine (fun rv => (G.parallelRepeat n).right rv.1) (y, ζ) := by
    exact FDist.condLawGiven_map_of_fine_pos
      (μ := μ) (Fine := Fine) (Zvar := Full)
      (g := Prod.snd) (f := (y, ζ)) hd
  have hprodMap := congrArg (fun ν : FDist ((Fin n → X) × (Fin n → Y)) =>
    ν.map Prod.snd) hfull
  change
      (FDist.condLawGiven μ Fine Full (y, ζ)).map Prod.snd =
        ((L.cond Aevent ha).prod (R.cond Bevent hb)).map Prod.snd at hprodMap
  rw [hrightMap, FDist.prod_map_snd] at hprodMap
  simpa [μ, Fine, Full, R, Bevent] using hprodMap

omit [DecidableEq A] in
/-- On every positive true `(E_i,A,R_{-i})` fiber, the AR-minus product-completion kernel is the
canonical conditional law of the completed endpoint-view pair. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinus_productCompletion_eq_condLawGiven_edge_arMinus_of_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (ζ : (Fin n → Option A) × EdgeRaoR G n)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0)
    (hζ : (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0) :
    letI : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
    letI : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
    (G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
        (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ) =
      FDist.condLawGiven
        (G.edgeRaoConditionedSource n σ S hS)
        (fun rv => (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoARMinusVar n σ S i rv))
        (fun rv => ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))
        (e, ζ) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right G.edgeRaoDefaultEdge⟩
  have hx :
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.left).p (G.left e) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.left he
  have hy :
      ((G.conditionedCoordinateEdgeMarginal n σ S hS i).map G.right).p (G.right e) ≠ 0 :=
    FDist.map_point_ne_zero_of_point_ne_zero
      (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.right he
  have hζLeft :
      (G.edgeRaoARMinusGivenLeftCoord n σ S hS i (G.left e)).p ζ ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pos n σ S hS i e ζ he hζ
  have hζRight :
      (G.edgeRaoARMinusGivenRightCoord n σ S hS i (G.right e)).p ζ ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pos n σ S hS i e ζ he hζ
  have hleftKernel :=
    G.edgeRaoARMinusLeftViewKernel_eq_condLawGiven_left_arMinus_of_pos
      n σ S hS i (G.left e) ζ hx hζLeft
  have hrightKernel :=
    G.edgeRaoARMinusRightViewKernel_eq_condLawGiven_right_arMinus_of_pos
      n σ S hS i (G.right e) ζ hy hζRight
  have hcEdge :
      ((G.edgeRaoSource n).map (G.edgeRaoEdgePublicVar n S i)).p (e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublic_pos n σ S hS i e ζ he hζ
  have haEdge :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAliceAnswer_pos
      n σ S hS i e ζ he hζ
  have hbEdge :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicBobProjection_pos
      n σ S hS i e ζ he hζ
  have hJEdge :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoEdgePublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (e, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_edgePublicAnswerProjection_pos
      n σ S hS i e ζ he hζ
  have hcLeft :
      ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).p (G.left e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublic_pos n σ S hS i e ζ he hζ
  have haLeft :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (G.left e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAliceAnswer_pos
      n σ S hS i e ζ he hζ
  have hbLeft :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (G.left e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicBobProjection_pos
      n σ S hS i e ζ he hζ
  have hJLeft :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoLeftPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (G.left e, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_leftPublicAnswerProjection_pos
      n σ S hS i e ζ he hζ
  have hdLeft :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetLeft i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (G.left e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pair_pos
      n σ S hS i e ζ he hζ
  have hcRight :
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p (G.right e, ζ.2) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublic_pos n σ S hS i e ζ he hζ
  have haRight :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).left rv.1)).condFst
          (G.right e, ζ.2)).probNNReal
          (fun xs => edgeRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAliceAnswer_pos
      n σ S hS i e ζ he hζ
  have hbRight :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv, (G.parallelRepeat n).right rv.1)).condFst
          (G.right e, ζ.2)).probNNReal
          (fun ys =>
            ζ.1 = G.edgeRaoProjectionOnS S ζ.2
              (edgeRaoSelectedBobFromRightViews n σ S ys)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicBobProjection_pos
      n σ S hS i e ζ he hζ
  have hJRight :
      (((G.edgeRaoSource n).map fun rv : (Fin n → E) × (Fin n → Bool) =>
        (G.edgeRaoRightPublicVar n S i rv,
          ((G.parallelRepeat n).left rv.1, (G.parallelRepeat n).right rv.1))).condFst
            (G.right e, ζ.2)).probNNReal
          (fun views =>
            edgeRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              ζ.1 = G.edgeRaoProjectionOnS S ζ.2
                (edgeRaoSelectedBobFromRightViews n σ S views.2)) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_rightPublicAnswerProjection_pos
      n σ S hS i e ζ he hζ
  have hdRight :
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (G.edgeRaoTargetRight i rv, G.edgeRaoARMinusVar n σ S i rv)).p
          (G.right e, ζ) ≠ 0 :=
    G.edgeRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pair_pos
      n σ S hS i e ζ he hζ
  have hleftPublic :=
    G.edgeRaoLeft_arMinus_leftViews_eq_leftPublicAnswerProjection
      n σ S i (G.left e) ζ hcLeft haLeft hbLeft hJLeft hS hdLeft
  have hrightPublic :=
    G.edgeRaoRight_arMinus_rightViews_eq_rightPublicAnswerProjection
      n σ S i (G.right e) ζ hcRight haRight hbRight hJRight hS hdRight
  have hleftCoarse :=
    G.edgeRaoEdgePublic_leftAnswer_cond_eq_leftPublicAnswer_cond
      n σ S i e ζ hcEdge haEdge haLeft
  have hrightCoarse :=
    G.edgeRaoEdgePublic_rightProjection_cond_eq_rightPublicProjection_cond
      n σ S i e ζ hcEdge hbEdge hbRight
  have hedgeProduct :=
    G.edgeRaoEdge_arMinus_views_condIndep_givenPublicAnswerProjection_of_trueReferenceLaw_pos
      n σ S hS i e ζ he hζ
  rw [hleftKernel, hrightKernel]
  rw [hleftPublic, hrightPublic]
  rw [← hleftCoarse, ← hrightCoarse]
  exact hedgeProduct.symm

omit [DecidableEq A] in
/-- For a positive hidden coordinate edge, sampling Rao's true `(A, R_{-i})` fiber and then
running the AR-minus product-completion kernels gives the same view law as the true Rao
same-sample output postprocessor. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw_productCompletion_eq_trueReferenceLaw_map_of_edge_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (e : E)
    (he : (G.conditionedCoordinateEdgeMarginal n σ S hS i).p e ≠ 0) :
    (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
        (fun ζ =>
          ((G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
            (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ)).map fun st =>
              (e, st)) =
      (G.edgeRaoTrueReferenceLaw n σ S hS i e).map
        (G.edgeRaoSameSampleOutputMap n i e) := by
  classical
  let : Nonempty (Fin n → X) := ⟨fun _ => G.left e⟩
  let : Nonempty (Fin n → Y) := ⟨fun _ => G.right e⟩
  let : Nonempty ((Fin n → X) × (Fin n → Y)) :=
    ⟨(fun _ => G.left e, fun _ => G.right e)⟩
  let T : FDist (EdgeRaoSample G n) :=
    G.edgeRaoTrueReferenceLaw n σ S hS i e
  let Bvar : EdgeRaoSample G n → (Fin n → Option A) × EdgeRaoR G n :=
    G.edgeRaoARMinusOfSample n
  let Vvar : EdgeRaoSample G n → (Fin n → X) × (Fin n → Y) :=
    fun ω => (G.edgeRaoPhi n i (G.left e) ω, G.edgeRaoPsi n i (G.right e) ω)
  let J : FDist (((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → X) × (Fin n → Y))) :=
    T.map fun ω => (Bvar ω, Vvar ω)
  have hbase :
      J.map Prod.fst =
        G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e := by
    dsimp [J, T, Bvar, edgeRaoARMinusTrueReferenceLaw]
    rw [FDist.map_map]
  have hkernel :
      ∀ ζ, (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).p ζ ≠ 0 →
        ((G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
          (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ)) =
            J.condFst ζ := by
    intro ζ hζ
    have hprod :=
      G.edgeRaoARMinus_productCompletion_eq_condLawGiven_edge_arMinus_of_pos
        n σ S hS i e ζ he hζ
    have htrue :=
      G.edgeRaoTrueReferenceLaw_views_condFst_eq_condLawGiven_edge_arMinus_of_pos
        n σ S hS i e ζ he hζ
    exact hprod.trans (by
      simpa [J, T, Bvar, Vvar] using htrue.symm)
  have hbind :
      (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
          (fun ζ =>
            ((G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
              (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ)).map fun st =>
                (e, st)) =
        (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
          (fun ζ => (J.condFst ζ).map fun st => (e, st)) := by
    refine FDist.bind_congr_of_pos _ _ _ ?_
    intro ζ hζ
    rw [hkernel ζ hζ]
  have hreconstruct :
      (J.map Prod.fst).bind (fun ζ => (J.condFst ζ).map fun st => (e, st)) =
        J.map fun z => (e, z.2) := by
    calc
      (J.map Prod.fst).bind (fun ζ => (J.condFst ζ).map fun st => (e, st))
          =
        ((J.map Prod.fst).bind (fun ζ => (J.condFst ζ).map fun st => (ζ, st))).map
            (fun z => (e, z.2)) := by
          rw [FDist.map_bind]
          congr
          funext ζ
          rw [FDist.map_map]
      _ = J.map fun z => (e, z.2) := by
          rw [FDist.bind_fst_condFst J]
  have hJmap :
      J.map (fun z => (e, z.2)) =
        T.map (G.edgeRaoSameSampleOutputMap n i e) := by
    dsimp [J, T, Bvar, Vvar, edgeRaoSameSampleOutputMap]
    rw [FDist.map_map]
    rfl
  calc
    (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
        (fun ζ =>
          ((G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
            (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ)).map fun st =>
              (e, st))
        =
      (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
        (fun ζ => (J.condFst ζ).map fun st => (e, st)) := hbind
    _ = (J.map Prod.fst).bind (fun ζ => (J.condFst ζ).map fun st => (e, st)) := by
          rw [hbase]
    _ = J.map fun z => (e, z.2) := hreconstruct
    _ = T.map (G.edgeRaoSameSampleOutputMap n i e) := hJmap

omit [DecidableEq A] in
/-- The AR-minus true product-completion output is the exact true hidden-edge same-sample output,
so the product-completion step holds for the concrete Rao source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_conditionedTrueEdgeSameSampleOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i =
      G.conditionedTrueEdgeSameSampleOutput n σ S hS i := by
  classical
  unfold edgeRaoARMinusTrueCompletionSameSampleOutput conditionedTrueEdgeSameSampleOutput
  refine FDist.bind_congr_of_pos _ _ _ ?_
  intro e he
  calc
    (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e).bind
        (fun ζ =>
          ((G.edgeRaoARMinusLeftViewKernel n σ S hS i (G.left e) ζ).prod
            (G.edgeRaoARMinusRightViewKernel n σ S hS i (G.right e) ζ)).map fun st =>
              (e, st))
        =
      (G.edgeRaoTrueReferenceLaw n σ S hS i e).map
        (G.edgeRaoSameSampleOutputMap n i e) :=
          G.edgeRaoARMinusTrueReferenceLaw_productCompletion_eq_trueReferenceLaw_map_of_edge_pos
            n σ S hS i e he
    _ = G.conditionedTrueEdgeSameSampleKernel n σ S hS i e :=
          (G.conditionedTrueEdgeSameSampleKernel_eq_trueReferenceLaw_map_of_edge_pos
            n σ S hS i e he).symm

omit [DecidableEq A] in
/-- The AR-minus true product completion reconstructs the conditioned coordinate-view
distribution. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i =
      G.conditionedCoordinateViews n σ S hS i := by
  rw [G.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_conditionedTrueEdgeSameSampleOutput
    n σ S hS i]
  exact G.conditionedTrueEdgeSameSampleOutput_eq_views n σ S hS i

omit [DecidableEq A] in
/-- Rao's Bob-side public conditional product law for selected answer tuples in a fixed public
fiber.  The right heavy-answer argument still uses Alice's selected tuple because the projection
constraint determines `A_S` from `B_S` on the won coordinates. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_selectedAnswers_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Y × EdgeRaoR G n)
    (hc : ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).p c ≠ 0) :
    (((G.edgeRaoSource n).map fun rv =>
      (G.edgeRaoRightPublicVar n S i rv,
        (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))).condFst c) =
      ((G.edgeRaoSelectedAliceGivenRightPublic n σ S i c).bind fun a =>
        (G.edgeRaoSelectedBobGivenRightPublic n σ S i c).map fun b => (a, b)) := by
  classical
  let : Nonempty X := ⟨G.left G.edgeRaoDefaultEdge⟩
  let : Nonempty Y := ⟨G.right G.edgeRaoDefaultEdge⟩
  let μ : FDist (Fin n → E × Bool) := FDist.pi fun _ : Fin n => G.q.prod edgeRaoFairBool
  let pack : (Fin n → E × Bool) → (Fin n → E) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let Cvec : (Fin n → E × Bool) → Fin n → EdgeRaoCoordPublic G :=
    fun z j => G.edgeRaoRightCoordPublic S i j (z j)
  let cvec : Fin n → EdgeRaoCoordPublic G :=
    G.edgeRaoRightCoordPublicOfPublic i c
  let Avar : (Fin n → E × Bool) → Fin n → Option A :=
    fun z => edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (z j).1)
  let Bvar : (Fin n → E × Bool) → Fin n → Option B :=
    fun z => edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (z j).1)
  have hsource : G.edgeRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.edgeRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (G.edgeRaoRightCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Avar z, Bvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Avar z)).condFst cvec).bind fun a =>
          ((μ.map fun z => (Cvec z, Bvar z)).condFst cvec).map fun b => (a, b))) := by
    dsimp [μ, Cvec, Avar, Bvar]
    exact G.edgeRaoRightCoordPublic_selectedAnswers_condIndep n σ S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Avar z, Bvar z)) c cvec hcpack hiff
  have hA :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Avar) c cvec hcpack hiff
  have hB :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Bvar) c cvec hcpack hiff
  unfold edgeRaoSelectedAliceGivenRightPublic edgeRaoSelectedBobGivenRightPublic
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Avar z, Bvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Avar z)).condFst c).bind fun a =>
      ((μ.map fun z => (Cglob (pack z), Bvar z)).condFst c).map fun b => (a, b)))
  rw [hjoint, hA, hB]
  exact hvec

omit [DecidableEq A] in
/-- Bob-side public-mixture product law for Rao selected answer tuples. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_selectedAnswers_productLaw_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    (G.edgeRaoSource n).map (fun rv =>
        (G.edgeRaoRightPublicVar n S i rv,
          (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))) =
      ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).bind fun c =>
        (G.edgeRaoSelectedAliceGivenRightPublic n σ S i c).bind fun a =>
          (G.edgeRaoSelectedBobGivenRightPublic n σ S i c).map fun b => (c, (a, b)) := by
  classical
  exact
    FDist.public_pair_productLaw_of_condFst_eq_prod_of_pos
      (μ := G.edgeRaoSource n)
      (Cvar := G.edgeRaoRightPublicVar n S i)
      (Avar := G.edgeRaoSelectedAlice n σ S)
      (Bvar := G.edgeRaoSelectedBob n σ S)
      (G.edgeRaoRight_selectedAnswers_condIndep_givenPublic n σ S i)

omit [DecidableEq A] in
/-- Alice-side heavy-bad estimate assuming Rao's selected-answer product law given Alice-side
public data.  That product law is `edgeRaoLeft_selectedAnswers_productLaw_givenPublic`, which
follows from the conditional independence of `A_S` and `B_S` given Rao public information. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_heavy_bad_prob_le_of_selectedProductLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (i : Fin n)
    (hprod :
      (G.edgeRaoSource n).map (fun rv =>
          (G.edgeRaoLeftPublicVar n S i rv,
            (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))) =
        ((G.edgeRaoSource n).map (G.edgeRaoLeftPublicVar n S i)).bind fun c =>
          (G.edgeRaoSelectedAliceGivenLeftPublic n σ S i c).bind fun a =>
            (G.edgeRaoSelectedBobGivenLeftPublic n σ S i c).map fun b => (c, (a, b))) :
    (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoLeftHeavy n σ S τ i rv) ≤
      Real.toNNReal τ := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let C : ((Fin n → E) × (Fin n → Bool)) → X × EdgeRaoR G n :=
    G.edgeRaoLeftPublicVar n S i
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let Bvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option B :=
    G.edgeRaoSelectedBob n σ S
  let pA : X × EdgeRaoR G n → FDist (Fin n → Option A) :=
    G.edgeRaoSelectedAliceGivenLeftPublic n σ S i
  let pB : X × EdgeRaoR G n → FDist (Fin n → Option B) :=
    G.edgeRaoSelectedBobGivenLeftPublic n σ S i
  let f : X × EdgeRaoR G n → (Fin n → Option B) → Fin n → Option A :=
    fun c b => G.edgeRaoProjectionOnS S c.2 b
  have hmono :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoLeftHeavy n σ S τ i rv) ≤
        μ.prob
          (fun rv =>
            Avar rv = f (C rv) (Bvar rv) ∧ ¬ τ ≤ ((pA (C rv)).p (Avar rv) : ℝ)) := by
    refine μ.prob_mono ?_
    intro rv hrv
    refine ⟨?_, ?_⟩
    · dsimp [Avar, Bvar, f, C, edgeRaoSelectedAlice, edgeRaoSelectedBob,
        edgeRaoLeftPublicVar]
      exact G.rawWinsOn_implies_edgeRaoA_eq_projection n σ S i rv.1 rv.2 hrv.1
    · simpa [edgeRaoLeftHeavy, edgeRaoLeftHeavyAt, Avar, C, pA] using hrv.2
  have hbad :
      μ.prob
          (fun rv =>
            Avar rv = f (C rv) (Bvar rv) ∧ ¬ τ ≤ ((pA (C rv)).p (Avar rv) : ℝ))
        ≤ τ := by
    exact
      ProjectionGame.projection_heavy_bad_bound_of_map_eq
        (μ := μ)
        (Rvar := C)
        (Avar := Avar)
        (Bvar := Bvar)
        (μR := μ.map C)
        (pA := pA)
        (pB := pB)
        (f := f)
        hτ
        (by
          simpa [μ, C, Avar, Bvar, pA, pB] using hprod)
  have hreal :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoLeftHeavy n σ S τ i rv) ≤
        τ :=
    le_trans hmono hbad
  rw [← NNReal.coe_le_coe]
  change
    μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoLeftHeavy n σ S τ i rv) ≤
      (Real.toNNReal τ : ℝ)
  simpa [FDist.prob, Real.toNNReal_of_nonneg hτ, μ] using hreal

omit [DecidableEq A] in
/-- Right-endpoint Alice-heavy-bad estimate assuming Rao's selected-answer product law given
Bob-side public data.  The heavy event is still Alice-heavy, as required by projection
constraints. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightAlice_heavy_bad_prob_le_of_selectedProductLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (i : Fin n)
    (hprod :
      (G.edgeRaoSource n).map (fun rv =>
          (G.edgeRaoRightPublicVar n S i rv,
            (G.edgeRaoSelectedAlice n σ S rv, G.edgeRaoSelectedBob n σ S rv))) =
        ((G.edgeRaoSource n).map (G.edgeRaoRightPublicVar n S i)).bind fun c =>
          (G.edgeRaoSelectedAliceGivenRightPublic n σ S i c).bind fun a =>
            (G.edgeRaoSelectedBobGivenRightPublic n σ S i c).map fun b => (c, (a, b))) :
    (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≤
      Real.toNNReal τ := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let C : ((Fin n → E) × (Fin n → Bool)) → Y × EdgeRaoR G n :=
    G.edgeRaoRightPublicVar n S i
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let Bvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option B :=
    G.edgeRaoSelectedBob n σ S
  let pA : Y × EdgeRaoR G n → FDist (Fin n → Option A) :=
    G.edgeRaoSelectedAliceGivenRightPublic n σ S i
  let pB : Y × EdgeRaoR G n → FDist (Fin n → Option B) :=
    G.edgeRaoSelectedBobGivenRightPublic n σ S i
  let f : Y × EdgeRaoR G n → (Fin n → Option B) → Fin n → Option A :=
    fun c b => G.edgeRaoProjectionOnS S c.2 b
  have hmono :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≤
        μ.prob
          (fun rv =>
            Avar rv = f (C rv) (Bvar rv) ∧ ¬ τ ≤ ((pA (C rv)).p (Avar rv) : ℝ)) := by
    refine μ.prob_mono ?_
    intro rv hrv
    refine ⟨?_, ?_⟩
    · dsimp [Avar, Bvar, f, C, edgeRaoSelectedAlice, edgeRaoSelectedBob,
        edgeRaoRightPublicVar]
      exact G.rawWinsOn_implies_edgeRaoA_eq_projection n σ S i rv.1 rv.2 hrv.1
    · simpa [edgeRaoRightAliceHeavy, edgeRaoRightAliceHeavyAt, Avar, C, pA] using hrv.2
  have hbad :
      μ.prob
          (fun rv =>
            Avar rv = f (C rv) (Bvar rv) ∧ ¬ τ ≤ ((pA (C rv)).p (Avar rv) : ℝ))
        ≤ τ := by
    exact
      ProjectionGame.projection_heavy_bad_bound_of_map_eq
        (μ := μ)
        (Rvar := C)
        (Avar := Avar)
        (Bvar := Bvar)
        (μR := μ.map C)
        (pA := pA)
        (pB := pB)
        (f := f)
        hτ
        (by
          simpa [μ, C, Avar, Bvar, pA, pB] using hprod)
  have hreal :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≤
        τ :=
    le_trans hmono hbad
  rw [← NNReal.coe_le_coe]
  change
    μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≤
      (Real.toNNReal τ : ℝ)
  simpa [FDist.prob, Real.toNNReal_of_nonneg hτ, μ] using hreal

omit [DecidableEq A] in
/-- Alice-side projection heavy-bad estimate for the unconditioned Rao source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_heavy_bad_prob_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (i : Fin n) :
    (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoLeftHeavy n σ S τ i rv) ≤
      Real.toNNReal τ := by
  classical
  exact
    G.edgeRaoLeft_heavy_bad_prob_le_of_selectedProductLaw n σ S hτ i
      (G.edgeRaoLeft_selectedAnswers_productLaw_givenPublic n σ S i)

omit [DecidableEq A] in
/-- Bob-side public heavy-bad estimate for the unconditioned Rao source.  The heavy event is
Alice-heavy, as the projection constraints require. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightAlice_heavy_bad_prob_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 ≤ τ)
    (i : Fin n) :
    (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≤
      Real.toNNReal τ := by
  classical
  exact
    G.edgeRaoRightAlice_heavy_bad_prob_le_of_selectedProductLaw n σ S hτ i
      (G.edgeRaoRight_selectedAnswers_productLaw_givenPublic n σ S i)

omit [DecidableEq A] in
/-- Full-public Alice-heavy bad estimate for the unconditioned Rao source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_heavy_bad_prob_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {τ : ℝ}
    (hτ : 0 ≤ τ) :
    (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
      Real.toNNReal τ := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let Bvar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option B :=
    G.edgeRaoSelectedBob n σ S
  let pA : EdgeRaoFullR G n → FDist (Fin n → Option A) :=
    G.edgeRaoSelectedAliceGivenFullPublic n σ S
  let pB : EdgeRaoFullR G n → FDist (Fin n → Option B) :=
    G.edgeRaoSelectedBobGivenFullPublic n σ S
  let f : EdgeRaoFullR G n → (Fin n → Option B) → Fin n → Option A :=
    fun r b => G.edgeRaoFullProjectionOnS S r b
  have hmono :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        μ.prob
          (fun rv =>
            Avar rv = f (Rvar rv) (Bvar rv) ∧
              ¬ τ ≤ ((pA (Rvar rv)).p (Avar rv) : ℝ)) := by
    refine μ.prob_mono ?_
    intro rv hrv
    refine ⟨?_, ?_⟩
    · dsimp [Avar, Bvar, f, Rvar, edgeRaoSelectedAlice, edgeRaoSelectedBob]
      exact G.rawWinsOn_implies_edgeRaoA_eq_fullProjection n σ S rv.1 rv.2 hrv.1
    · simpa [edgeRaoFullAliceHeavy, edgeRaoFullAliceHeavyAt, Avar, Rvar, pA] using hrv.2
  have hbad :
      μ.prob
          (fun rv =>
            Avar rv = f (Rvar rv) (Bvar rv) ∧
              ¬ τ ≤ ((pA (Rvar rv)).p (Avar rv) : ℝ))
        ≤ τ := by
    exact
      ProjectionGame.projection_heavy_bad_bound_of_map_eq
        (μ := μ)
        (Rvar := Rvar)
        (Avar := Avar)
        (Bvar := Bvar)
        (μR := μ.map Rvar)
        (pA := pA)
        (pB := pB)
        (f := f)
        hτ
        (by
          simpa [μ, Rvar, Avar, Bvar, pA, pB] using
            G.edgeRaoFull_selectedAnswers_productLaw_givenPublic n σ S)
  have hreal :
      μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        τ :=
    le_trans hmono hbad
  rw [← NNReal.coe_le_coe]
  change
    μ.prob (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
      (Real.toNNReal τ : ℝ)
  simpa [FDist.prob, Real.toNNReal_of_nonneg hτ, μ] using hreal

omit [DecidableEq A] in
/-- The full-public Alice-heavy event has positive probability inside the won-set event at Rao's
threshold `5β² Pr[W_S]`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_heavy_event_pos
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (G.edgeRaoSource n).probNNReal
      (fun rv =>
        G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let H : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    G.edgeRaoFullAliceHeavy n σ S τ
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hp_pos : 0 < G.rawWinsOnProb n σ S :=
    G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hWprob : μ.prob W = G.rawWinsOnProb n σ S := by
    dsimp [μ, W, FDist.prob, rawWinsOnProb]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
  have hτ_nonneg : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have hbadNN :
      μ.probNNReal (fun rv => W rv ∧ ¬ H rv) ≤ Real.toNNReal τ := by
    simpa [μ, W, H, τ] using
      G.edgeRaoFullAlice_heavy_bad_prob_le n σ S hτ_nonneg
  have hbad_real :
      μ.prob (fun rv => W rv ∧ ¬ H rv) ≤ τ := by
    have hbad_coe :
        ((μ.probNNReal (fun rv => W rv ∧ ¬ H rv) : NNReal) : ℝ) ≤
          (Real.toNNReal τ : ℝ) := by
      exact_mod_cast hbadNN
    simpa [FDist.prob, Real.toNNReal_of_nonneg hτ_nonneg] using hbad_coe
  have hcond_bad :
      (μ.cond W hW).prob (fun rv => ¬ H rv) ≤ 5 * β ^ 2 := by
    rw [FDist.cond_prob_eq]
    calc
      μ.prob (fun a => W a ∧ ¬ H a) / μ.prob W
          ≤ τ / μ.prob W := by
            exact div_le_div_of_nonneg_right hbad_real (le_of_lt (by simpa [hWprob] using hp_pos))
      _ = 5 * β ^ 2 := by
            rw [hWprob]
            dsimp [τ]
            field_simp [ne_of_gt hp_pos]
  have hfive : 5 * β ^ 2 < 1 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18), hβ, hsmall]
  have hcond_not_lt_one :
      (μ.cond W hW).prob (fun rv => ¬ H rv) < 1 :=
    lt_of_le_of_lt hcond_bad hfive
  have hcond_H_pos : 0 < (μ.cond W hW).prob H := by
    have hnot_eq := (μ.cond W hW).prob_not_eq_one_sub_prob H
    rw [hnot_eq] at hcond_not_lt_one
    linarith
  have hE_prob_pos : 0 < μ.prob (fun a => W a ∧ H a) := by
    have hcond_eq := FDist.cond_prob_eq μ W H hW
    rw [hcond_eq] at hcond_H_pos
    have hden : 0 < μ.prob W := by
      simpa [hWprob] using hp_pos
    have hmul := mul_lt_mul_of_pos_right hcond_H_pos hden
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
    have hprob_eq :
        @FDist.prob ((Fin n → E) × (Fin n → Bool)) _ μ
          (fun a => W a ∧ H a)
          (G.edgeRaoFullAliceHeavyEventDecidable n σ S τ) =
        @FDist.prob ((Fin n → E) × (Fin n → Bool)) _ μ
          (fun a => W a ∧ H a)
          (fun a => instDecidableAnd) := by
      exact
        @FDist.prob_congr ((Fin n → E) × (Fin n → Bool)) _ μ
          (fun a => W a ∧ H a)
          (fun a => W a ∧ H a)
          (G.edgeRaoFullAliceHeavyEventDecidable n σ S τ)
          (fun a => instDecidableAnd)
          (by
            intro a
            rfl)
    rw [hprob_eq]
    exact hmul
  have hE_ne_zero : μ.probNNReal (fun a => W a ∧ H a) ≠ 0 :=
    FDist.probNNReal_ne_zero_of_prob_pos μ (fun a => W a ∧ H a) hE_prob_pos
  change μ.probNNReal (fun rv => W rv ∧ H rv) ≠ 0
  exact hE_ne_zero

/-- The Rao heavy public-fiber subevent mass is nonzero at the standard threshold. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) ≠ 0 := by
  classical
  rw [G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_eq]
  exact G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS

omit [DecidableEq A] in
/-- The proposition that, for `τ ≥ 0` and every coordinate `i`, the probability of winning `S`
without the Bob-heavy event `edgeRaoRightHeavy` is at most `τ`.  It is a definition only and is
not proved.

The projection constraint controls Alice's selected tuple (`A = proj(B)`), so the right-endpoint
argument uses `edgeRaoRightAlice_heavy_bad_prob_le` instead. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightHeavyBadProbLeUnsupportedStatement
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ) : Prop :=
  0 ≤ τ →
    ∀ i : Fin n,
      (G.edgeRaoSource n).probNNReal
          (fun rv => G.rawWinsOn n σ S rv.1 ∧ ¬ G.edgeRaoRightHeavy n σ S τ i rv) ≤
        Real.toNNReal τ

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditioning further on Alice's heavy event changes the won-set source by at most the
non-heavy probability under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeft_conditionedSource_tv_heavySource_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoLeftHeavy n σ S τ i rv) ≠ 0) :
    FDist.tv
      (G.edgeRaoConditionedSource n σ S hS)
      (G.edgeRaoLeftHeavyConditionedSource n σ S τ i hH)
      ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoLeftHeavy n σ S τ i rv) := by
  classical
  unfold edgeRaoConditionedSource edgeRaoLeftHeavyConditionedSource
  exact
    FDist.tv_cond_subcondition_le
      (G.edgeRaoSource n)
      (fun rv => G.rawWinsOn n σ S rv.1)
      (fun rv => G.edgeRaoLeftHeavy n σ S τ i rv)
      (by
        rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
        exact hS)
      hH

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditioning further on Bob's heavy event changes the won-set source by at most the
non-heavy probability under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRight_conditionedSource_tv_heavySource_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightHeavy n σ S τ i rv) ≠ 0) :
    FDist.tv
      (G.edgeRaoConditionedSource n σ S hS)
      (G.edgeRaoRightHeavyConditionedSource n σ S τ i hH)
      ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoRightHeavy n σ S τ i rv) := by
  classical
  unfold edgeRaoConditionedSource edgeRaoRightHeavyConditionedSource
  exact
    FDist.tv_cond_subcondition_le
      (G.edgeRaoSource n)
      (fun rv => G.rawWinsOn n σ S rv.1)
      (fun rv => G.edgeRaoRightHeavy n σ S τ i rv)
      (by
        rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
        exact hS)
      hH

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditioning further on the right-endpoint Alice-heavy event changes the won-set source by at
most the non-heavy probability under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightAlice_conditionedSource_tv_heavySource_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (τ : ℝ) (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoRightAliceHeavy n σ S τ i rv) ≠ 0) :
    FDist.tv
      (G.edgeRaoConditionedSource n σ S hS)
      (G.edgeRaoRightAliceHeavyConditionedSource n σ S τ i hH)
      ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoRightAliceHeavy n σ S τ i rv) := by
  classical
  unfold edgeRaoConditionedSource edgeRaoRightAliceHeavyConditionedSource
  exact
    FDist.tv_cond_subcondition_le
      (G.edgeRaoSource n)
      (fun rv => G.rawWinsOn n σ S rv.1)
      (fun rv => G.edgeRaoRightAliceHeavy n σ S τ i rv)
      (by
        rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
        exact hS)
      hH

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Conditioning further on the full-public Alice-heavy event changes the won-set source by at
most the non-heavy probability under the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_tv_fullAliceHeavySource_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0) :
    FDist.tv
      (G.edgeRaoConditionedSource n σ S hS)
      (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH)
      ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let H : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.edgeRaoFullAliceHeavy n σ S τ rv
  have hW : (G.edgeRaoSource n).probNNReal W ≠ 0 := by
    dsimp [W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have htv := FDist.tv_cond_subcondition_le (G.edgeRaoSource n) W H hW (by
    convert hH using 1
    unfold FDist.probNNReal
    congr
    funext rv
    by_cases h : W rv ∧ H rv <;> simp [W, H, h])
  convert htv using 1
  · unfold edgeRaoConditionedSource edgeRaoFullAliceHeavyConditionedSource W H
    congr
  · unfold edgeRaoConditionedSource W H
    congr

omit [DecidableEq A] in
/-- Under the won-set source, the full-public Alice-heavy complement has probability at most
`5β²` at Rao's threshold. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_conditioned_nonheavy_prob_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (G.edgeRaoConditionedSource n σ S hS).prob
        (fun rv =>
          ¬ G.edgeRaoFullAliceHeavy n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≤
      5 * β ^ 2 := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let H : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    G.edgeRaoFullAliceHeavy n σ S τ
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hp_pos : 0 < G.rawWinsOnProb n σ S :=
    G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hWprob : μ.prob W = G.rawWinsOnProb n σ S := by
    dsimp [μ, W, FDist.prob, rawWinsOnProb]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
  have hτ_nonneg : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have hbadNN :
      μ.probNNReal (fun rv => W rv ∧ ¬ H rv) ≤ Real.toNNReal τ := by
    simpa [μ, W, H, τ] using
      G.edgeRaoFullAlice_heavy_bad_prob_le n σ S hτ_nonneg
  have hbad_real :
      μ.prob (fun rv => W rv ∧ ¬ H rv) ≤ τ := by
    have hbad_coe :
        ((μ.probNNReal (fun rv => W rv ∧ ¬ H rv) : NNReal) : ℝ) ≤
          (Real.toNNReal τ : ℝ) := by
      exact_mod_cast hbadNN
    simpa [FDist.prob, Real.toNNReal_of_nonneg hτ_nonneg] using hbad_coe
  unfold edgeRaoConditionedSource
  rw [FDist.cond_prob_eq]
  calc
    μ.prob (fun a => W a ∧ ¬ H a) / μ.prob W
        ≤ τ / μ.prob W := by
          exact div_le_div_of_nonneg_right hbad_real (le_of_lt (by simpa [hWprob] using hp_pos))
    _ = 5 * β ^ 2 := by
          rw [hWprob]
          dsimp [τ]
          field_simp [ne_of_gt hp_pos]

omit [DecidableEq A] in
/-- Under the won-set source, the full-public Alice-heavy event has probability at least
`1 - 5β²` at Rao's threshold. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_conditioned_heavy_prob_ge
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    1 - 5 * β ^ 2 ≤
      (G.edgeRaoConditionedSource n σ S hS).prob
        (fun rv =>
          G.edgeRaoFullAliceHeavy n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) := by
  classical
  have hbad :=
    G.edgeRaoFullAlice_conditioned_nonheavy_prob_le n σ S hβ hS
  have hsplit :=
    (G.edgeRaoConditionedSource n σ S hS).prob_not_eq_one_sub_prob
      (fun rv =>
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
  linarith

omit [DecidableEq A] in
/-- Quantitative lower bound for Rao's fixed event `W_S ∩ H` under the unconditioned source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_heavy_event_prob_ge
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S ≤
      (G.edgeRaoSource n).prob
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) := by
  classical
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) := G.edgeRaoSource n
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let H : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    G.edgeRaoFullAliceHeavy n σ S
      (5 * β ^ 2 * G.rawWinsOnProb n σ S)
  let : DecidablePred (fun rv => W rv ∧ H rv) := by
    classical
    exact Classical.decPred _
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hWprob : μ.prob W = G.rawWinsOnProb n σ S := by
    dsimp [μ, W, FDist.prob, rawWinsOnProb]
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
  have hcond :=
    G.edgeRaoFullAlice_conditioned_heavy_prob_ge n σ S hβ hS
  have hcond_eq := FDist.cond_prob_eq μ W H hW
  have hW_nonneg : 0 ≤ μ.prob W := FDist.prob_nonneg μ W
  have hmain :
      (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S ≤
        μ.prob (fun a => W a ∧ H a) := by
    calc
      (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S
          = (1 - 5 * β ^ 2) * μ.prob W := by rw [hWprob]
      _ ≤ (μ.cond W hW).prob H * μ.prob W := by
            exact mul_le_mul_of_nonneg_right hcond hW_nonneg
      _ = μ.prob (fun a => W a ∧ H a) := by
            rw [hcond_eq]
            field_simp [show μ.prob W ≠ 0 by
              exact fun hzero => hW (by simpa [FDist.prob] using hzero)]
            unfold FDist.prob FDist.probNNReal
            congr 1
            refine Finset.sum_congr rfl ?_
            intro a _ha
            by_cases ha : W a ∧ H a <;> simp [ha]
  simpa [μ, W, H] using hmain

/-- The heavy full-public Alice subevent has the event-mass lower bound needed by the
public-fiber small-support theorem. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S ≤
      FDist.publicFiberEventMass
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) := by
  classical
  rw [G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_eq]
  exact G.edgeRaoFullAlice_heavy_event_prob_ge n σ S hβ hS

/-- The discarded mass in the full-public Alice-heavy subevent transfer is at most `5β²`.

This is the public-fiber version of Rao's estimate `Pr[H | W_S] ≥ 1 - 5β²`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_heavy_discard_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    let η : FDist (EdgeRaoFullR G n) :=
      (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
    let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      G.edgeRaoFullAliceRawEventFiberMass n σ S
    let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      G.edgeRaoFullAliceHeavyEventFiberMass n σ S
        (5 * β ^ 2 * G.rawWinsOnProb n σ S)
    1 - FDist.publicFiberEventMass η mH / FDist.publicFiberEventMass η mW ≤
      5 * β ^ 2 := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    G.edgeRaoFullAliceRawEventFiberMass n σ S
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    G.edgeRaoFullAliceHeavyEventFiberMass n σ S
      (5 * β ^ 2 * G.rawWinsOnProb n σ S)
  have hp_pos : 0 < G.rawWinsOnProb n σ S :=
    G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hraw :
      FDist.publicFiberEventMass η mW = G.rawWinsOnProb n σ S := by
    simpa [η, mW, edgeRaoFullAliceRawEventFiberMass] using
      G.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMass_eq n σ S
  have hheavy :
      (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S ≤
        FDist.publicFiberEventMass η mH := by
    simpa [η, mH, edgeRaoFullAliceHeavyEventFiberMass] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge n σ S hβ hS
  have hratio :
      1 - 5 * β ^ 2 ≤
        FDist.publicFiberEventMass η mH / FDist.publicFiberEventMass η mW := by
    rw [hraw]
    field_simp [ne_of_gt hp_pos]
    exact hheavy
  linarith

/-- Density form of the heavy public-fiber event-mass lower bound.  This is the Rao input that
turns a won-set density lower bound into a lower bound for the heavy fixed event. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_scaled_dense
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    (1 - 5 * β ^ 2) *
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
      FDist.publicFiberEventMass
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) := by
  classical
  have hcoef : 0 ≤ 1 - 5 * β ^ 2 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18)]
  have hscaled :
      (1 - 5 * β ^ 2) *
          pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        (1 - 5 * β ^ 2) * G.rawWinsOnProb n σ S := by
    exact mul_le_mul_of_nonneg_left hdense hcoef
  exact le_trans hscaled
    (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge n σ S hβ hS)

/-- Pure `2^{-d}` form of the heavy public-fiber event-mass lower bound, with
`d = β² |outside| + 1`.  The extra `+1` absorbs the factor `1 - 5β²` under Rao's small-`β`
assumption. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_pow2_density
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    pow2 (-(β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1)) ≤
      FDist.publicFiberEventMass
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) := by
  classical
  let m : ℝ := ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
  have hcoef : (1 / 2 : ℝ) ≤ 1 - 5 * β ^ 2 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18)]
  have hpow :
      pow2 (-(β ^ 2 * m + 1)) = (1 / 2 : ℝ) * pow2 (-(β ^ 2) * m) := by
    rw [show -(β ^ 2 * m + 1) = -(β ^ 2 * m) + (-1 : ℝ) by ring]
    unfold pow2
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp [Real.rpow_neg_one]
    ring
  have hscaled :
      pow2 (-(β ^ 2 * m + 1)) ≤
        (1 - 5 * β ^ 2) * pow2 (-(β ^ 2) * m) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hcoef (pow2_nonneg (-(β ^ 2) * m))
  exact le_trans (by simpa [m] using hscaled)
    (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_scaled_dense
      n σ S hβ hsmall hS hdense)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's size hypothesis forces at least one coordinate outside `S`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoOutside_nonempty_of_log_size {n : ℕ}
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) :
    ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
  have hfive_pos : 0 < 5 * β ^ 2 := by positivity
  have hden_pos : 0 < 2 * β ^ 2 := by positivity
  have hquarter : 5 * β ^ 2 < (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18)]
  have hfour_lt_inv : (4 : ℝ) < (5 * β ^ 2)⁻¹ := by
    have hmul : 4 * (5 * β ^ 2) < 1 := by nlinarith
    calc
      (4 : ℝ) = 4 * (5 * β ^ 2) / (5 * β ^ 2) := by
        field_simp [ne_of_gt hfive_pos]
      _ < 1 / (5 * β ^ 2) := by
        exact div_lt_div_of_pos_right hmul hfive_pos
      _ = (5 * β ^ 2)⁻¹ := by ring
  have hlog_ge_two : (2 : ℝ) ≤ log2 ((5 * β ^ 2)⁻¹) := by
    have hpow2_two : pow2 2 = (4 : ℝ) := by norm_num [pow2]
    calc
      (2 : ℝ) = log2 (pow2 2) := by simp
      _ ≤ log2 ((5 * β ^ 2)⁻¹) := by
        exact log2_le_log2 (pow2_pos 2) (by rw [hpow2_two]; exact le_of_lt hfour_lt_inv)
  have hnumer_pos : 0 < log2 ((5 * β ^ 2)⁻¹) := by linarith
  have hratio_pos : 0 < log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) :=
    div_pos hnumer_pos hden_pos
  have hcard_real : 0 < ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) :=
    lt_of_lt_of_le hratio_pos hsize
  have hcard_nat : 0 < ((Finset.univ : Finset (Fin n)) \ S).card := by
    exact_mod_cast hcard_real
  exact Finset.card_pos.mp hcard_nat

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Rao's size and density assumptions imply the logarithmic budget needed by the public-fiber
small-support theorem.  The support cost is
`log₂ ((5β² Pr[W_S])⁻¹)` and the event-density cost uses
`d = β² |outside| + 1`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_logBudget_le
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
    log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) +
        (β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1) ≤
      (12 * β) ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
  classical
  let m : ℝ := ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
  let p : ℝ := G.rawWinsOnProb n σ S
  have hp_pos : 0 < p := by
    dsimp [p]
    exact G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hβsq_pos : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hfive_pos : 0 < 5 * β ^ 2 := by positivity
  have hden_pos : 0 < 2 * β ^ 2 := by positivity
  have hlogp :
      log2 p⁻¹ ≤ β ^ 2 * m := by
    dsimp [p, m]
    exact log2_inv_le_of_pow2_neg_le
      (G.rawWinsOnProb_pos_of_ne_zero n σ S hS)
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hdense)
  have hlog_mul :
      log2 ((5 * β ^ 2 * p)⁻¹) =
        log2 ((5 * β ^ 2)⁻¹) + log2 p⁻¹ := by
    rw [log2_inv, log2_inv, log2_inv]
    rw [log2_mul (ne_of_gt hfive_pos) (ne_of_gt hp_pos)]
    ring
  have hlog_size :
      log2 ((5 * β ^ 2)⁻¹) ≤ 2 * β ^ 2 * m := by
    have hmul :=
      mul_le_mul_of_nonneg_right (by simpa [m] using hsize) (le_of_lt hden_pos)
    have hleft :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) * (2 * β ^ 2) =
          log2 ((5 * β ^ 2)⁻¹) := by
      field_simp [ne_of_gt hden_pos]
    nlinarith
  have hlog_support :
      log2 ((5 * β ^ 2 * p)⁻¹) ≤ 3 * β ^ 2 * m := by
    rw [hlog_mul]
    nlinarith
  have hquarter : 5 * β ^ 2 < (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (β - (1 : ℝ) / 18)]
  have hfour_lt_inv : (4 : ℝ) < (5 * β ^ 2)⁻¹ := by
    have hmul : 4 * (5 * β ^ 2) < 1 := by nlinarith
    calc
      (4 : ℝ) = 4 * (5 * β ^ 2) / (5 * β ^ 2) := by
        field_simp [ne_of_gt hfive_pos]
      _ < 1 / (5 * β ^ 2) := by
        exact div_lt_div_of_pos_right hmul hfive_pos
      _ = (5 * β ^ 2)⁻¹ := by ring
  have hlog_ge_two : (2 : ℝ) ≤ log2 ((5 * β ^ 2)⁻¹) := by
    have hpow2_two : pow2 2 = (4 : ℝ) := by norm_num [pow2]
    calc
      (2 : ℝ) = log2 (pow2 2) := by simp
      _ ≤ log2 ((5 * β ^ 2)⁻¹) := by
        exact log2_le_log2 (pow2_pos 2) (by rw [hpow2_two]; exact le_of_lt hfour_lt_inv)
  have hβm_ge_one : 1 ≤ β ^ 2 * m := by
    have htwo_le : (2 : ℝ) ≤ 2 * β ^ 2 * m :=
      le_trans hlog_ge_two hlog_size
    nlinarith
  calc
    log2 ((5 * β ^ 2 * p)⁻¹) + (β ^ 2 * m + 1)
        ≤ 3 * β ^ 2 * m + (β ^ 2 * m + 1) := by
          linarith
    _ ≤ (12 * β) ^ 2 * m := by
          nlinarith

/-- Rao's full-public Alice-heavy event has the posterior logarithmic conditioning cost required
by the fixed-event small-support tensorization theorem. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiberPosteriorLogCost_le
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
    FDist.publicFiberPosteriorLogCost
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)) ≤
      (12 * β) ^ 2 *
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let hcost : ℝ := log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹)
  let d : ℝ :=
    β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hsupport :
      ∀ r : EdgeRaoFullR G n,
        (Fintype.card {a : Fin n → Option A // mH r a ≠ 0} : ℝ) ≤ pow2 hcost := by
    intro r
    change
      (Fintype.card
        {a : Fin n → Option A //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            r a ≠ 0} : ℝ) ≤
        pow2 (log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹))
    exact
      G.edgeRaoFullAlice_publicEventFiberMass_support_card_le_pow2_log2_inv
        n σ S hβ hS r
  have hprob :
      pow2 (-d) ≤ FDist.publicFiberEventMass η mH := by
    simpa [η, Rvar, Avar, W, mH, d, mul_comm, mul_left_comm, mul_assoc] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_pow2_density
        n σ S hβ hsmall hS hdense
  have hEpos : 0 < FDist.publicFiberEventMass η mH :=
    lt_of_lt_of_le (pow2_pos (-d)) hprob
  have hlog :
      FDist.publicFiberPosteriorLogCost η mH ≤ hcost + d :=
    FDist.publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
      η mH hm hEpos hsupport hprob
  have hbudget :
      hcost + d ≤
        (12 * β) ^ 2 *
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    change
      log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) +
          (β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1) ≤
        (12 * β) ^ 2 *
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
    exact
      G.edgeRaoFullAlice_publicFiber_logBudget_le n σ S hβ hsmall hS hsize hdense
  exact le_trans (by simpa [η, Rvar, Avar, W, mH] using hlog) hbudget

/-- Rao's Alice-heavy public fibers satisfy the averaged tensorization conclusion once the
fixed-positive-fiber TV estimate has been proved.

This specializes the finite public-fiber tensorization theorem to the outside-coordinate heavy
event.  It supplies the support, density, and log-budget estimates, leaving the fixed-fiber
comparison as the hypothesis `hfiber`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_kernel_tv_avg_le_of_fiber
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
    {α : Type*} [Fintype α]
    (K L :
      {x : EdgeRaoFullR G n × (Fin n → Option A) //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (hfiber :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
              log2
                (((FDist.publicEventFiberMass
                  (G.edgeRaoSource n)
                  (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
                  (G.edgeRaoSelectedAlice n σ S)
                  (fun rv =>
                    G.rawWinsOn n σ S rv.1 ∧
                      G.edgeRaoFullAliceHeavy n σ S
                        (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    ((∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
      FDist.tv
        ((FDist.publicFiberPosterior
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (K x i).map fun a => (x, a))
        ((FDist.publicFiberPosterior
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (L x i).map fun a => (x, a))) /
        (Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ)) ≤
      12 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hE : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I] using Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hcard :
      (Fintype.card I : ℝ) =
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hβ12 : 0 ≤ 12 * β := by
    nlinarith
  have hbudget :
      FDist.publicFiberPosteriorLogCost η mH ≤ (12 * β) ^ 2 * (Fintype.card I : ℝ) := by
    rw [hcard]
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicFiberPosteriorLogCost_le n σ S hβ hsmall hS hsize hdense
  have hmain :=
    FDist.mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype
      (η := η) (m := mH) hE hm (K := K) (L := L)
      (hι := hIne) (hβ := hβ12) hfiber hbudget
  simpa [η, Rvar, Avar, W, mH, I] using hmain

/-- Full-support version of `edgeRaoFullAlice_publicFiber_kernel_tv_avg_le_of_fiber`.

This removes the active positive-fiber subtype from the conclusion, at the cost of requiring the
full kernels to agree with the active kernels on positive heavy public-answer fibers. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber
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
    {α : Type*} [Fintype α]
    (K L :
      {x : EdgeRaoFullR G n × (Fin n → Option A) //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull :
      EdgeRaoFullR G n × (Fin n → Option A) →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (hK :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Kfull x.1 i = K x i)
    (hL :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Lfull x.1 i = L x i)
    (hfiber :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
              log2
                (((FDist.publicEventFiberMass
                  (G.edgeRaoSource n)
                  (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
                  (G.edgeRaoSelectedAlice n σ S)
                  (fun rv =>
                    G.rawWinsOn n σ S rv.1 ∧
                      G.edgeRaoFullAliceHeavy n σ S
                        (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    ((∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
      FDist.tv
        ((FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (Kfull x i).map fun a => (x, a))
        ((FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv))
          (G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)).bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ)) ≤
      12 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let W : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv =>
      G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar W
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hE : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar W r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I] using Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hcard :
      (Fintype.card I : ℝ) =
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hβ12 : 0 ≤ 12 * β := by
    nlinarith
  have hbudget :
      FDist.publicFiberPosteriorLogCost η mH ≤ (12 * β) ^ 2 * (Fintype.card I : ℝ) := by
    rw [hcard]
    simpa [η, Rvar, Avar, W, mH] using
      G.edgeRaoFullAlice_publicFiberPosteriorLogCost_le n σ S hβ hsmall hS hsize hdense
  have hmain :=
    FDist.mixed_publicFiber_full_kernel_tv_avg_le_of_posteriorLogCost_fintype
      (η := η) (m := mH) hE hm (K := K) (L := L)
      (Kfull := Kfull) (Lfull := Lfull) hK hL
      (hι := hIne) (hβ := hβ12) hfiber hbudget
  simpa [η, Rvar, Avar, W, mH, I] using hmain

/-- Full-event version of the Rao public-fiber tensorization theorem.

This is the Corollary-27 shape: the conclusion is under the raw won-set event `W_S`, while the
small-support proof is run on the dominated Alice-heavy subevent.  The price of returning from
the heavy subposterior to the full `W_S` posterior is kept explicit as a discarded-mass term. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber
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
    (hW :
      FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoFullAliceRawEventFiberMass n σ S) ≠ 0)
    {α : Type*} [Fintype α]
    (K L :
      {x : EdgeRaoFullR G n × (Fin n → Option A) //
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
          x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull :
      EdgeRaoFullR G n × (Fin n → Option A) →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (hK :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Kfull x.1 i = K x i)
    (hL :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        ∀ i, Lfull x.1 i = L x i)
    (hfiber :
      ∀ x :
        {x : EdgeRaoFullR G n × (Fin n → Option A) //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
              log2
                (((FDist.publicEventFiberMass
                  (G.edgeRaoSource n)
                  (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
                  (G.edgeRaoSelectedAlice n σ S)
                  (fun rv =>
                    G.rawWinsOn n σ S rv.1 ∧
                      G.edgeRaoFullAliceHeavy n σ S
                        (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    let η : FDist (EdgeRaoFullR G n) :=
      (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
    let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      G.edgeRaoFullAliceRawEventFiberMass n σ S
    let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      G.edgeRaoFullAliceHeavyEventFiberMass n σ S
        (5 * β ^ 2 * G.rawWinsOnProb n σ S)
    let postW : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull η mW hW
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    ((∑ i : I,
      FDist.tv
        (postW.bind fun x => (Kfull x i).map fun a => (x, a))
        (postW.bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card I : ℝ)) ≤
      12 * β + 2 * (1 - FDist.publicFiberEventMass η mH /
        FDist.publicFiberEventMass η mW) := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Rvar : ((Fin n → E) × (Fin n → Bool)) → EdgeRaoFullR G n :=
    fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let Avar : ((Fin n → E) × (Fin n → Bool)) → Fin n → Option A :=
    G.edgeRaoSelectedAlice n σ S
  let Wraw : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let Wheavy : ((Fin n → E) × (Fin n → Bool)) → Prop :=
    fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv
  let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar Wraw
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass (G.edgeRaoSource n) Rvar Avar Wheavy
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let hcost : ℝ := log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹)
  let d : ℝ :=
    β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1
  have hE : FDist.publicFiberEventMassNNReal η mW ≠ 0 := by
    simpa [η, Rvar, Avar, Wraw, mW, edgeRaoFullAliceRawEventFiberMass] using hW
  have hE' : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, Rvar, Avar, Wheavy, mH, τ] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm_le : ∀ r a, mH r a ≤ mW r a := by
    intro r a
    simpa [Rvar, Avar, Wraw, Wheavy, mW, mH, τ] using
      G.edgeRaoFullAlice_publicEventFiberMass_le_rawWins n σ S τ r a
  have hmH : ∀ r a, (mH r a : ℝ) ≤ 1 := by
    intro r a
    exact FDist.publicEventFiberMass_le_one (G.edgeRaoSource n) Rvar Avar Wheavy r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I] using Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hcard :
      (Fintype.card I : ℝ) =
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hβ12 : 0 ≤ 12 * β := by
    nlinarith
  have hsupport :
      ∀ r : EdgeRaoFullR G n,
        (Fintype.card {a : Fin n → Option A // mH r a ≠ 0} : ℝ) ≤ pow2 hcost := by
    intro r
    change
      (Fintype.card
        {a : Fin n → Option A //
          FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv =>
              G.rawWinsOn n σ S rv.1 ∧
                G.edgeRaoFullAliceHeavy n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
            r a ≠ 0} : ℝ) ≤
        pow2 (log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹))
    exact
      G.edgeRaoFullAlice_publicEventFiberMass_support_card_le_pow2_log2_inv
        n σ S hβ hS r
  have hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η mH := by
    simpa [η, Rvar, Avar, Wheavy, mH, d, τ, mul_comm, mul_left_comm, mul_assoc] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMass_ge_pow2_density
        n σ S hβ hsmall hS hdense
  have hbudget : hcost + d ≤ (12 * β) ^ 2 * (Fintype.card I : ℝ) := by
    rw [hcard]
    change
      log2 ((5 * β ^ 2 * G.rawWinsOnProb n σ S)⁻¹) +
          (β ^ 2 * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ) + 1) ≤
        (12 * β) ^ 2 *
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)
    exact G.edgeRaoFullAlice_publicFiber_logBudget_le n σ S hβ hsmall hS hsize hdense
  have hmain :=
    FDist.mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_subevent_fintype
      (η := η) (m := mW) (m' := mH) hE hE' hm_le hmH
      (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
      (h := hcost) (d := d) (β := 12 * β)
      (hι := hIne) hβ12 hsupport hprob hbudget hfiber hK hL
  simpa [η, Rvar, Avar, Wraw, Wheavy, mW, mH, I, τ, hcost, d,
    edgeRaoFullAliceRawEventFiberMass, edgeRaoFullAliceHeavyEventFiberMass] using hmain

/-- Rao Corollary 27 specialized to the full-public Alice-heavy event.

After fixing the full public value `R` and Alice's selected answer tuple `A`, the hidden edge
vector is a product law conditioned on the fixed win/answer event.  Tensorization therefore
controls, on average over outside coordinates, the true target-edge fiber over `(R,A)` by the
unconditioned one-coordinate product fiber determined only by the public coordinate of `R`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_publicFiber_targetEdge_productTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using hH)
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          dsimp [τ]
          simpa [τ] using
            G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
              n σ S hβ hsmall hS)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
      fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
    let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
      fun x i =>
        ((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
    ((∑ i : I,
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e => (x, e))
        (post.bind fun x => (Lfull x i).map fun e => (x, e))) /
        (Fintype.card I : ℝ)) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv =>
        G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
  let K : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Kfull x.1 i
  let L : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Lfull x.1 i
  have hfiber :
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹)) := by
    intro x
    rcases x with ⟨⟨r, a⟩, ha⟩
    have hlocal :=
      G.edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edge_tv_sum_le_pi
        n σ S τ (by simpa [τ] using hH) r a (by
          simpa [mH, τ] using ha)
    simpa [μ, Xvar, mH, I, K, L, Kfull, Lfull] using hlocal
  simpa [τ, μ, Xvar, mH, I, K, L, Kfull, Lfull] using
    G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber
      n σ S hβ hsmall hS hsize hdense
      (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
      (by intro x i; rfl)
      (by intro x i; rfl)
      hfiber

/-- Projected Rao Corollary 27 output for the mask-retaining `(E_i, A, R_{-i})` variable.

The true side is the heavy-source joint law of `(E_i, A, R_{-i})`.  The comparison side keeps the
same heavy public posterior over `(R,A)` and samples the target edge from the coordinate product
kernel determined by the full public transcript before forgetting the target-side public datum.
This is the Corollary 27 tensorization step after the deterministic projection
`(R,A) ↦ (A,R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_arMinus_productTargetTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using hH)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          dsimp [τ]
          simpa [τ] using
            G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
              n σ S hβ hsmall hS)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i.1 x)
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        dsimp [τ]
        simpa [τ] using
          G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
  let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    post.bind fun x => (Lfull x i).map fun e =>
      (e, G.edgeRaoARMinusOfFullPublic S i.1 x)
  have hfull :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e => (x, e))
          (post.bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [τ, μ, Xvar, post, I, Kfull, Lfull] using
      G.avgOutside_edgeRaoFullAliceHeavy_publicFiber_targetEdge_productTv_le
        n σ S hβ hsmall hS hsize hdense hH
  have hmapped :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
        (Lprod i)
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e => (x, e))
        (post.bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv, Lprod]
      exact FDist.tv_bind_kernel_map_le_packed
        post (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e => (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i := by
      exact Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 12 * β := by
            simpa [mappedTv, packedTv] using hfull
  have htrue :
      ∀ i : I,
        post.bind (fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
          μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoARMinusVar n σ S i.1 rv) := by
    intro i
    simpa [post, Kfull, μ, Xvar, τ] using
      G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_trueTarget_map_arMinus_eq
        n σ S τ (by simpa [τ] using hH) i.1
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [htrue i]
    _ ≤ 12 * β := hmapped

/-- Rao Corollary 27 specialized to the printed `(E_i, A, R_{-i})` variable, where `R_{-i}`
also omits the target mask bit `V_i`.

This is a data-processing consequence of
`avgOutside_edgeRaoFullAliceHeavy_arMinus_productTargetTv_le`: erase the target mask from both
the true and product-target laws. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_paperARMinus_productTargetTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using hH)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          simpa [τ] using hH)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
      post.bind fun x =>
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
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let LprodOld : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)
  let LprodPaper : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)
  have hold :
      ((∑ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [τ, μ, post, I, LprodOld] using
      G.avgOutside_edgeRaoFullAliceHeavy_arMinus_productTargetTv_le
        n σ S hβ hsmall hS hsize hdense hH
  have hpoint :
      ∀ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (LprodPaper i) ≤
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i) := by
    intro i
    let φ :
        E × ((Fin n → Option A) × EdgeRaoR G n) →
          E × ((Fin n → Option A) × EdgeRaoR G n) :=
      fun z => (z.1, (z.2.1, G.edgeRaoRDropTargetMask i.1 z.2.2))
    let Pold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
        G.edgeRaoARMinusVar n σ S i.1 rv)
    let Ppaper : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
        G.edgeRaoPaperARMinusVar n σ S i.1 rv)
    have hP : Pold.map φ = Ppaper := by
      dsimp [Pold, Ppaper, φ]
      rw [FDist.map_map]
      rfl
    have hQ : (LprodOld i).map φ = LprodPaper i := by
      dsimp [LprodOld, LprodPaper, φ]
      rw [FDist.map_bind]
      congr
      funext x
      rw [FDist.map_map]
      rfl
    calc
      FDist.tv Ppaper (LprodPaper i) =
          FDist.tv (Pold.map φ) ((LprodOld i).map φ) := by
            rw [hP, hQ]
      _ ≤ FDist.tv Pold (LprodOld i) := by
            exact FDist.tv_map_le Pold (LprodOld i) φ
  have hsum :
      (∑ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (LprodPaper i)) ≤
        ∑ i : I,
          FDist.tv
            (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoARMinusVar n σ S i.1 rv))
            (LprodOld i) := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        (LprodPaper i)) /
        (Fintype.card I : ℝ) ≤
      (∑ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i)) /
          (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ 12 * β := hold

/-- Version of the product-target comparison with the target mask bit `V_i` explicit.

Rao's proof of Claim 30 conditions the Corollary 27 comparison on `V_i = 0` or `V_i = 1`.
This theorem keeps `V_i` as an explicit first component while the accompanying
`R_{-i}` variable has the target mask erased. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_branchPaperARMinus_productTargetTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using hH)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          simpa [τ] using hH)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    let Lprod : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      post.bind fun x =>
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
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let LprodOld : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)
  let LprodBranch : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hold :
      ((∑ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [τ, μ, post, I, LprodOld] using
      G.avgOutside_edgeRaoFullAliceHeavy_arMinus_productTargetTv_le
        n σ S hβ hsmall hS hsize hdense hH
  have hpoint :
      ∀ i : I,
        FDist.tv
          (μ.map fun rv =>
            ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
          (LprodBranch i) ≤
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i) := by
    intro i
    let φ :
        E × ((Fin n → Option A) × EdgeRaoR G n) →
          Bool × (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun z => (z.2.2.mask i.1, (z.1, (z.2.1, G.edgeRaoRDropTargetMask i.1 z.2.2)))
    let Pold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
        G.edgeRaoARMinusVar n σ S i.1 rv)
    let Pbranch : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
    have hP : Pold.map φ = Pbranch := by
      dsimp [Pold, Pbranch, φ]
      rw [FDist.map_map]
      rfl
    have hQ : (LprodOld i).map φ = LprodBranch i := by
      dsimp [LprodOld, LprodBranch, φ]
      rw [FDist.map_bind]
      congr
      funext x
      rw [FDist.map_map]
      rfl
    calc
      FDist.tv Pbranch (LprodBranch i) =
          FDist.tv (Pold.map φ) ((LprodOld i).map φ) := by
            rw [hP, hQ]
      _ ≤ FDist.tv Pold (LprodOld i) := by
            exact FDist.tv_map_le Pold (LprodOld i) φ
  have hsum :
      (∑ i : I,
        FDist.tv
          (μ.map fun rv =>
            ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
          (LprodBranch i)) ≤
        ∑ i : I,
          FDist.tv
            (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoARMinusVar n σ S i.1 rv))
            (LprodOld i) := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
        (LprodBranch i)) /
        (Fintype.card I : ℝ) ≤
      (∑ i : I,
        FDist.tv
          (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoARMinusVar n σ S i.1 rv))
          (LprodOld i)) /
          (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ 12 * β := hold

/-- The true and product-target laws with explicit `V_i` have the same `V_i` marginal.

This is the equality needed to rewrite their joint TV as a `V_i`-marginal-weighted sum of
conditional TVs. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_branchPaperARMinus_productTarget_fst_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
          (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv))
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    P.map Prod.fst = Q.map Prod.fst := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let Pold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    μ.map fun rv => (edgeRaoTargetEdge (E := E) i rv,
      G.edgeRaoARMinusVar n σ S i rv)
  let Qold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  let P : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
        (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv))
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hP : P.map Prod.fst = Pold.map fun z => z.2.2.mask i := by
    dsimp [P, Pold]
    rw [FDist.map_map, FDist.map_map]
  have hQ : Q.map Prod.fst = Qold.map fun z => z.2.2.mask i := by
    dsimp [Q, Qold]
    rw [FDist.map_bind, FDist.map_bind]
    congr
    funext x
    rw [FDist.map_map, FDist.map_map]
  change P.map Prod.fst = Q.map Prod.fst
  rw [hP, hQ]
  apply FDist.ext
  intro b
  rw [FDist.map_apply, FDist.map_apply]
  let BranchAR : ((Fin n → Option A) × EdgeRaoR G n) → Prop :=
    fun ζ => ζ.2.mask i = b
  let BranchOld : E × ((Fin n → Option A) × EdgeRaoR G n) → Prop :=
    fun z => BranchAR z.2
  have hPmap : Pold.map Prod.snd = μ.map (G.edgeRaoARMinusVar n σ S i) := by
    dsimp [Pold]
    rw [FDist.map_map]
  have hQmap : Qold.map Prod.snd = μ.map (G.edgeRaoARMinusVar n σ S i) := by
    calc
      Qold.map Prod.snd =
        post.bind fun x =>
          ((((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
                (e, G.edgeRaoARMinusOfFullPublic S i x)).map Prod.snd := by
          dsimp [Qold]
          rw [FDist.map_bind]
      _ =
        post.bind fun x =>
          ((((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
              (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun _e =>
                G.edgeRaoARMinusOfFullPublic S i x) := by
          congr
          funext x
          rw [FDist.map_map]
      _ =
        post.bind fun x => FDist.pure (G.edgeRaoARMinusOfFullPublic S i x) := by
          congr
          funext x
          rw [FDist.map_const]
      _ =
        post.map (G.edgeRaoARMinusOfFullPublic S i) := by
          rw [FDist.bind_pure_comp]
      _ =
        μ.map (G.edgeRaoARMinusVar n σ S i) := by
          simpa [post, μ] using
            G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_map_arMinusOfFullPublic_eq
              n σ S τ hH i
  have hmask :
      Pold.prob BranchOld = Qold.prob BranchOld := by
    calc
      Pold.prob BranchOld = (Pold.map Prod.snd).prob BranchAR := by
        symm
        rw [FDist.prob_map_preimage]
      _ = (Qold.map Prod.snd).prob BranchAR := by
        rw [hPmap, hQmap]
      _ = Qold.prob BranchOld := by
        symm
        rw [FDist.prob_map_preimage]
  change Pold.probNNReal BranchOld = Qold.probNNReal BranchOld
  apply NNReal.coe_injective
  simpa [FDist.prob] using hmask

/-- Form of the product-target comparison weighted over the values of `V_i`.

This is the finite version of Rao's conditioning-on-`V_i` step before replacing `V_i`-weighted
control by separate left/right endpoint displays. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_branchPaperARMinus_fiberTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using hH)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          simpa [τ] using hH)
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I,
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have htv :
      ((∑ i : I, FDist.tv (P i) (Q i)) / (Fintype.card I : ℝ)) ≤ 12 * β := by
    simpa [τ, μ, post, I, P, Q] using
      G.avgOutside_edgeRaoFullAliceHeavy_branchPaperARMinus_productTargetTv_le
        n σ S hβ hsmall hS hsize hdense hH
  have hpoint :
      ∀ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) =
          FDist.tv (P i) (Q i) := by
    intro i
    have hfst :
        (P i).map Prod.fst = (Q i).map Prod.fst := by
      simpa [τ, μ, post, I, P, Q] using
        G.edgeRaoFullAliceHeavy_branchPaperARMinus_productTarget_fst_marginal_eq
          n σ S τ (by simpa [τ] using hH) i.1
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
    _ ≤ 12 * β := htv

/-- The product-target comparison law has the same `(A, R_{-i})` marginal as the true
heavy-source joint law.

This is the exact finite fact needed before Rao's conditioning on `V_i` in Claim 30: both
the true law and the product-target comparison law expose the same public AR-minus value, and
only differ in how the target hidden edge is sampled above that value. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_arMinus_productTarget_snd_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let Lprod : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i x)
    Lprod.map Prod.snd =
      μ.map (G.edgeRaoARMinusVar n σ S i) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let Lprod : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  calc
    Lprod.map Prod.snd =
      post.bind fun x =>
        ((((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i x)).map Prod.snd := by
        dsimp [Lprod]
        rw [FDist.map_bind]
    _ =
      post.bind fun x =>
        ((((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun _e =>
              G.edgeRaoARMinusOfFullPublic S i x) := by
        congr
        funext x
        rw [FDist.map_map]
    _ =
      post.bind fun x => FDist.pure (G.edgeRaoARMinusOfFullPublic S i x) := by
        congr
        funext x
        rw [FDist.map_const]
    _ =
      post.map (G.edgeRaoARMinusOfFullPublic S i) := by
        rw [FDist.bind_pure_comp]
    _ =
      μ.map (G.edgeRaoARMinusVar n σ S i) := by
        simpa [post, μ] using
          G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_map_arMinusOfFullPublic_eq
            n σ S τ hH i

/-- The true and product-target AR-minus laws give each value of `V_i` the same mass. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_arMinus_productTarget_mask_prob_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let P : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      μ.map fun rv => (edgeRaoTargetEdge (E := E) i rv,
        G.edgeRaoARMinusVar n σ S i rv)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let Q : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i x)
    P.prob (fun z => z.2.2.mask i = b) =
      Q.prob (fun z => z.2.2.mask i = b) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let P : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    μ.map fun rv => (edgeRaoTargetEdge (E := E) i rv,
      G.edgeRaoARMinusVar n σ S i rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let Q : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  let Branch : ((Fin n → Option A) × EdgeRaoR G n) → Prop :=
    fun ζ => ζ.2.mask i = b
  have hPmap : P.map Prod.snd = μ.map (G.edgeRaoARMinusVar n σ S i) := by
    dsimp [P]
    rw [FDist.map_map]
  have hQmap : Q.map Prod.snd = μ.map (G.edgeRaoARMinusVar n σ S i) := by
    simpa [μ, post, Q] using
      G.edgeRaoFullAliceHeavy_arMinus_productTarget_snd_marginal_eq
        n σ S τ hH i
  calc
    P.prob (fun z => z.2.2.mask i = b) =
      (P.map Prod.snd).prob Branch := by
        symm
        rw [FDist.prob_map_preimage]
    _ =
      (Q.map Prod.snd).prob Branch := by
        rw [hPmap, hQmap]
    _ =
      Q.prob (fun z => z.2.2.mask i = b) := by
        symm
        rw [FDist.prob_map_preimage]

/-- Conditioning the product-target comparison on a value of the target mask bit costs the inverse
of its mass.  This is the application of Proposition 12 (conditioning close distributions) before
identifying the two values with Rao's left and right endpoint displays. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_arMinus_productTarget_condMask_tv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let P : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      μ.map fun rv => (edgeRaoTargetEdge (E := E) i rv,
        G.edgeRaoARMinusVar n σ S i rv)
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let Q : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i x)
    ∀ hbranch : 0 < P.prob (fun z => z.2.2.mask i = b),
      FDist.tv
          (P.cond (fun z => z.2.2.mask i = b)
            (FDist.probNNReal_ne_zero_of_prob_pos P _ hbranch))
          (Q.cond (fun z => z.2.2.mask i = b)
            (FDist.probNNReal_ne_zero_of_prob_pos Q _
              (by
                rw [← G.edgeRaoFullAliceHeavy_arMinus_productTarget_mask_prob_eq
                  n σ S τ hH i b]
                exact hbranch))) ≤
        (P.prob (fun z => z.2.2.mask i = b))⁻¹ * FDist.tv P Q := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let P : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    μ.map fun rv => (edgeRaoTargetEdge (E := E) i rv,
      G.edgeRaoARMinusVar n σ S i rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let Q : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  dsimp
  intro hbranch
  let Branch : E × ((Fin n → Option A) × EdgeRaoR G n) → Prop :=
    fun z => z.2.2.mask i = b
  have hprob :
      P.prob Branch = Q.prob Branch := by
    simpa [P, Q, Branch, μ, post] using
      G.edgeRaoFullAliceHeavy_arMinus_productTarget_mask_prob_eq
        n σ S τ hH i b
  exact
    FDist.tv_cond_eq_prob_le P Q Branch
      (FDist.probNNReal_ne_zero_of_prob_pos P Branch hbranch)
      (FDist.probNNReal_ne_zero_of_prob_pos Q Branch (by
        rw [← hprob]
        exact hbranch))
      (p := P.prob Branch)
      hbranch
      rfl
      (by rw [← hprob])

/-- Left endpoint fixed-event estimate from an averaged full-public target-edge fiber bound.

This is the averaged version of the fixed-event reduction: it avoids the stronger pointwise
`hfiber` assumption and asks exactly for the average full-public `(R,A)` target-edge comparison
of Rao's Corollary 27 / Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_avg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
        FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv => G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv))
          (by
            rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
            simpa [τ] using hH)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.left Xvar (G.left e)).map fun x => (x, e)
      ((∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.left Xvar (G.left e)).map fun x => (x, e)
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hpoint :
      ∀ i : I,
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by simpa [τ] using hH) i.1 ≤
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) := by
    intro i
    have hbridge :=
      G.edgeRaoFullAliceHeavy_arMinusCondFiberTv_le_publicFiber_target_fiberTv
        (C := X) n σ S τ (by simpa [τ] using hH) i.1 G.left
    simpa [edgeRaoFullAliceHeavyLeftARMinusTv, μ, Xvar, post, J] using hbridge
  have hsum :
      (∑ i : I,
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by simpa [τ] using hH) i.1) ≤
        ∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have havg_eq :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i)
  rw [show
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) =
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
              simpa [τ] using hH) i) by
        simp [τ]]
  rw [havg_eq]
  calc
    (∑ i : I,
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
          simpa [τ] using hH) i.1) /
        (Fintype.card I : ℝ) ≤
      (∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
        (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 12 * β := by
        simpa [τ, μ, Xvar, post, I, J] using havg

/-- Right endpoint fixed-event estimate from an averaged full-public target-edge fiber bound.

This is the symmetric Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_avg`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_publicFiber_target_avg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
        FDist.publicFiberPosteriorFull
          ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (FDist.publicEventFiberMass
            (G.edgeRaoSource n)
            (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
            (G.edgeRaoSelectedAlice n σ S)
            (fun rv => G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv))
          (by
            rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
            simpa [τ] using hH)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.right Xvar (G.right e)).map fun x => (x, e)
      ((∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.right Xvar (G.right e)).map fun x => (x, e)
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hpoint :
      ∀ i : I,
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by simpa [τ] using hH) i.1 ≤
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) := by
    intro i
    have hbridge :=
      G.edgeRaoFullAliceHeavy_arMinusCondFiberTv_le_publicFiber_target_fiberTv
        (C := Y) n σ S τ (by simpa [τ] using hH) i.1 G.right
    simpa [edgeRaoFullAliceHeavyRightARMinusTv, μ, Xvar, post, J] using hbridge
  have hsum :
      (∑ i : I,
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by simpa [τ] using hH) i.1) ≤
        ∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hpoint i)
  have havg_eq :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i)
  rw [show
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) =
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
              simpa [τ] using hH) i) by
        simp [τ]]
  rw [havg_eq]
  calc
    (∑ i : I,
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
          simpa [τ] using hH) i.1) /
        (Fintype.card I : ℝ) ≤
      (∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
        (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 12 * β := by
        simpa [τ, μ, Xvar, post, I, J] using havg

/-- Left endpoint fixed-event estimate from the full-public conditional-fiber TV average.

This has the shape of Rao's Claim 30: the analytic input compares the full-public observable
`(R,A)` under conditioning on `E_i` versus conditioning only on `X_i`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_fullPublic_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  refine
    G.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_avg
      n σ S hβ hsmall hsize hH ?_
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.left Xvar (G.left e)).map fun x => (x, e)
  have hpoint :
      ∀ i : I,
        FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) =
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar := by
    intro i
    have h :=
      G.edgeRaoFullAliceHeavy_publicFiber_target_fiberTv_eq_condFiberTv
        (C := X) n σ S τ (by simpa [τ] using hH) i.1 G.left
    simpa [μ, Xvar, post, J] using h
  calc
    ((∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
        (Fintype.card I : ℝ))
        =
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
        (Fintype.card I : ℝ)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hpoint i]
    _ ≤ 12 * β := by
        simpa [τ, μ, Xvar, I] using havg

/-- Right endpoint fixed-event estimate from the full-public conditional-fiber TV average. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_fullPublic_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  refine
    G.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_publicFiber_target_avg
      n σ S hβ hsmall hsize hH ?_
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        simpa [τ] using hH)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.right Xvar (G.right e)).map fun x => (x, e)
  have hpoint :
      ∀ i : I,
        FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x) =
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar := by
    intro i
    have h :=
      G.edgeRaoFullAliceHeavy_publicFiber_target_fiberTv_eq_condFiberTv
        (C := Y) n σ S τ (by simpa [τ] using hH) i.1 G.right
    simpa [μ, Xvar, post, J] using h
  calc
    ((∑ i : I,
          FDist.fiberTv post
            (fun x => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x)
            (fun x => (J i).condFst x)) /
        (Fintype.card I : ℝ))
        =
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
        (Fintype.card I : ℝ)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hpoint i]
    _ ≤ 12 * β := by
        simpa [τ, μ, Xvar, I] using havg

/-- Left fixed-event AR-minus estimate from the full-public endpoint CMI/relative-entropy
average. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_fullPublic_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hcmi :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hI : Nonempty I := by
    rcases hout with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  let : Nonempty I := hI
  refine
    G.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_fullPublic_condFiberTv
      n σ S hβ hsmall hsize hH ?_
  have htv :=
    FDist.mixed_condFiberTv_avg_le_of_condFiberRelEnt_avg
      (μ := μ)
      (Fine := fun i : I => edgeRaoTargetEdge (E := E) i.1)
      (Coarse := fun _i : I => G.left)
      (Zvar := fun _i : I => Xvar)
      (ε := 12 * β)
      (by positivity)
      (by
        simpa [τ, μ, Xvar, I] using hcmi)
  simpa [τ, μ, Xvar, I] using htv

/-- Right fixed-event AR-minus estimate from the full-public endpoint CMI/relative-entropy
average. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_fullPublic_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hcmi :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hI : Nonempty I := by
    rcases hout with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  let : Nonempty I := hI
  refine
    G.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_fullPublic_condFiberTv
      n σ S hβ hsmall hsize hH ?_
  have htv :=
    FDist.mixed_condFiberTv_avg_le_of_condFiberRelEnt_avg
      (μ := μ)
      (Fine := fun i : I => edgeRaoTargetEdge (E := E) i.1)
      (Coarse := fun _i : I => G.right)
      (Zvar := fun _i : I => Xvar)
      (ε := 12 * β)
      (by positivity)
      (by
        simpa [τ, μ, Xvar, I] using hcmi)
  simpa [τ, μ, Xvar, I] using htv

/-- Left endpoint fixed-event estimate reduced to the exact full-public local fiber estimate.

The hypothesis is the Rao fixed-fiber tensorization statement for the true target-edge posterior
over a positive `(R,A)` fiber versus the endpoint-coarse ideal posterior over the same fiber.  The
theorem carries out all public-fiber averaging, endpoint-coarse Bayes rewriting, and the
projection to `(A,R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_hfiber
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.left Xvar (G.left e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv =>
        G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      mH
      (by
        dsimp [mH, τ]
        simpa [τ] using
          G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.left Xvar (G.left e)).map fun x => (x, e)
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => (J i).condFst x
  let K : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Kfull x.1 i
  let L : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Lfull x.1 i
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hfull :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e => (x, e))
          (post.bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [post, mH, τ, I, Kfull, Lfull, K, L, μ, Xvar, J] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber
        n σ S hβ hsmall hS hsize hdense
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        (by intro x i; rfl)
        (by intro x i; rfl)
        (by
          simpa [τ, μ, Xvar, mH, I, J, K, L, Kfull, Lfull] using hfiber)
  have hmapped :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (post.bind fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
        (post.bind fun x => (Lfull x i).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e => (x, e))
        (post.bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv]
      exact FDist.tv_bind_kernel_map_le_packed
        post (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e => (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i := by
      exact Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 12 * β := by
            simpa [mappedTv, packedTv] using hfull
  have hpoint :
      ∀ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (post.bind fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
        G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
          simpa [τ] using hH) i.1 := by
    intro i
    have htrue :
        post.bind (fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
          μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoARMinusVar n σ S i.1 rv) := by
      simpa [post, Kfull, μ, Xvar, τ] using
        G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_trueTarget_map_arMinus_eq
          n σ S τ (by simpa [τ] using hH) i.1
    have hideal :
        post.bind (fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
          (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind
            (fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
                G.left (G.edgeRaoARMinusVar n σ S i.1) (G.left e)).map fun ζ =>
                (e, ζ)) := by
      simpa [post, Lfull, J, μ, Xvar, τ] using
        G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_coarseTargetCondFst_map_arMinus_eq
          (C := X) n σ S τ (by simpa [τ] using hH) i.1 G.left
    have htv :=
      G.edgeRaoFullAliceHeavyLeftARMinusTv_eq_tv_joint_bind_coarse
        n σ S τ (by simpa [τ] using hH) i.1
    rw [htrue, hideal]
    simpa [τ] using htv.symm
  have havg_eq :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i)
  have hresult :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    rw [havg_eq]
    calc
      (∑ i : I,
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) / (Fintype.card I : ℝ)
          =
        (∑ i : I,
          FDist.tv
            (post.bind fun x => (Kfull x i).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
            (post.bind fun x => (Lfull x i).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i.1 x))) /
            (Fintype.card I : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _hi
          rw [hpoint i]
      _ ≤ 12 * β := hmapped
  simpa [τ] using hresult

/-- Right endpoint fixed-event estimate reduced to the exact full-public local fiber estimate.

This is the symmetric Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_hfiber`, still under the
same full-public Alice-heavy event. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_publicFiber_target_hfiber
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.right Xvar (G.right e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
      simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    FDist.publicEventFiberMass
      (G.edgeRaoSource n)
      (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (G.edgeRaoSelectedAlice n σ S)
      (fun rv =>
        G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv)
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      mH
      (by
        dsimp [mH, τ]
        simpa [τ] using
          G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
            n σ S hβ hsmall hS)
  let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
    (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
      (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
        G.right Xvar (G.right e)).map fun x => (x, e)
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => (J i).condFst x
  let K : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Kfull x.1 i
  let L : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0} →
      I → FDist E :=
    fun x i => Lfull x.1 i
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hfull :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e => (x, e))
          (post.bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [post, mH, τ, I, Kfull, Lfull, K, L, μ, Xvar, J] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber
        n σ S hβ hsmall hS hsize hdense
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        (by intro x i; rfl)
        (by intro x i; rfl)
        (by
          simpa [τ, μ, Xvar, mH, I, J, K, L, Kfull, Lfull] using hfiber)
  have hmapped :
      ((∑ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (post.bind fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
        (post.bind fun x => (Lfull x i).map fun e =>
          (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        (post.bind fun x => (Kfull x i).map fun e => (x, e))
        (post.bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv]
      exact FDist.tv_bind_kernel_map_le_packed
        post (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e => (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i := by
      exact Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 12 * β := by
            simpa [mappedTv, packedTv] using hfull
  have hpoint :
      ∀ i : I,
        FDist.tv
          (post.bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
          (post.bind fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
        G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
          simpa [τ] using hH) i.1 := by
    intro i
    have htrue :
        post.bind (fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
          μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoARMinusVar n σ S i.1 rv) := by
      simpa [post, Kfull, μ, Xvar, τ] using
        G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_trueTarget_map_arMinus_eq
          n σ S τ (by simpa [τ] using hH) i.1
    have hideal :
        post.bind (fun x => (Lfull x i).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i.1 x)) =
          (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind
            (fun e =>
              (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
                G.right (G.edgeRaoARMinusVar n σ S i.1) (G.right e)).map fun ζ =>
                (e, ζ)) := by
      simpa [post, Lfull, J, μ, Xvar, τ] using
        G.edgeRaoFullAliceHeavy_publicFiberPosteriorFull_bind_coarseTargetCondFst_map_arMinus_eq
          (C := Y) n σ S τ (by simpa [τ] using hH) i.1 G.right
    have htv :=
      G.edgeRaoFullAliceHeavyRightARMinusTv_eq_tv_joint_bind_coarse
        n σ S τ (by simpa [τ] using hH) i.1
    rw [htrue, hideal]
    simpa [τ] using htv.symm
  have havg_eq :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i)
  have hresult :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    rw [havg_eq]
    calc
      (∑ i : I,
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S τ (by
            simpa [τ] using hH) i.1) / (Fintype.card I : ℝ)
          =
        (∑ i : I,
          FDist.tv
            (post.bind fun x => (Kfull x i).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i.1 x))
            (post.bind fun x => (Lfull x i).map fun e =>
              (e, G.edgeRaoARMinusOfFullPublic S i.1 x))) /
            (Fintype.card I : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _hi
          rw [hpoint i]
      _ ≤ 12 * β := hmapped
  simpa [τ] using hresult

omit [DecidableEq A] in
/-- The proposition that, under the small-`β` hypotheses, for every coordinate `i` the
conditional-fiber relative entropy (the conditional mutual information) of the Alice-heavy
conditioned source, with Alice's endpoint as coarsening, is at most `(12β)^2`.  It is a definition
only and is not proved.

It is stronger than what Rao's argument gives: the tensorization controls the outside-coordinate
average, not each coordinate-dependent heavy source separately. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftPointwiseHeavyCondFiberRelEntUnsupportedStatement
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (β : ℝ) : Prop :=
  ∀ (_hβ : 0 < β)
    (_hsmall : β < (1 : ℝ) / 18)
    (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoLeftHeavy n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) i rv) ≠ 0),
    FDist.condFiberRelEnt
      (G.edgeRaoLeftHeavyConditionedSource n σ S
        (5 * β ^ 2 * G.rawWinsOnProb n σ S) i hH)
      (edgeRaoTargetEdge (E := E) i)
      G.left
      (G.edgeRaoSampleVar n σ S i)
      ≤ (12 * β) ^ 2

omit [DecidableEq A] in
/-- The Bob-endpoint analogue of
`edgeRaoLeftPointwiseHeavyCondFiberRelEntUnsupportedStatement`; a definition only, not proved. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightPointwiseHeavyCondFiberRelEntUnsupportedStatement
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (β : ℝ) : Prop :=
  ∀ (_hβ : 0 < β)
    (_hsmall : β < (1 : ℝ) / 18)
    (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (i : Fin n)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoRightHeavy n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) i rv) ≠ 0),
    FDist.condFiberRelEnt
      (G.edgeRaoRightHeavyConditionedSource n σ S
        (5 * β ^ 2 * G.rawWinsOnProb n σ S) i hH)
      (edgeRaoTargetEdge (E := E) i)
      G.right
      (G.edgeRaoSampleVar n σ S i)
      ≤ (12 * β) ^ 2

omit [DecidableEq A] in
/-- The proposition that, under the small-`β` hypotheses, the average over coordinates outside
`S` of the won-set Alice conditional-fiber relative entropy (conditional mutual information) is at
most `(18β)^2`.  It is a definition only and is not proved.

Rao's argument proves a heavy-event estimate and transfers it in TV; it does not need CMI
directly under `W_S`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSmallSupportLeftCmiUnsupportedStatement
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (β : ℝ) : Prop :=
  ∀ (_hβ : 0 < β)
    (_hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S),
    avgOutside S (fun i => G.edgeRaoLeftCondFiberRelEnt n σ S hS i) ≤ (18 * β) ^ 2

omit [DecidableEq A] in
/-- The Bob-endpoint analogue of `edgeRaoSmallSupportLeftCmiUnsupportedStatement`; a definition
only, not proved. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSmallSupportRightCmiUnsupportedStatement
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (β : ℝ) : Prop :=
  ∀ (_hβ : 0 < β)
    (_hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S),
    avgOutside S (fun i => G.edgeRaoRightCondFiberRelEnt n σ S hS i) ≤ (18 * β) ^ 2

omit [DecidableEq A] in
/-- Transfer Rao's printed Alice Claim 30 estimate from the full-public
Alice-heavy source back to the won-set source.

The only loss is the `6 * tv` stability cost between the won-set source and the heavy subsource;
Rao's non-heavy bound makes this cost at most the remaining `6β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S)
            (G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS) i) ≤
        12 * β) :
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ
      (by simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hH :=
    G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  have htv_source :
      FDist.tv μW μH ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
    dsimp [μW, μH, τ]
    simpa [τ] using
      G.edgeRaoConditionedSource_tv_fullAliceHeavySource_le n σ S hS τ
        (by simpa [τ] using hH)
  have hbad :
      (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        5 * β ^ 2 := by
    dsimp [τ]
    exact G.edgeRaoFullAlice_conditioned_nonheavy_prob_le n σ S hβ hS
  have htv_le : FDist.tv μW μH ≤ 5 * β ^ 2 :=
    le_trans htv_source hbad
  have htransfer :
      avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
        6 * FDist.tv μW μH +
          avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ (by
              simpa [τ] using hH) i) := by
    refine avgOutside_le_const_add_avgOutside_of_forall_le S _ _
      (mul_nonneg (by norm_num) (FDist.tv_nonneg μW μH)) ?_
    intro i _hi
    have hstab :=
      FDist.condFiberTv_le_condFiberTv_add_six_tv
        μW μH (edgeRaoTargetEdge (E := E) i) G.left
        (G.edgeRaoPaperARMinusVar n σ S i)
    dsimp [μW, μH, τ] at hstab
    simpa [edgeRaoLeftPaperARMinusCondFiberTv, edgeRaoFullAliceHeavyLeftPaperARMinusTv,
      τ, add_comm] using hstab
  have hheavyτ :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    simpa [τ] using hheavy
  calc
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i)
        ≤
      6 * FDist.tv μW μH +
        avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ (by
            simpa [τ] using hH) i) := htransfer
    _ ≤ 6 * (5 * β ^ 2) + 12 * β := by
          nlinarith [htv_le, hheavyτ, FDist.tv_nonneg μW μH]
    _ ≤ 18 * β := by
          nlinarith [hβ, hsmall]

omit [DecidableEq A] in
/-- Bob-side transfer of Rao's printed Claim 30 estimate from the full-public
Alice-heavy source back to the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S)
            (G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS) i) ≤
        12 * β) :
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ
      (by simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hH :=
    G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  have htv_source :
      FDist.tv μW μH ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
    dsimp [μW, μH, τ]
    simpa [τ] using
      G.edgeRaoConditionedSource_tv_fullAliceHeavySource_le n σ S hS τ
        (by simpa [τ] using hH)
  have hbad :
      (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        5 * β ^ 2 := by
    dsimp [τ]
    exact G.edgeRaoFullAlice_conditioned_nonheavy_prob_le n σ S hβ hS
  have htv_le : FDist.tv μW μH ≤ 5 * β ^ 2 :=
    le_trans htv_source hbad
  have htransfer :
      avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
        6 * FDist.tv μW μH +
          avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ (by
              simpa [τ] using hH) i) := by
    refine avgOutside_le_const_add_avgOutside_of_forall_le S _ _
      (mul_nonneg (by norm_num) (FDist.tv_nonneg μW μH)) ?_
    intro i _hi
    have hstab :=
      FDist.condFiberTv_le_condFiberTv_add_six_tv
        μW μH (edgeRaoTargetEdge (E := E) i) G.right
        (G.edgeRaoPaperARMinusVar n σ S i)
    dsimp [μW, μH, τ] at hstab
    simpa [edgeRaoRightPaperARMinusCondFiberTv, edgeRaoFullAliceHeavyRightPaperARMinusTv,
      τ, add_comm] using hstab
  have hheavyτ :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    simpa [τ] using hheavy
  calc
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i)
        ≤
      6 * FDist.tv μW μH +
        avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ (by
            simpa [τ] using hH) i) := htransfer
    _ ≤ 6 * (5 * β ^ 2) + 12 * β := by
          nlinarith [htv_le, hheavyτ, FDist.tv_nonneg μW μH]
    _ ≤ 18 * β := by
          nlinarith [hβ, hsmall]

/-- Rao's fixed-event small-support theorem in the form stated in the paper, for the
printed variable `(A, R_{-i})` with the target mask bit erased.

This is the Corollary 27 / Claim 30 input for the won-set source `W_S`: it controls the
printed variable `(A, R_{-i})` under `W_S`, not under the auxiliary heavy event.  The heavy set
is used only to prove the small-support entropy budget; pushing it into the endpoint source biases
the target mask bit and is stronger than Rao's printed Claim 30.  This class does not include
the later product-completion step that turns `(A, R_{-i})` into `edgeRaoSampleVar`.  An instance
is proved in `Games.Rao.Edge.Paper.FixedEventProductLaw`. -/
class _root_.Games.EdgeProjectionGame.RaoPaperFixedEventSmallSupportTv
    (X Y A B E : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] :
    Prop where
  paperLeft :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S),
      avgOutside S
        (fun i =>
          G.edgeRaoLeftPaperARMinusCondFiberTv n σ S _hS i) ≤
        18 * β
  paperRight :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S),
      avgOutside S
        (fun i =>
          G.edgeRaoRightPaperARMinusCondFiberTv n σ S _hS i) ≤
        18 * β

/-- The fixed-event estimate of `RaoPaperFixedEventSmallSupportTv` for the mask-retaining encoding
of `(A, R_{-i})`, which stores `V_i` in the `EdgeRaoR.mask` field: for every game, strategy and
`S` satisfying the small-`β` hypotheses, the average Alice and Bob endpoint conditional-fiber TVs
are at most `18β`.  It is stronger than the printed statement and implies it (see the instance
below).  It is assumed as a class hypothesis; no instance is given in this library. -/
class _root_.Games.EdgeProjectionGame.RaoFixedEventSmallSupportTv
    (X Y A B E : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] :
    Prop where
  left :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S),
      avgOutside S
        (fun i =>
          G.edgeRaoLeftARMinusCondFiberTv n σ S _hS i) ≤
        18 * β
  right :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S),
      avgOutside S
        (fun i =>
          G.edgeRaoRightARMinusCondFiberTv n σ S _hS i) ≤
        18 * β

/-- The mask-retaining fixed-event estimate implies the printed one, since erasing the target
mask bit cannot increase the conditional-fiber TV. -/
instance _root_.Games.EdgeProjectionGame.instRaoPaperFixedEventSmallSupportTvOfRaoFixedEventSmallSupportTv
    [RaoFixedEventSmallSupportTv X Y A B E] :
    RaoPaperFixedEventSmallSupportTv X Y A B E where
  paperLeft := by
    intro G n σ S β hβ hsmall hS hsize hdense
    have hmono :
        avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
          avgOutside S (fun i => G.edgeRaoLeftARMinusCondFiberTv n σ S hS i) :=
      avgOutside_le_avgOutside_of_forall_le S _ _ (by
        intro i _hi
        exact G.edgeRaoLeftPaperARMinusCondFiberTv_le_arMinusTv n σ S hS i)
    exact le_trans hmono
      (RaoFixedEventSmallSupportTv.left G n σ S hβ hsmall hS hsize hdense)
  paperRight := by
    intro G n σ S β hβ hsmall hS hsize hdense
    have hmono :
        avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
          avgOutside S (fun i => G.edgeRaoRightARMinusCondFiberTv n σ S hS i) :=
      avgOutside_le_avgOutside_of_forall_le S _ _ (by
        intro i _hi
        exact G.edgeRaoRightPaperARMinusCondFiberTv_le_arMinusTv n σ S hS i)
    exact le_trans hmono
      (RaoFixedEventSmallSupportTv.right G n σ S hβ hsmall hS hsize hdense)

/-- Rao's Claim 30 for the printed `(A, R_{-i})`, Alice endpoint. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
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
      18 * β := by
  exact RaoPaperFixedEventSmallSupportTv.paperLeft G n σ S hβ hsmall hS hsize hdense

/-- Rao's Claim 30 for the printed `(A, R_{-i})`, Bob endpoint. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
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
      18 * β := by
  exact RaoPaperFixedEventSmallSupportTv.paperRight G n σ S hβ hsmall hS hsize hdense

/-- Rao Claim 30 transferred from the printed variable to the mask-retaining Alice
`AR_{-i}` encoding.  The transfer is lossless because the only extra datum is an independent fair
target mask bit. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftARMinusCondFiberTv_le_of_paper
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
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
    avgOutside S (fun i => G.edgeRaoLeftARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  have hmono :
      avgOutside S (fun i => G.edgeRaoLeftARMinusCondFiberTv n σ S hS i) ≤
        avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoLeftARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)
  exact le_trans hmono
    (G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le n σ S hβ hsmall hS hsize hdense)

/-- Bob-side mask-retaining transfer from Rao's printed Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightARMinusCondFiberTv_le_of_paper
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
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
    avgOutside S (fun i => G.edgeRaoRightARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  have hmono :
      avgOutside S (fun i => G.edgeRaoRightARMinusCondFiberTv n σ S hS i) ≤
        avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoRightARMinusCondFiberTv_le_paperARMinusTv n σ S hS i)
  exact le_trans hmono
    (G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le n σ S hβ hsmall hS hsize hdense)

variable [RaoFixedEventSmallSupportTv X Y A B E]

/-- Mask-retaining Alice endpoint-fiber TV estimate for the won-set source.

This is the strengthened form for the mask-retaining encoding; the printed Claim 30 is
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftARMinusCondFiberTv_le_of_heavy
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
    avgOutside S (fun i => G.edgeRaoLeftARMinusCondFiberTv n σ S hS i) ≤ 18 * β := by
  exact RaoFixedEventSmallSupportTv.left G n σ S hβ hsmall hS hsize hdense

/-- Mask-retaining Bob endpoint-fiber TV estimate for the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightARMinusCondFiberTv_le_of_rightAliceHeavy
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
    avgOutside S (fun i => G.edgeRaoRightARMinusCondFiberTv n σ S hS i) ≤ 18 * β := by
  exact RaoFixedEventSmallSupportTv.right G n σ S hβ hsmall hS hsize hdense

/-- The product-completion estimate, stronger than the printed Claim 30 statement: in addition to
`RaoFixedEventSmallSupportTv`, under the small-`β` hypotheses the average conditional-fiber TV of
the full auxiliary sample under the full-public Alice-heavy source is at most `12β`, for both
endpoints.  It is assumed as a class hypothesis; no instance is given in this library.

Rao proves this after Claim 30 by showing that, once `(A, R_{-i})` and the relevant endpoint are
fixed, the players can independently complete the remaining questions.  This class keeps that
step separate from the fixed-event statistical-distance classes. -/
class _root_.Games.EdgeProjectionGame.RaoFixedEventSampleCompletionTv
    (X Y A B E : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    : Prop extends RaoFixedEventSmallSupportTv X Y A B E where
  sampleLeft :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S)
      (hH : (G.edgeRaoSource n).probNNReal
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0),
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β
  sampleRight :
    ∀ (G : EdgeProjectionGame X Y A B E)
      (n : ℕ)
      (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
      (S : Finset (Fin n))
      {β : ℝ}
      (_hβ : 0 < β)
      (_hsmall : β < (1 : ℝ) / 18)
      (_hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
      (_hsize :
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
          ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
      (_hdense :
        pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
          G.rawWinsOnProb n σ S)
      (hH : (G.edgeRaoSource n).probNNReal
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S
                (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0),
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β

variable [RaoFixedEventSampleCompletionTv X Y A B E]

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Sample-completion version of the fixed-event Alice endpoint estimate.  This is the
post-Claim-30 product-completion statement, not the printed Claim 30 statement itself. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftCondFiberTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  exact
    RaoFixedEventSampleCompletionTv.sampleLeft G n σ S hβ hsmall hS hsize hdense hH

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Sample-completion version of the fixed-event Bob endpoint estimate. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightCondFiberTv_le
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
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  exact
    RaoFixedEventSampleCompletionTv.sampleRight G n σ S hβ hsmall hS hsize hdense hH

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Alice endpoint-fiber TV estimate, proved as in Rao's paper: full-public Alice-heavy truncation,
Rao's fixed-event average small-support theorem, and TV transfer back to the won-set source. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftCondFiberTv_le_of_heavy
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
    avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i) ≤ 18 * β := by
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ
      (by simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hH :=
    G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  have hfixed :=
    G.avgOutside_edgeRaoFullAliceHeavyLeftCondFiberTv_le
      n σ S hβ hsmall hS hsize hdense hH
  have htv_source :
      FDist.tv μW μH ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
    dsimp [μW, μH, τ]
    simpa [τ] using
      G.edgeRaoConditionedSource_tv_fullAliceHeavySource_le n σ S hS τ
        (by simpa [τ] using hH)
  have hbad :
      (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        5 * β ^ 2 := by
    dsimp [τ]
    exact G.edgeRaoFullAlice_conditioned_nonheavy_prob_le n σ S hβ hS
  have htv_le : FDist.tv μW μH ≤ 5 * β ^ 2 :=
    le_trans htv_source hbad
  have htransfer :
      avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i) ≤
        6 * FDist.tv μW μH +
          avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ (by
              simpa [τ] using hH) i) := by
    refine avgOutside_le_const_add_avgOutside_of_forall_le S _ _
      (mul_nonneg (by norm_num) (FDist.tv_nonneg μW μH)) ?_
    intro i _hi
    have hstab :=
      FDist.condFiberTv_le_condFiberTv_add_six_tv
        μW μH (edgeRaoTargetEdge (E := E) i) G.left
        (G.edgeRaoSampleVar n σ S i)
    dsimp [μW, μH, τ] at hstab
    simpa [edgeRaoLeftCondFiberTv, edgeRaoFullAliceHeavyLeftCondFiberTv, τ, add_comm]
      using hstab
  have hfixedτ :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    simpa [τ] using hfixed
  calc
    avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i)
        ≤
      6 * FDist.tv μW μH +
        avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyLeftCondFiberTv n σ S τ (by
            simpa [τ] using hH) i) := htransfer
    _ ≤ 6 * (5 * β ^ 2) + 12 * β := by
          nlinarith [htv_le, hfixedτ, FDist.tv_nonneg μW μH]
    _ ≤ 18 * β := by
          nlinarith [hβ, hsmall]

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Bob endpoint-fiber TV estimate, proved as in Rao's paper.  The heavy truncation is still
full-public Alice-heavy; only the endpoint coarsening changes from `G.left` to `G.right`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightCondFiberTv_le_of_rightAliceHeavy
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
    avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i) ≤ 18 * β := by
  let : Nonempty (EdgeRaoSample G n) := G.edgeRaoSampleNonempty n
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ
      (by simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hH :=
    G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  have hfixed :=
    G.avgOutside_edgeRaoFullAliceHeavyRightCondFiberTv_le
      n σ S hβ hsmall hS hsize hdense hH
  have htv_source :
      FDist.tv μW μH ≤
        (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
    dsimp [μW, μH, τ]
    simpa [τ] using
      G.edgeRaoConditionedSource_tv_fullAliceHeavySource_le n σ S hS τ
        (by simpa [τ] using hH)
  have hbad :
      (G.edgeRaoConditionedSource n σ S hS).prob
          (fun rv => ¬ G.edgeRaoFullAliceHeavy n σ S τ rv) ≤
        5 * β ^ 2 := by
    dsimp [τ]
    exact G.edgeRaoFullAlice_conditioned_nonheavy_prob_le n σ S hβ hS
  have htv_le : FDist.tv μW μH ≤ 5 * β ^ 2 :=
    le_trans htv_source hbad
  have htransfer :
      avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i) ≤
        6 * FDist.tv μW μH +
          avgOutside S
            (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ (by
              simpa [τ] using hH) i) := by
    refine avgOutside_le_const_add_avgOutside_of_forall_le S _ _
      (mul_nonneg (by norm_num) (FDist.tv_nonneg μW μH)) ?_
    intro i _hi
    have hstab :=
      FDist.condFiberTv_le_condFiberTv_add_six_tv
        μW μH (edgeRaoTargetEdge (E := E) i) G.right
        (G.edgeRaoSampleVar n σ S i)
    dsimp [μW, μH, τ] at hstab
    simpa [edgeRaoRightCondFiberTv, edgeRaoFullAliceHeavyRightCondFiberTv, τ, add_comm]
      using hstab
  have hfixedτ :
      avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ (by
            simpa [τ] using hH) i) ≤
        12 * β := by
    simpa [τ] using hfixed
  calc
    avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i)
        ≤
      6 * FDist.tv μW μH +
        avgOutside S
          (fun i => G.edgeRaoFullAliceHeavyRightCondFiberTv n σ S τ (by
            simpa [τ] using hH) i) := htransfer
    _ ≤ 6 * (5 * β ^ 2) + 12 * β := by
          nlinarith [htv_le, hfixedτ, FDist.tv_nonneg μW μH]
    _ ≤ 18 * β := by
          nlinarith [hβ, hsmall]

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Averaged Alice endpoint-fiber TV estimate under the small-support hypotheses; the same
statement as `avgOutside_edgeRaoLeftCondFiberTv_le_of_heavy`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftCondFiberTv_le_of_smallSupport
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
    avgOutside S (fun i => G.edgeRaoLeftCondFiberTv n σ S hS i) ≤ 18 * β := by
  exact G.avgOutside_edgeRaoLeftCondFiberTv_le_of_heavy n σ S hβ hsmall hS hsize hdense

omit [RaoFixedEventSmallSupportTv X Y A B E] in
/-- Averaged Bob endpoint-fiber TV estimate under the small-support hypotheses; the same
statement as `avgOutside_edgeRaoRightCondFiberTv_le_of_rightAliceHeavy`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightCondFiberTv_le_of_smallSupport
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
    avgOutside S (fun i => G.edgeRaoRightCondFiberTv n σ S hS i) ≤ 18 * β := by
  exact
    G.avgOutside_edgeRaoRightCondFiberTv_le_of_rightAliceHeavy
      n σ S hβ hsmall hS hsize hdense

end

end

end Games.Rao
