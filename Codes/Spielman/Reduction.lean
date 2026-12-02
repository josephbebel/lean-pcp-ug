import Codes.Spielman.PaddedCorrection

/-!
# Error-reduction rounds for the padded Tanner layers

This file reads a padded expander layer of Spielman's construction as a received Tanner word,
proves the one-round bound of Lemma 18 of Spielman, *Linear-time encodable and decodable
error-correcting codes*, for the parallel correction round
(`labelledReductionRound_lemma18_bound`) and the halving bound for 18 iterated rounds
(`labelledReductionIter_lemma18_bound`), and provides the fixed local code together with the
explicit dense expanders from which the recursive construction draws its padded layers
(`exists_strong_padded_layer_supply`).
-/

namespace Codes.Spielman

open PCP
open PCP.RobustLTC
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.TannerCode

noncomputable section

open scoped Classical

/-! ## The padded layer as an error-reduction word

The expander has slightly more edges than the requested message length, and its check block is
slightly shorter than the requested one. The circuit pads the message with zeroes and the check
word with zeroes. The definitions below keep the regular Tanner word itself visible during
correction; the extra coordinates are discarded only after the aggregate correction estimate has
been applied.
-/

/-- The index in `Fin n` of a vertex of `X`, through `Fintype.equivFin`. -/
def expanderVertexIndex
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) (v : X.V) : Fin n :=
  Fin.cast X.card_V (Fintype.equivFin X.V v)

theorem expanderVertexIndex_injective
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) :
    Function.Injective (expanderVertexIndex X) := by
  intro v w h
  apply (Fintype.equivFin X.V).injective
  apply Fin.ext
  simpa [expanderVertexIndex] using congrArg Fin.val h

/-- The position in the padded check word of check bit `q` at vertex `v`: the vertex blocks of
length `k` come first, in the order of the labelling, followed by `K - k * n` padding positions. -/
def labelledCheckIndex
    {D n M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M')
    (hOut : k * n ≤ K) (v : X.V) (q : Fin k) : Fin K :=
  Fin.cast (Nat.add_sub_of_le hOut)
    (Fin.castAdd (K - k * n)
      (parallelFixedOutputIndex (Lab.vertexEquiv.symm v) q))

theorem labelledCheckIndex_injective
    {D n M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M')
    (hOut : k * n ≤ K) (hk : 0 < k) :
    Function.Injective (fun p : X.V × Fin k =>
      labelledCheckIndex X Lab hOut p.1 p.2) := by
  intro a b h
  have hindex :
      parallelFixedOutputIndex (Lab.vertexEquiv.symm a.1) a.2 =
        parallelFixedOutputIndex (Lab.vertexEquiv.symm b.1) b.2 := by
    apply Fin.ext
    simpa [labelledCheckIndex] using congrArg Fin.val h
  have hpair :
      (Lab.vertexEquiv.symm a.1, a.2) =
        (Lab.vertexEquiv.symm b.1, b.2) := by
    apply parallelFixedOutputIndex_pair_injective hk
    apply Fin.ext
    exact congrArg Fin.val hindex
  exact Prod.ext
    (Lab.vertexEquiv.symm.injective (congrArg Prod.fst hpair))
    (congrArg (fun z : Fin n × Fin k => z.2) hpair)

/-- The received Tanner word of a padded layer: the zero-padded message `x` on the edges and the
received check bits `c` at the vertex check positions given by `labelledCheckIndex`. -/
def labelledLayerWord
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hOut : k * n ≤ K)
    (x : Fin M → Bool) (c : Fin K → Bool) :
    X.E ⊕ (X.V × Fin k) → Bool :=
  Sum.elim (labelledGraphMessage X Lab x)
    (fun p => c (labelledCheckIndex X Lab hOut p.1 p.2))

/-- One parallel correction round of Spielman's decoder on the padded layer: apply
`correctedMessage` to the received Tanner word and read the result on the edges labelled
`0, …, M - 1`. -/
def labelledReductionRound
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x : Fin M → Bool) (c : Fin K → Bool) : Fin M → Bool :=
  fun i =>
    correctedMessage (regularGraphBipartiteGraph X.graph) S
      (labelledLayerWord X Lab hOut x c) eps
      ((Lab.edgeEquiv).symm (Fin.castLE hIn i))

/-- `j` iterations of `labelledReductionRound`, starting from `x`, with the check word `c` fixed. -/
def labelledReductionIter
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x : Fin M → Bool) (c : Fin K → Bool) : ℕ → Fin M → Bool
  | 0 => x
  | j + 1 => labelledReductionRound X Lab hIn hOut S eps
      (labelledReductionIter X Lab hIn hOut S eps x c j) c

theorem labelledLayerWord_target
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z) (x : Fin M → Bool) :
    labelledLayerWord X Lab hOut x
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x) =
      exactTannerWord (regularGraphBipartiteGraph X.graph) S
        (labelledGraphMessage X Lab x) := by
  funext z
  cases z with
  | inl e => rfl
  | inr p =>
      let vfin : Fin n := Lab.vertexEquiv.symm p.1
      have hv : Lab.vertexEquiv vfin = p.1 := Lab.vertexEquiv.apply_symm_apply _
      have hview :
          OrderedBipartiteGraph.view (regularGraphBipartiteGraph X.graph)
              (labelledGraphMessage X Lab x) p.1 =
            (fun i => zeroExtendWord x
              ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) := by
        funext i
        simp only [OrderedBipartiteGraph.view, labelledGraphMessage,
          labelledOrderedTannerGraph, regularGraphBipartiteGraph]
        rw [hv]
      change (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x
          (Fin.cast (Nat.add_sub_of_le hOut)
            (Fin.castAdd (K - k * n)
              (parallelFixedOutputIndex vfin p.2))) =
        S.check (OrderedBipartiteGraph.view
          (regularGraphBipartiteGraph X.graph)
          (labelledGraphMessage X Lab x) p.1) p.2
      rw [labelledTannerCheckCircuit_evalOutputs_graph X Lab hIn hOut C x vfin p.2]
      rw [hview]
      exact congrFun (hC _) p.2

theorem labelledLayer_messageErrorSet_card
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (x y : Fin M → Bool) (c : Fin K → Bool) :
    (messageErrorSet (regularGraphBipartiteGraph X.graph)
        (labelledLayerWord X Lab hOut x c)
        (labelledGraphMessage X Lab y)).card =
      PCP.DinurReingold.hammingDistance x y := by
  simp only [messageErrorSet, labelledLayerWord, Sum.elim_inl]
  change (Finset.univ.filter (fun e : X.E =>
      labelledGraphMessage X Lab x e ≠ labelledGraphMessage X Lab y e)).card = _
  rw [← hammingDistance_labelledGraphMessage X Lab hIn x y]
  rfl

theorem labelledLayer_checkErrorSet_card_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool) :
    (checkErrorSet (regularGraphBipartiteGraph X.graph) S
        (labelledLayerWord X Lab hOut x c)
        (labelledGraphMessage X Lab y)).card ≤
      PCP.DinurReingold.hammingDistance c
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) := by
  let f : X.V × Fin k → Fin K := fun p => labelledCheckIndex X Lab hOut p.1 p.2
  let source : Finset (X.V × Fin k) :=
    Finset.univ.filter (fun p =>
      c (f p) ≠ (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y (f p))
  let target : Finset (Fin K) :=
    Finset.univ.filter (fun j =>
      c j ≠ (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y j)
  have hsource :
      checkErrorSet (regularGraphBipartiteGraph X.graph) S
          (labelledLayerWord X Lab hOut x c)
          (labelledGraphMessage X Lab y) = source := by
    apply Finset.ext
    intro p
    rcases p with ⟨v, q⟩
    simp only [checkErrorSet, source, f, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hne
      have htarget :
          S.check (OrderedBipartiteGraph.view (regularGraphBipartiteGraph X.graph)
              (labelledGraphMessage X Lab y) v) q =
            (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y
              (labelledCheckIndex X Lab hOut v q) := by
        let vfin : Fin n := Lab.vertexEquiv.symm v
        have hv : Lab.vertexEquiv vfin = v := Lab.vertexEquiv.apply_symm_apply _
        have hview :
            OrderedBipartiteGraph.view (regularGraphBipartiteGraph X.graph)
                (labelledGraphMessage X Lab y) v =
              (fun i => zeroExtendWord y
                ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) := by
          funext i
          simp only [OrderedBipartiteGraph.view, labelledGraphMessage,
            labelledOrderedTannerGraph, regularGraphBipartiteGraph]
          rw [hv]
        rw [hview]
        exact (congrFun (hC _) q).symm.trans
          (labelledTannerCheckCircuit_evalOutputs_graph X Lab hIn hOut C y vfin q).symm
      simpa [labelledLayerWord, f, htarget] using hne
    · intro hne
      have htarget :
          S.check (OrderedBipartiteGraph.view (regularGraphBipartiteGraph X.graph)
              (labelledGraphMessage X Lab y) v) q =
            (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y
              (labelledCheckIndex X Lab hOut v q) := by
        let vfin : Fin n := Lab.vertexEquiv.symm v
        have hv : Lab.vertexEquiv vfin = v := Lab.vertexEquiv.apply_symm_apply _
        have hview :
            OrderedBipartiteGraph.view (regularGraphBipartiteGraph X.graph)
                (labelledGraphMessage X Lab y) v =
              (fun i => zeroExtendWord y
                ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) := by
          funext i
          simp only [OrderedBipartiteGraph.view, labelledGraphMessage,
            labelledOrderedTannerGraph, regularGraphBipartiteGraph]
          rw [hv]
        rw [hview]
        exact (congrFun (hC _) q).symm.trans
          (labelledTannerCheckCircuit_evalOutputs_graph X Lab hIn hOut C y vfin q).symm
      simpa [labelledLayerWord, f, htarget] using hne
  have hsub : source.image f ⊆ target := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image f).card :=
        (Finset.card_image_of_injective source
          (labelledCheckIndex_injective X Lab hOut hk)).symm
      _ ≤ target.card := Finset.card_le_card hsub
  calc
    _ = source.card := by rw [hsource]
    _ ≤ target.card := hcard
    _ = PCP.DinurReingold.hammingDistance c
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) := by
      rfl

theorem labelledReductionRound_error_le_full
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x y : Fin M → Bool) (c : Fin K → Bool) :
    PCP.DinurReingold.hammingDistance
        (labelledReductionRound X Lab hIn hOut S eps x c) y ≤
      (messageErrorSet (regularGraphBipartiteGraph X.graph)
        (correctedWord (regularGraphBipartiteGraph X.graph) S
          (labelledLayerWord X Lab hOut x c) eps)
        (labelledGraphMessage X Lab y)).card := by
  let f : Fin M → X.E := fun i =>
    (Lab.edgeEquiv).symm (Fin.castLE hIn i)
  have hf : Function.Injective f := by
    intro i j hij
    have hcast : Fin.castLE hIn i = Fin.castLE hIn j := by
      have h' := congrArg (Lab.edgeEquiv) hij
      simpa [f] using h'
    apply Fin.ext
    simpa using congrArg Fin.val hcast
  let source : Finset (Fin M) :=
    Finset.univ.filter (fun i =>
      labelledReductionRound X Lab hIn hOut S eps x c i ≠ y i)
  let target : Finset X.E :=
    Finset.univ.filter (fun e =>
      correctedWord (regularGraphBipartiteGraph X.graph) S
          (labelledLayerWord X Lab hOut x c) eps (Sum.inl e) ≠
        labelledGraphMessage X Lab y e)
  have hsource :
      PCP.DinurReingold.hammingDistance
          (labelledReductionRound X Lab hIn hOut S eps x c) y = source.card := by
    rfl
  have htarget :
      (messageErrorSet (regularGraphBipartiteGraph X.graph)
        (correctedWord (regularGraphBipartiteGraph X.graph) S
          (labelledLayerWord X Lab hOut x c) eps)
        (labelledGraphMessage X Lab y)).card = target.card := by
    rfl
  have hsub : source.image f ⊆ target := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hindex : Lab.edgeEquiv (f i) = Fin.castLE hIn i :=
      Lab.edgeEquiv.apply_symm_apply _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [source, target, f, labelledReductionRound, correctedWord,
      labelledGraphMessage, zeroExtendWord, hindex, i.isLt] using hi'
  calc
    _ = source.card := hsource
    _ = (source.image f).card := (Finset.card_image_of_injective source hf).symm
    _ ≤ target.card := Finset.card_le_card hsub
    _ = _ := htarget.symm

/-! ## One aggregate correction round and the eighteen-round reduction

The bound is Lemma 18 with `α = v/T` and `β = t/T`, where `T = D * |V| / 2` is the edge count.
Before `lemma18_numeric_bound` is applied, only the finite coordinate transport above is used; no
pointwise mixing estimate is needed. -/

/-- Lemma 18 for one round: under the parameter inequality
`1/5 + 27 gamma / eps² + 3 theta / eps ≤ 6/25`, if the message and check errors are both at most
`gamma * M`, the round's output is within `(6/25) (2 m + t)` of `y`, where `m` and `t` are the
message and check errors. -/
theorem labelledReductionRound_lemma18_bound
    {D n M M' k K : ℕ} {rho theta eps gamma : ℝ}
    (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hrho : rho = theta) (hD : 0 < D) (htheta : 0 ≤ theta)
    (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 27 * gamma / eps ^ 2 + 3 * theta / eps ≤ 6 / 25)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤ gamma * M)
    (hcheck : (PCP.DinurReingold.hammingDistance c
      ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) : ℝ) ≤ gamma * M) :
    (PCP.DinurReingold.hammingDistance
      (labelledReductionRound X Lab hIn hOut S eps x c) y : ℝ) ≤
      (6 / 25 : ℝ) *
        (2 * (PCP.DinurReingold.hammingDistance x y : ℝ) +
          PCP.DinurReingold.hammingDistance c
            ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y)) := by
  let G := X.graph
  let G' := regularGraphBipartiteGraph G
  let r := labelledLayerWord X Lab hOut x c
  let y' := labelledGraphMessage X Lab y
  let P := labelledTannerCheckCircuit X Lab hIn hOut C
  have hE : Fintype.card X.E = M' := by
    simpa using Fintype.card_congr Lab.edgeEquiv
  have hW : SpectralWitness G theta := by
    simpa [G, hrho] using X.witness
  have hhand := RegularGraph.card_mul_eq_two_mul_card X.graph
  rw [hE] at hhand
  have hhandR : (Fintype.card X.V : ℝ) * D = 2 * M' := by
    exact_mod_cast hhand
  have hscale : (D : ℝ) * Fintype.card X.V / 2 = M' := by
    nlinarith [hhandR]
  have hV : 0 < Fintype.card X.V :=
    Fintype.card_pos_iff.mpr ⟨X.witness.i₀⟩
  have hM' : 0 < M' := by
    have hprod : 0 < (D : ℝ) * Fintype.card X.V := by
      positivity
    have hM'real : (0 : ℝ) < M' := by
      nlinarith [hscale, hprod]
    exact_mod_cast hM'real
  let α : ℝ := (PCP.DinurReingold.hammingDistance x y : ℝ) / M'
  let β : ℝ := (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) / M'
  have hα : 0 ≤ α := by
    dsimp [α]
    positivity
  have hβ : 0 ≤ β := by
    dsimp [β]
    positivity
  have hα_le : α ≤ gamma := by
    apply (div_le_iff₀ (show (0 : ℝ) < M' by exact_mod_cast hM')).2
    have hMreal : (M : ℝ) ≤ M' := by exact_mod_cast hIn
    exact hmsg.trans (mul_le_mul_of_nonneg_left hMreal (le_of_lt hgamma))
  have hβ_le : β ≤ gamma := by
    apply (div_le_iff₀ (show (0 : ℝ) < M' by exact_mod_cast hM')).2
    have hMreal : (M : ℝ) ≤ M' := by exact_mod_cast hIn
    exact hcheck.trans (mul_le_mul_of_nonneg_left hMreal (le_of_lt hgamma))
  have hmsg_card :
      (messageErrorSet G' r y').card = PCP.DinurReingold.hammingDistance x y := by
    simpa [G', r, y', P] using
      (labelledLayer_messageErrorSet_card X Lab hIn hOut x y c)
  have hcheck_card :
      (checkErrorSet G' S r y').card ≤
        PCP.DinurReingold.hammingDistance c (P.evalOutputs y) := by
    simpa [G', r, y', P] using
      (labelledLayer_checkErrorSet_card_le X Lab hIn hOut S C hC hk x y c)
  have hmsg_bound :
      (messageErrorSet G' r y').card ≤ α * D * Fintype.card X.V / 2 := by
    rw [hmsg_card]
    dsimp [α]
    have hnorm :
        (PCP.DinurReingold.hammingDistance x y : ℝ) / M' *
            (D : ℝ) * Fintype.card X.V / 2 =
          (PCP.DinurReingold.hammingDistance x y : ℝ) := by
      calc
        (PCP.DinurReingold.hammingDistance x y : ℝ) / M' *
              (D : ℝ) * Fintype.card X.V / 2 =
            (PCP.DinurReingold.hammingDistance x y : ℝ) / M' *
              ((D : ℝ) * Fintype.card X.V / 2) := by ring
        _ = (PCP.DinurReingold.hammingDistance x y : ℝ) / M' * M' := by rw [hscale]
        _ = _ := by field_simp
    rw [hnorm]
  have hcheck_bound :
      (checkErrorSet G' S r y').card ≤ β * D * Fintype.card X.V / 2 := by
    have hcheck_cardR :
        ((checkErrorSet G' S r y').card : ℝ) ≤
          (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) := by
      exact_mod_cast hcheck_card
    calc
      ((checkErrorSet G' S r y').card : ℝ) ≤
          (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) := hcheck_cardR
      _ = β * D * Fintype.card X.V / 2 := by
        dsimp [β]
        calc
          (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) =
              (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) / M' *
                ((D : ℝ) * Fintype.card X.V / 2) := by rw [hscale]; field_simp
          _ = _ := by ring
  have hbound := regularCorrection_lemma18_bound (θ := theta) (lam := theta * D)
    (eps := eps) (α := α) (β := β) G hW hD htheta heps hα hβ rfl S hSdist r y'
    hmsg_bound hcheck_bound
  have hQ :
      1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * (theta * D) / (eps * D) ≤
        6 / 25 := by
    have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    have hrewrite : 3 * (theta * (D : ℝ)) / (eps * D) = 3 * theta / eps := by
      field_simp
    rw [hrewrite]
    have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hsum : 2 * α + β ≤ 3 * gamma := by linarith
    have hfrac : 9 * (2 * α + β) / eps ^ 2 ≤ 27 * gamma / eps ^ 2 := by
      have hnum : 9 * (2 * α + β) ≤ 27 * gamma := by
        nlinarith [hsum]
      exact (div_le_div_of_nonneg_right
        hnum (le_of_lt heps2))
    linarith
  have hfull :
      ((messageErrorSet G' (correctedWord G' S r eps) y').card : ℝ) ≤
        (6 / 25 : ℝ) *
          (2 * (PCP.DinurReingold.hammingDistance x y : ℝ) +
            PCP.DinurReingold.hammingDistance c (P.evalOutputs y)) := by
    have hrewrite : 3 * (theta * (D : ℝ)) / (eps * D) = 3 * theta / eps := by
      have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      field_simp
    rw [hrewrite] at hbound
    have hfactor :
        (2 * α + β) * (1 / 5 + 9 * (2 * α + β) / eps ^ 2 +
            3 * theta / eps) ≤
          (6 / 25) * (2 * α + β) := by
      have hnonneg : 0 ≤ 2 * α + β := by positivity
      nlinarith [hQ]
    have hT : (D : ℝ) * Fintype.card X.V / 2 = (M' : ℝ) := by
      exact_mod_cast hscale
    have hbound' :
        ((messageErrorSet G' (correctedWord G' S r eps) y').card : ℝ) ≤
          (2 * α + β) *
            (1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * theta / eps) *
              (M' : ℝ) := by
      calc
        _ ≤ (2 * α + β) *
            (1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * theta / eps) *
              (D : ℝ) * Fintype.card X.V / 2 := hbound
        _ = (2 * α + β) *
            (1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * theta / eps) *
              ((D : ℝ) * Fintype.card X.V / 2) := by ring
        _ = _ := by rw [hT]
    have hαeq : α * (M' : ℝ) =
        (PCP.DinurReingold.hammingDistance x y : ℝ) := by
      dsimp [α]
      field_simp
    have hβeq : β * (M' : ℝ) =
        (PCP.DinurReingold.hammingDistance c (P.evalOutputs y) : ℝ) := by
      dsimp [β]
      field_simp
    rw [← hαeq, ← hβeq]
    calc
      ((messageErrorSet G' (correctedWord G' S r eps) y').card : ℝ) ≤
          (2 * α + β) *
            (1 / 5 + 9 * (2 * α + β) / eps ^ 2 + 3 * theta / eps) *
              (M' : ℝ) := hbound'
      _ ≤ (6 / 25) * (2 * α + β) * (M' : ℝ) := by
        exact mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = (6 / 25) * (2 * (α * (M' : ℝ)) + β * (M' : ℝ)) := by ring
  have hout := labelledReductionRound_error_le_full X Lab hIn hOut S eps x y c
  have houtR :
      (PCP.DinurReingold.hammingDistance
        (labelledReductionRound X Lab hIn hOut S eps x c) y : ℝ) ≤
        ((messageErrorSet G' (correctedWord G' S r eps) y').card : ℝ) := by
    exact_mod_cast hout
  exact houtR.trans hfull

/-- Eighteen rounds halve the error: under the hypotheses of
`labelledReductionRound_lemma18_bound`, the output of `labelledReductionIter … 18` is within
`max (m / 2) (t / 2)` of `y`. -/
theorem labelledReductionIter_lemma18_bound
    {D n M M' k K : ℕ} {rho theta eps gamma : ℝ}
    (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hrho : rho = theta) (hD : 0 < D) (htheta : 0 ≤ theta)
    (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 27 * gamma / eps ^ 2 + 3 * theta / eps ≤ 6 / 25)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤ gamma * M)
    (hcheck : (PCP.DinurReingold.hammingDistance c
      ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) : ℝ) ≤ gamma * M) :
    (PCP.DinurReingold.hammingDistance
      (labelledReductionIter X Lab hIn hOut S eps x c 18) y : ℝ) ≤
      max ((PCP.DinurReingold.hammingDistance x y : ℝ) / 2)
        (PCP.DinurReingold.hammingDistance c
          ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) / 2) := by
  let m : ℝ := PCP.DinurReingold.hammingDistance x y
  let t : ℝ := PCP.DinurReingold.hammingDistance c
    ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y)
  let u : ℕ → ℝ := fun j =>
    PCP.DinurReingold.hammingDistance
      (labelledReductionIter X Lab hIn hOut S eps x c j) y
  have hm : m ≤ gamma * M := hmsg
  have ht : t ≤ gamma * M := hcheck
  have hm0 : 0 ≤ m := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hinv : ∀ j, u j ≤ gamma * M := by
    intro j
    induction j with
    | zero =>
        simpa [u, labelledReductionIter, m] using hm
    | succ j ih =>
        have hstep := labelledReductionRound_lemma18_bound X Lab hIn hOut S C hC
          hrho hD htheta heps hgamma hparam hSdist hk
          (labelledReductionIter X Lab hIn hOut S eps x c j) y c
          ih ht
        have hstep' : u (j + 1) ≤ (6 / 25 : ℝ) * (2 * u j + t) := by
          simpa [u, t, labelledReductionIter] using hstep
        have hnonneg : 0 ≤ gamma * M := by positivity
        have hbound : (6 / 25 : ℝ) * (2 * u j + t) ≤ gamma * M := by
          nlinarith [ht, ih]
        exact hstep'.trans hbound
  have hrec : ∀ j, u (j + 1) ≤
      (12 / 25 : ℝ) * u j + (6 / 25 : ℝ) * t := by
    intro j
    have hstep := labelledReductionRound_lemma18_bound X Lab hIn hOut S C hC
      hrho hD htheta heps hgamma hparam hSdist hk
      (labelledReductionIter X Lab hIn hOut S eps x c j) y c
      (hinv j) ht
    have hstep' : u (j + 1) ≤ (6 / 25 : ℝ) * (2 * u j + t) := by
      simpa [u, t, labelledReductionIter] using hstep
    nlinarith
  have haff : ∀ j, u j ≤
      (12 / 25 : ℝ) ^ j * m + (6 / 13 : ℝ) * t := by
    intro j
    induction j with
    | zero =>
        simp only [u, labelledReductionIter, m, pow_zero, one_mul]
        linarith [ht0]
    | succ j ih =>
        have hnonneg : 0 ≤ (12 / 25 : ℝ) := by norm_num
        calc
          u (j + 1) ≤ (12 / 25 : ℝ) * u j + (6 / 25 : ℝ) * t := hrec j
          _ ≤ (12 / 25 : ℝ) *
                ((12 / 25 : ℝ) ^ j * m + (6 / 13 : ℝ) * t) +
              (6 / 25 : ℝ) * t := by
            gcongr
          _ = (12 / 25 : ℝ) ^ (j + 1) * m + (6 / 13 : ℝ) * t := by
            rw [pow_succ]
            ring
  have hpow : (12 / 25 : ℝ) ^ 18 + 6 / 13 ≤ 1 / 2 := by
    norm_num
  have h18 : u 18 ≤ max (m / 2) (t / 2) := by
    by_cases hmt : m ≤ t
    ·
      have hbound : u 18 ≤ (max m t) / 2 := by
        have hma : m ≤ max m t := le_max_left _ _
        have hta : t ≤ max m t := le_max_right _ _
        have hnonneg : 0 ≤ max m t := by positivity
        have h18' := haff 18
        nlinarith [hpow]
      rw [max_eq_right hmt] at hbound
      have hmaxhalf : max (m / 2) (t / 2) = t / 2 :=
        max_eq_right (by linarith)
      rw [hmaxhalf]
      exact hbound
    · have htm : t ≤ m := le_of_not_ge hmt
      have hbound : u 18 ≤ (max m t) / 2 := by
        have hma : m ≤ max m t := le_max_left _ _
        have hta : t ≤ max m t := le_max_right _ _
        have hnonneg : 0 ≤ max m t := by positivity
        have h18' := haff 18
        nlinarith [hpow]
      rw [max_eq_left htm] at hbound
      have hmaxhalf : max (m / 2) (t / 2) = m / 2 :=
        max_eq_left (by linarith)
      rw [hmaxhalf]
      exact hbound
  simpa [u, m, t] using h18

/-! ## The fixed local code and dense explicit expander supply

This is the concrete Section V input to the recursive construction. Its only existential content
is the finite threshold above which the explicit dense expander family supplies a graph; the local
code, its circuit, and the circuit-size estimate are all constructed before that threshold is
chosen.
-/

/-- There are a local code on `Fin strongFiberDegree` with `q` check bits, where `0 < q` and
`4 q < strongFiberDegree`, of relative distance `1/1024`; a circuit for it of size at most
`q * strongFiberDegree`; and a threshold `M₀` such that for `M₀ ≤ M = 2 K` some expander with
spectral bound `strongFiberTheta` has at least `M` edges and `q n ≤ K`. -/
theorem exists_strong_padded_layer_supply :
    ∃ q : ℕ, ∃ S : LocalBinaryCode strongFiberDegree q,
      ∃ C : SharedBinaryEncoderCircuit strongFiberDegree q, ∃ M₀ : ℕ,
        (∀ z, C.evalOutputs z = S.check z) ∧
        C.size ≤ q * strongFiberDegree ∧
        0 < q ∧
        (∀ u z : Fin strongFiberDegree → Bool, u ≠ z →
          (1 / 1024 : ℝ) * strongFiberDegree ≤
            (PCP.DinurReingold.hammingDistance
              (localCodeword S u) (localCodeword S z) : ℝ)) ∧
        (∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
          ∃ n : ℕ, ∃ X : ExpanderGraphAt strongFiberDegree strongFiberTheta n,
            M ≤ Fintype.card X.E ∧ q * n ≤ K) ∧
        4 * q < strongFiberDegree := by
  obtain ⟨n, S₀, I, hdim, hIcard, hJcard, hsep, hnD, hn, hdist⟩ :=
    exists_strongSystematicLocalCode_with_distance
  let S := systematicLocalCode S₀ I hdim hIcard hsep hJcard
  let C := systematicLocalCodeSharedCircuit S₀ I hdim hIcard hsep hJcard
  have hCeval : C.evalOutputs = S.check := by
    funext z
    exact systematicLocalCodeSharedCircuit_eval
      S₀ I hdim hIcard hsep hJcard z
  have hCsize := systematicLocalCodeSharedCircuit_size_le
    S₀ I hdim hIcard hsep hJcard
  let q : ℕ := 256 * n - 1
  have hq : 0 < q := strongLocalCheckLength_pos n hn
  have hD : 0 < strongFiberDegree := strongFiberDegree_pos
  have h4q : 4 * q < strongFiberDegree := by
    dsimp [q]
    exact strongLocalCheckLength_four_lt_degree n hnD hn
  obtain ⟨M₀, hM₀⟩ := exists_dense_expander_for_half_layer
    hD hq h4q denseSizes_strongExpanderGraphAt
  refine ⟨q, S, C, M₀, ?_, ?_, hq, ?_, ?_⟩
  · intro z
    exact congrFun hCeval z
  · have hCsize' : C.size ≤ q * strongFiberDegree := by
      simpa [q, Nat.mul_comm] using hCsize
    exact hCsize'
  · intro u z huz
    simpa [S] using hdist u z huz
  · constructor
    · intro M K hM hK
      obtain ⟨n', X, hMcard, hqK⟩ := hM₀ M K hM hK
      exact ⟨n', X, hMcard, hqK⟩
    · exact h4q

/-- A round started from a message with its own check word returns that message. -/
theorem labelledReductionRound_fixed
    {D n M M' k K : ℕ} {rho eps : ℝ}
    (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (heps : 0 < eps) (hD : 0 < D)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x : Fin M → Bool) :
    labelledReductionRound X Lab hIn hOut S eps x
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x) = x := by
  have hfixed := correctedWord_exactTanner
    (regularGraphBipartiteGraph X.graph) S
    (labelledGraphMessage X Lab x) eps heps hD hSdist
  have htarget := labelledLayerWord_target X Lab hIn hOut S C hC x
  funext i
  let e : X.E := (Lab.edgeEquiv).symm (Fin.castLE hIn i)
  have heq := congrFun hfixed (Sum.inl e)
  have hindex : Lab.edgeEquiv e = Fin.castLE hIn i :=
    Lab.edgeEquiv.apply_symm_apply _
  have heq' := heq
  rw [← htarget] at heq'
  change correctedMessage (regularGraphBipartiteGraph X.graph) S
      (labelledLayerWord X Lab hOut x
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x)) eps e =
    labelledGraphMessage X Lab x e at heq'
  dsimp [labelledReductionRound]
  dsimp [labelledGraphMessage] at heq'
  rw [hindex] at heq'
  simpa [zeroExtendWord, i.isLt] using heq'

theorem labelledReductionIter_fixed
    {D n M M' k K : ℕ} {rho eps : ℝ}
    (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (heps : 0 < eps) (hD : 0 < D)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x : Fin M → Bool) :
    ∀ j, labelledReductionIter X Lab hIn hOut S eps x
        ((labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x) j = x := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [labelledReductionIter]
      rw [ih]
      exact labelledReductionRound_fixed X Lab hIn hOut S C hC heps hD hSdist x

/-! ## The `Fintype.equivFin` instance of the labelled reduction

Each `padded…` form below is the corresponding `labelled…` form at `ExpanderLabelling.ofCard`,
i.e. at the labelling read off `Fintype.equivFin`. -/

/-- `labelledCheckIndex` at the labelling `ExpanderLabelling.ofCard`. -/
def paddedCheckIndex
    {D n k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hOut : k * n ≤ K) (v : X.V) (q : Fin k) : Fin K :=
  labelledCheckIndex X (ExpanderLabelling.ofCard X rfl) hOut v q

theorem paddedCheckIndex_injective
    {D n k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hOut : k * n ≤ K) (hk : 0 < k) :
    Function.Injective (fun p : X.V × Fin k =>
      paddedCheckIndex X hOut p.1 p.2) :=
  labelledCheckIndex_injective X (ExpanderLabelling.ofCard X rfl) hOut hk

/-- `labelledLayerWord` at the labelling `ExpanderLabelling.ofCard`. -/
def paddedLayerWord
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hOut : k * n ≤ K)
    (x : Fin M → Bool) (c : Fin K → Bool) :
    X.E ⊕ (X.V × Fin k) → Bool :=
  labelledLayerWord X (ExpanderLabelling.ofCard X hE) hOut x c

/-- `labelledReductionRound` at the labelling `ExpanderLabelling.ofCard`. -/
def paddedReductionRound
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x : Fin M → Bool) (c : Fin K → Bool) : Fin M → Bool :=
  labelledReductionRound X (ExpanderLabelling.ofCard X hE) hIn hOut S eps x c

/-- `labelledReductionIter` at the labelling `ExpanderLabelling.ofCard`. -/
def paddedReductionIter
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x : Fin M → Bool) (c : Fin K → Bool) (j : ℕ) : Fin M → Bool :=
  labelledReductionIter X (ExpanderLabelling.ofCard X hE) hIn hOut S eps x c j

theorem paddedLayerWord_target
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z) (x : Fin M → Bool) :
    paddedLayerWord X hE hOut x
        ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x) =
      exactTannerWord (regularGraphBipartiteGraph X.graph) S
        (paddedGraphMessage X hE x) :=
  labelledLayerWord_target X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC x

theorem paddedLayer_messageErrorSet_card
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (x y : Fin M → Bool) (c : Fin K → Bool) :
    (messageErrorSet (regularGraphBipartiteGraph X.graph)
        (paddedLayerWord X hE hOut x c)
        (paddedGraphMessage X hE y)).card =
      PCP.DinurReingold.hammingDistance x y :=
  labelledLayer_messageErrorSet_card X (ExpanderLabelling.ofCard X hE) hIn hOut x y c

theorem paddedLayer_checkErrorSet_card_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool) :
    (checkErrorSet (regularGraphBipartiteGraph X.graph) S
        (paddedLayerWord X hE hOut x c)
        (paddedGraphMessage X hE y)).card ≤
      PCP.DinurReingold.hammingDistance c
        ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y) :=
  labelledLayer_checkErrorSet_card_le X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC hk x y c

theorem paddedReductionRound_error_le_full
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (eps : ℝ)
    (x y : Fin M → Bool) (c : Fin K → Bool) :
    PCP.DinurReingold.hammingDistance
        (paddedReductionRound X hE hIn hOut S eps x c) y ≤
      (messageErrorSet (regularGraphBipartiteGraph X.graph)
        (correctedWord (regularGraphBipartiteGraph X.graph) S
          (paddedLayerWord X hE hOut x c) eps)
        (paddedGraphMessage X hE y)).card :=
  labelledReductionRound_error_le_full X (ExpanderLabelling.ofCard X hE) hIn hOut S eps x y c

theorem paddedReductionRound_lemma18_bound
    {D n M M' k K : ℕ} {rho theta eps gamma : ℝ}
    (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hrho : rho = theta) (hD : 0 < D) (htheta : 0 ≤ theta)
    (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 27 * gamma / eps ^ 2 + 3 * theta / eps ≤ 6 / 25)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤ gamma * M)
    (hcheck : (PCP.DinurReingold.hammingDistance c
      ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y) : ℝ) ≤ gamma * M) :
    (PCP.DinurReingold.hammingDistance
      (paddedReductionRound X hE hIn hOut S eps x c) y : ℝ) ≤
      (6 / 25 : ℝ) *
        (2 * (PCP.DinurReingold.hammingDistance x y : ℝ) +
          PCP.DinurReingold.hammingDistance c
            ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y)) :=
  labelledReductionRound_lemma18_bound X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC
    hrho hD htheta heps hgamma hparam hSdist hk x y c hmsg hcheck

theorem paddedReductionIter_lemma18_bound
    {D n M M' k K : ℕ} {rho theta eps gamma : ℝ}
    (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (hrho : rho = theta) (hD : 0 < D) (htheta : 0 ≤ theta)
    (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 27 * gamma / eps ^ 2 + 3 * theta / eps ≤ 6 / 25)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (hk : 0 < k) (x y : Fin M → Bool) (c : Fin K → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤ gamma * M)
    (hcheck : (PCP.DinurReingold.hammingDistance c
      ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y) : ℝ) ≤ gamma * M) :
    (PCP.DinurReingold.hammingDistance
      (paddedReductionIter X hE hIn hOut S eps x c 18) y : ℝ) ≤
      max ((PCP.DinurReingold.hammingDistance x y : ℝ) / 2)
        (PCP.DinurReingold.hammingDistance c
          ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y) / 2) :=
  labelledReductionIter_lemma18_bound X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC
    hrho hD htheta heps hgamma hparam hSdist hk x y c hmsg hcheck

theorem paddedReductionRound_fixed
    {D n M M' k K : ℕ} {rho eps : ℝ}
    (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (heps : 0 < eps) (hD : 0 < D)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x : Fin M → Bool) :
    paddedReductionRound X hE hIn hOut S eps x
        ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x) = x :=
  labelledReductionRound_fixed X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC heps hD hSdist x

theorem paddedReductionIter_fixed
    {D n M M' k K : ℕ} {rho eps : ℝ}
    (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    (heps : 0 < eps) (hD : 0 < D)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x : Fin M → Bool) :
    ∀ j, paddedReductionIter X hE hIn hOut S eps x
        ((paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x) j = x :=
  labelledReductionIter_fixed X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC heps hD hSdist x

end

end Codes.Spielman
