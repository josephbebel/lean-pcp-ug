import Grassmann.Pseudorandom.FinePartition.Descent.TerminalNormalization
import Grassmann.Pseudorandom.FinePartition.Partition

/-!
# Lemma A.3 of TR18-006: normalized balanced terminal basis

The last step of the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006, Appendix A).  The iteration of that proof stops
at a *balanced terminal block*: a subspace `W ≤ P × Q` whose projections `W_P` and `W_Q` have the
same dimension.  Its basis consists of `C₁ = {p_i + σ(q_{Ω₁}) : i ∈ Ω₁ ∪ Ω₂}` (the family A₁₀ of
basis (19)) and `C₂ = {q_j : j ∈ Ω₂}` (the family A₁₁).  The first step recovers the A₁₁ vectors
as a basis of the whole pure-`Q` part `pureQ W = W ∩ ({0} ⊕ Q)` (`exists_pureQBasis`); the A₁₀
graph vectors are then normalized so that their `Q`-components lie in a fixed complement of the
pure-`Q` image (`exists_normalizedA10Graph`), which does not change the span.  This is the
paper's "eliminate dependency of the former on the latter".  The result is
`exists_normalizedTerminalBasis`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

universe u v w x y

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- An independent family `qOmega2` in `Q` spanning the image of `pureQ W` in `Q`
(`terminalPureQImage W`) lifts along `q ↦ (0, q)` to a basis of `pureQ W`: these are the A₁₁
vectors `q_j`, `j ∈ Ω₂`. -/
theorem exists_pureQBasis
    (W : Submodule K (P × Q))
    {omega2 : Type y}
    (qOmega2 : omega2 → Q)
    (hqIndependent : LinearIndependent K qOmega2)
    (hqSpan : Submodule.span K (Set.range qOmega2) =
      terminalPureQImage W) :
    ∃ pureBasis : Module.Basis omega2 K ↥(pureQ W),
      ∀ j : omega2,
        ((pureBasis j : pureQ W) : P × Q) =
          LinearMap.inr K P Q (qOmega2 j) := by
  let cAmbient : omega2 → P × Q := fun j =>
    LinearMap.inr K P Q (qOmega2 j)
  have hcMem : ∀ j, cAmbient j ∈ pureQ W := by
    intro j
    rw [← pureQ_snd W]
    refine ⟨qOmega2 j, ?_, rfl⟩
    change qOmega2 j ∈ terminalPureQImage W
    rw [← hqSpan]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hcIndependent : LinearIndependent K cAmbient := by
    apply LinearIndependent.of_comp (LinearMap.snd K P Q)
    have hcomp : (LinearMap.snd K P Q) ∘ cAmbient = qOmega2 := by
      funext j
      rfl
    rw [hcomp]
    exact hqIndependent
  have hcAsInr : cAmbient = (LinearMap.inr K P Q) ∘ qOmega2 := by
    rfl
  have hcSpan : Submodule.span K (Set.range cAmbient) = pureQ W := by
    rw [hcAsInr, Set.range_comp, ← Submodule.map_span, hqSpan,
      pureQ_snd]
  let cPure : omega2 → pureQ W := fun j => ⟨cAmbient j, hcMem j⟩
  have hcPureIndependent : LinearIndependent K cPure := by
    apply LinearIndependent.of_comp (pureQ W).subtype
    have hcomp : (pureQ W).subtype ∘ cPure = cAmbient := by
      funext j
      rfl
    rw [hcomp]
    exact hcIndependent
  have hcPureSpan : Submodule.span K (Set.range cPure) = ⊤ := by
    apply Submodule.map_injective_of_injective
      (pureQ W).subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hrange : (pureQ W).subtype '' Set.range cPure =
        Set.range cAmbient := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, hcSpan]
  let pureBasis : Module.Basis omega2 K ↥(pureQ W) :=
    Module.Basis.mk hcPureIndependent (by rw [hcPureSpan])
  refine ⟨pureBasis, ?_⟩
  intro j
  simp only [pureBasis, Module.Basis.mk_apply]
  rfl

/-- Normalization of the terminal A₁₀ graph family.  Given vectors `rawGraph i ∈ W` whose first
coordinates `pOmega i` form a basis of `W_P`, there are vectors of `W` with the same first
coordinates and with second coordinates in `terminalSupportedQ W`; they are independent, their
span is disjoint from `pureQ W`, and together with `pureQ W` they span `W`. -/
theorem exists_normalizedA10Graph
    (W : Submodule K (P × Q))
    {omega : Type x} (rawGraph : omega → P × Q)
    (pOmega : omega → P)
    (hrawMem : ∀ i, rawGraph i ∈ W)
    (hpIndependent : LinearIndependent K pOmega)
    (hpSpan : Submodule.span K (Set.range pOmega) =
      W.map (LinearMap.fst K P Q))
    (hrawFst : ∀ i, (rawGraph i).1 = pOmega i) :
    ∃ normalizedGraph : omega → P × Q,
      (∀ i, normalizedGraph i ∈ W) ∧
      (∀ i, (normalizedGraph i).1 = pOmega i) ∧
      (∀ i, (normalizedGraph i).2 ∈ terminalSupportedQ W) ∧
      LinearIndependent K normalizedGraph ∧
      Disjoint (Submodule.span K (Set.range normalizedGraph))
        (pureQ W) ∧
      Submodule.span K (Set.range normalizedGraph) ⊔
          pureQ W =
        W := by
  let pureQImage := terminalPureQImage W
  let complementQ := terminalPureQComplement W
  have hCompl : IsCompl pureQImage complementQ :=
    terminalPureQComplement_isCompl W
  let normalizedGraph : omega → P × Q := fun i =>
    normalizeGraph pureQImage complementQ hCompl (rawGraph i)
  have hPure : pureQImage.map (LinearMap.inr K P Q) ≤ W := by
    change ((pureQ W).map (LinearMap.snd K P Q)).map
        (LinearMap.inr K P Q) ≤ W
    rw [pureQ_snd]
    exact inf_le_left
  have hmem : ∀ i, normalizedGraph i ∈ W := by
    intro i
    exact normalizedGraph_mem pureQImage complementQ hCompl W
      hPure (hrawMem i)
  have hfst : ∀ i, (normalizedGraph i).1 = pOmega i := by
    intro i
    change
      (normalizeGraph pureQImage complementQ hCompl
        (rawGraph i)).1 = pOmega i
    rw [normalizedGraph_fst]
    exact hrawFst i
  have hsnd : ∀ i, (normalizedGraph i).2 ∈ terminalSupportedQ W := by
    intro i
    refine ⟨?_, ?_⟩
    · exact ⟨normalizedGraph i, hmem i, rfl⟩
    · exact normalizedGraph_snd_mem
        pureQImage complementQ hCompl (rawGraph i)
  have hfstIndependent : LinearIndependent K (fun i => (normalizedGraph i).1) := by
    have hfamily : (fun i => (normalizedGraph i).1) = pOmega := by
      funext i
      exact hfst i
    rw [hfamily]
    exact hpIndependent
  have hIndependent : LinearIndependent K normalizedGraph := by
    apply LinearIndependent.of_comp (LinearMap.fst K P Q)
    have hcomp : (LinearMap.fst K P Q) ∘ normalizedGraph =
        fun i => (normalizedGraph i).1 := by
      funext i
      rfl
    rw [hcomp]
    exact hfstIndependent
  have hcover : ∀ w ∈ W,
      w.1 ∈ Submodule.span K (Set.range (fun i => (normalizedGraph i).1)) := by
    intro w hw
    have hfamily : (fun i => (normalizedGraph i).1) = pOmega := by
      funext i
      exact hfst i
    rw [hfamily, hpSpan]
    exact ⟨w, hw, rfl⟩
  have hsplit := graph_pureQ_isInternalDirectSum
    W normalizedGraph hmem hfstIndependent hcover
  exact ⟨normalizedGraph, hmem, hfst, hsnd, hIndependent, hsplit.1, hsplit.2⟩

/-- A normalized basis of a balanced terminal block `W ≤ P × Q`: index types `omega1` (`Ω₁`) and
`omega2` (`Ω₂`), independent families spanning the `P`-projection, the pure-`Q` image and the
supported correction space `terminalSupportedQ W`, and a basis of `W` whose A₁₀ rows
`p_i + σ(q_{Ω₁})` have first coordinate `pOmega i` and second coordinate in the span of
`qOmega1`, and whose A₁₁ rows are the pure vectors `(0, qOmega2 j)`.
Naming this dependent object keeps the type of `exists_normalizedTerminalBasis` small enough
to elaborate at the default heartbeat limit. -/
structure NormalizedTerminalBasis
    (W : Submodule K (P × Q)) where
  omega1 : Type (max v w)
  omega2 : Type (max v w)
  fintypeOmega1 : Fintype omega1
  fintypeOmega2 : Fintype omega2
  pOmega : (omega1 ⊕ omega2) → P
  qOmega2 : omega2 → Q
  pOmega_independent : LinearIndependent K pOmega
  pOmega_span : Submodule.span K (Set.range pOmega) =
    W.map (LinearMap.fst K P Q)
  qOmega2_independent : LinearIndependent K qOmega2
  qOmega2_span : Submodule.span K (Set.range qOmega2) =
    terminalPureQImage W
  qOmega1 : omega1 → Q
  qOmega1_independent : LinearIndependent K qOmega1
  qOmega1_span : Submodule.span K (Set.range qOmega1) =
    terminalSupportedQ W
  qOmega_independent : LinearIndependent K (Sum.elim qOmega1 qOmega2)
  qOmega_span : Submodule.span K (Set.range (Sum.elim qOmega1 qOmega2)) =
    W.map (LinearMap.snd K P Q)
  normalizedBasis : Module.Basis (((omega1 ⊕ omega2)) ⊕ omega2) K ↥W
  a10_fst : ∀ i : omega1 ⊕ omega2,
    ((normalizedBasis (Sum.inl i) : ↥W) : P × Q).1 = pOmega i
  a10_snd_mem : ∀ i : omega1 ⊕ omega2,
    ((normalizedBasis (Sum.inl i) : ↥W) : P × Q).2 ∈
      Submodule.span K (Set.range qOmega1)
  a11_fst : ∀ j : omega2,
    ((normalizedBasis (Sum.inr j) : ↥W) : P × Q).1 = 0
  a11_snd : ∀ j : omega2,
    ((normalizedBasis (Sum.inr j) : ↥W) : P × Q).2 = qOmega2 j

/-- Terminal step of Lemma A.3: a balanced block `W` (`dim W_P = dim W_Q`) has a
`NormalizedTerminalBasis`, made of the A₁₀ vectors `p_i + σ(q_{Ω₁})`, `i ∈ Ω₁ ∪ Ω₂`, whose
corrections lie in the span of an `Ω₁`-indexed family in `Q`, and the A₁₁ vectors `q_j`,
`j ∈ Ω₂`. -/
theorem exists_normalizedTerminalBasis
    [FiniteDimensional K (P × Q)]
    (W : Submodule K (P × Q))
    (hbal : Module.finrank K ↥(W.map (LinearMap.fst K P Q)) =
      Module.finrank K ↥(W.map (LinearMap.snd K P Q))) :
    Nonempty (NormalizedTerminalBasis W) := by
  obtain ⟨omega1, omega2, hfOmega1, hfOmega2, pOmega, qOmega2, oldBasis,
      hpIndependent, hpSpan, hqIndependent, hqSpan, ha10Fst, _, _⟩ :=
    terminal_omegaPartition (K := K) W hbal
  let : Fintype omega1 := hfOmega1
  let : Fintype omega2 := hfOmega2
  let : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  let : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  have hcard := terminalSupportedQ_card_eq W hbal pOmega qOmega2
    hpIndependent hpSpan hqIndependent hqSpan
  obtain ⟨qOmega1, hqOmega1Independent, hqOmega1Span⟩ :=
    exists_terminalSupportedQBasis W hcard
  obtain ⟨pureBasis, hpureBasis⟩ :=
    exists_pureQBasis W qOmega2 hqIndependent hqSpan
  obtain ⟨normalizedGraph, _, hgraphFst, hgraphSnd,
      hgraphIndependent, hgraphDisjoint, hgraphSup⟩ :=
    exists_normalizedA10Graph W
      (fun i => ((oldBasis (Sum.inl i) : W) : P × Q)) pOmega
      (fun i => (oldBasis (Sum.inl i)).2)
      hpIndependent hpSpan ha10Fst
  obtain ⟨normalizedBasis, hnormalizedBasis⟩ :=
    splice_basis W (pureQ W) normalizedGraph
      hgraphIndependent hgraphDisjoint hgraphSup pureBasis
  have hqOmegaDisjoint :
      Disjoint (Submodule.span K (Set.range qOmega1))
        (Submodule.span K (Set.range qOmega2)) := by
    rw [hqOmega1Span, hqSpan]
    exact
      ((terminalPureQComplement_isCompl W).disjoint.mono_right
        inf_le_right).symm
  have hqOmegaIndependent : LinearIndependent K (Sum.elim qOmega1 qOmega2) :=
    LinearIndependent.sum_type hqOmega1Independent hqIndependent hqOmegaDisjoint
  have hqOmegaSpan :
      Submodule.span K (Set.range (Sum.elim qOmega1 qOmega2)) =
        W.map (LinearMap.snd K P Q) := by
    rw [Set.Sum.elim_range, Submodule.span_union, hqOmega1Span, hqSpan, sup_comm,
      terminalPureQImage_sup_supportedQ W]
  refine ⟨{
    omega1 := omega1
    omega2 := omega2
    fintypeOmega1 := inferInstance
    fintypeOmega2 := inferInstance
    pOmega := pOmega
    qOmega2 := qOmega2
    pOmega_independent := hpIndependent
    pOmega_span := hpSpan
    qOmega2_independent := hqIndependent
    qOmega2_span := hqSpan
    qOmega1 := qOmega1
    qOmega1_independent := hqOmega1Independent
    qOmega1_span := hqOmega1Span
    qOmega_independent := hqOmegaIndependent
    qOmega_span := hqOmegaSpan
    normalizedBasis := normalizedBasis
    a10_fst := ?_
    a10_snd_mem := ?_
    a11_fst := ?_
    a11_snd := ?_ }⟩
  · intro i
    rw [hnormalizedBasis]
    exact hgraphFst i
  · intro i
    rw [hnormalizedBasis]
    rw [hqOmega1Span]
    exact hgraphSnd i
  · intro j
    rw [hnormalizedBasis]
    change (((pureBasis j : pureQ W) : P × Q)).1 = 0
    rw [hpureBasis j]
    rfl
  · intro j
    rw [hnormalizedBasis]
    change (((pureBasis j : pureQ W) : P × Q)).2 = qOmega2 j
    rw [hpureBasis j]
    rfl

end FinePartition
end Grassmann.Pseudorandom
