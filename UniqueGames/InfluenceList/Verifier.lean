import UniqueGames.InfluenceList.Composition

/-!
# Folded long-code proofs and dictator completeness

`UniqueGames.InfluenceList.Composition` works with abstract partition families over the outer
vertices of a permutation (unique) game. This file instantiates them with the answer-fiber
partitions of folded `q`-ary long-code tables, derives soundness of the resulting verifier from
the influence-list soundness statements, and proves completeness: the dictator encodings of an
outer labeling have inner value at least the noisy-dictator value times the fraction of
satisfied edges.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The answer-fiber partition attached to a q-ary long-code table. -/
def longCodeFiberPartition
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) :
    LongCodeInfluencePartition q R :=
  fun a => longCodeFiber F a

/-- Fiber partitions are pointwise nonnegative. -/
theorem longCodeFiberPartition_nonneg
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) :
    LongCodeInfluencePartitionNonneg
      (longCodeFiberPartition (q := q) (R := R) F) := by
  intro a x
  by_cases hxa : F x = a <;> simp [longCodeFiberPartition, longCodeFiber, hxa]

/-- Fiber partitions sum to one pointwise. -/
theorem longCodeFiberPartition_sumsToOne
    {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) :
    LongCodeInfluencePartitionSumsToOne
      (longCodeFiberPartition (q := q) (R := R) F) := by
  intro x
  exact sum_longCodeFiber_eq_one (q := q) (R := R) F x

/-- Folded fiber partitions have balanced answer means. -/
theorem longCodeFiberPartition_balanced
    {q R : ℕ} [NeZero q] {F : LongCodeFunc q R}
    (hF : LongCodeFolded F) :
    LongCodeInfluencePartitionBalanced
      (longCodeFiberPartition (q := q) (R := R) F) := by
  intro a
  exact avg_longCodeFiber_eq_inv (q := q) (R := R) hF a

/-- Self-cross acceptance of a fiber partition is the usual long-code acceptance. -/
theorem longCodePartitionCrossAcceptance_fiberPartition_self_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (F : LongCodeFunc q R) :
    longCodePartitionCrossAcceptance (q := q) (R := R) ρ
        (longCodeFiberPartition (q := q) (R := R) F)
        (longCodeFiberPartition (q := q) (R := R) F)
      =
    longCodeAcceptance (q := q) (R := R) ρ F := by
  simpa [longCodePartitionCrossAcceptance, longCodeFiberPartition] using
    (longCodeAcceptance_eq_sum_inner_fiber_noise (q := q) (R := R) ρ F).symm

/--
Transporting the right compatible dictator fibers by the edge permutation gives
the left dictator fibers.
-/
theorem longCodeTransportPartition_fiberPartition_dictator_compatible
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (i : Fin R) :
    longCodeTransportPartition (q := q) (R := R) π
        (longCodeFiberPartition (q := q) (R := R)
          (longCodeDictator (q := q) (R := R) (π i)))
      =
    longCodeFiberPartition (q := q) (R := R)
      (longCodeDictator (q := q) (R := R) i) := by
  funext a x
  simp [longCodeTransportPartition, longCodeFiberPartition, longCodePermuteRealFunc,
    longCodeFiber, longCodeDictator_covariant]

/-- Compatible dictators have the standard noisy dictator cross value. -/
theorem longCodeTransportedPartitionCrossAcceptance_dictator_compatible_eq
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R)) (ρ : ℝ) (i : Fin R) :
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ
        (longCodeFiberPartition (q := q) (R := R)
          (longCodeDictator (q := q) (R := R) i))
        (longCodeFiberPartition (q := q) (R := R)
          (longCodeDictator (q := q) (R := R) (π i)))
      =
    ρ + (1 - ρ) / q := by
  rw [longCodeTransportedPartitionCrossAcceptance,
    longCodeTransportPartition_fiberPartition_dictator_compatible]
  rw [longCodePartitionCrossAcceptance_fiberPartition_self_eq]
  exact longCodeAcceptance_dictator_eq (q := q) (R := R) ρ i

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- A folded q-ary long-code proof table at every outer vertex. -/
structure FoldedProofFamily (q : ℕ) [NeZero q] where
  table : G.V → LongCodeFunc q R
  folded : ∀ v, LongCodeFolded (table v)

/-- The partition family induced by a folded proof family. -/
def FoldedProofFamily.toVertexPartitionFamily
    {q : ℕ} [NeZero q] (F : G.FoldedProofFamily q) :
    G.VertexPartitionFamily q where
  table := fun v => longCodeFiberPartition (q := q) (R := R) (F.table v)
  nonneg := fun v => longCodeFiberPartition_nonneg (q := q) (R := R) (F.table v)
  sumsToOne := fun v => longCodeFiberPartition_sumsToOne (q := q) (R := R) (F.table v)
  balanced := fun v => longCodeFiberPartition_balanced (q := q) (R := R) (F.folded v)

/-- Inner value of a folded proof family: `innerValue` of its fiber-partition family. -/
def foldedInnerValue
    {q : ℕ} [NeZero q] (ρ : ℝ) (F : G.FoldedProofFamily q) : ℝ :=
  G.innerValue (q := q) ρ F.toVertexPartitionFamily

/-- Folded proof soundness from local influence-list soundness and outer list soundness. -/
theorem foldedInnerValue_le_of_listSound
    {q : ℕ} [NeZero q] {ρ τ θ ν : ℝ} {Ldeg N : ℕ}
    (hlocal : LongCodeInfluenceListLocalSoundness q ρ τ Ldeg θ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_listSound hlocal hListSound
    F.toVertexPartitionFamily hθ hN hτ_le_one

/--
Folded proof soundness directly from the per-fiber two-function theorem and
outer list soundness.
-/
theorem foldedInnerValue_le_of_twoFunction_listSound
    {q : ℕ} [NeZero q] {ρ fiberBound τ θ ν : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ fiberBound Ldeg θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hfiber_sum : (q : ℝ) * fiberBound ≤ τ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_twoFunction_listSound
    hanalytic hρ hfiber_sum hListSound
    F.toVertexPartitionFamily hθ hN hτ_le_one

/-- A vertex labeling satisfies a permutation edge. -/
def edgeSatisfied (lab : G.V → Fin R) (e : G.E) : Prop :=
  G.perm e (lab (G.source e)) = lab (G.target e)

/-- Uniform satisfied-edge fraction of a deterministic outer labeling. -/
def value (lab : G.V → Fin R) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.edgeSatisfied lab e then 1 else 0

/-- The dictator proof family of an outer labeling: vertex `v` gets the long-code dictator of
its label `lab v`. -/
def dictatorProofFamily
    {q : ℕ} [NeZero q] (lab : G.V → Fin R) : G.FoldedProofFamily q where
  table := fun v => longCodeDictator (q := q) (R := R) (lab v)
  folded := fun v => longCodeDictator_folded (q := q) (R := R) (lab v)

/-- On a satisfied edge, the dictator tables have the standard noisy-dictator cross value. -/
theorem dictator_edge_crossAcceptance_eq_of_satisfied
    {q : ℕ} [NeZero q] (ρ : ℝ) (lab : G.V → Fin R) {e : G.E}
    (hsat : G.edgeSatisfied lab e) :
    longCodeTransportedPartitionCrossAcceptance (q := q) (R := R)
        (G.perm e) ρ
        ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
        ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e))
      =
    ρ + (1 - ρ) / q := by
  unfold edgeSatisfied at hsat
  simp [FoldedProofFamily.toVertexPartitionFamily, dictatorProofFamily, ← hsat,
    longCodeTransportedPartitionCrossAcceptance_dictator_compatible_eq]

/--
Completeness: the dictator proof family of `lab` has inner value at least the noisy-dictator
value times the fraction of edges `lab` satisfies.
-/
theorem dictator_foldedInnerValue_ge
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (lab : G.V → Fin R) :
    (ρ + (1 - ρ) / q) * G.value lab
      ≤
    G.foldedInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
  classical
  let c : ℝ := ρ + (1 - ρ) / q
  let I : G.E → ℝ := fun e => if G.edgeSatisfied lab e then 1 else 0
  have hpoint : ∀ e : G.E,
      c * I e ≤
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R)
          (G.perm e) ρ
          ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
          ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e)) := by
    intro e
    by_cases hsat : G.edgeSatisfied lab e
    · rw [show I e = 1 by simp [I, hsat]]
      simp [c, G.dictator_edge_crossAcceptance_eq_of_satisfied (q := q) ρ lab hsat]
    · have hnonneg :
          0 ≤ longCodeTransportedPartitionCrossAcceptance (q := q) (R := R)
            (G.perm e) ρ
            ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.source e))
            ((G.dictatorProofFamily (q := q) lab).toVertexPartitionFamily.table (G.target e)) := by
        exact longCodeTransportedPartitionCrossAcceptance_nonneg
          (q := q) (R := R) hρ (G.perm e)
          (longCodeFiberPartition_nonneg (q := q) (R := R)
            (longCodeDictator (q := q) (R := R) (lab (G.source e))))
          (longCodeFiberPartition_nonneg (q := q) (R := R)
            (longCodeDictator (q := q) (R := R) (lab (G.target e))))
      rw [show I e = 0 by simp [I, hsat]]
      simpa using hnonneg
  have havg :
      Probability.avg (fun e : G.E => c * I e)
        ≤
      G.foldedInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
    unfold foldedInnerValue innerValue
    exact influenceListAvg_le_avg_of_mono hpoint
  have hlin :
      Probability.avg (fun e : G.E => c * I e) = c * G.value lab := by
    unfold value
    simpa [I] using influenceListAvg_const_add_mul (α := G.E) (0 : ℝ) c I
  simpa [c, mul_comm] using hlin ▸ havg

end PermutationOuter

end

end
end UniqueGames
