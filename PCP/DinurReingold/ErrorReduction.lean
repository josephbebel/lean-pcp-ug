import PCP.DinurReingold.Basic
import PCP.DinurReingold.HittingSets

/-!
# Serial error reduction (Dinur–Reingold, "Assignment Testers", §4.2)

This file formalizes Lemma 4.7 (Derandomized Serial Error Reduction) of Dinur & Reingold,
*Assignment Testers: Towards a Combinatorial Proof of the PCP Theorem*: given an
`AssignmentTester` `A` with error `ε`, and a hitting-set family
(`PCP.DinurReingold.HittingSetFamily`) witnessing Lemma 2.4's parameters
`μ = 1 - ε` (the guaranteed old-circuit rejection fraction under any `δ`-far assignment) and an
arbitrary target `β`, Corollary 2.5's aggregation (`PCP.DinurReingold.aggregateCircuits`)
produces a new `AssignmentTester` with the *same* distance parameter `δ`, error `β`, and query
complexity `k * q` (`k` the hitting-set family's tuple width).

The theorem `exists_serialErrorReduction` takes the hitting-set family as an input;
`PCP.DinurReingold.exists_hittingSetFamily` supplies such a family from the expander-walk
hitter. The preceding lemmas bound the query complexity of the aggregated circuits and show that
each depends only on the union of the supports of the old circuits it combines.

Lemma 4.6 (naive Serial Error Reduction, `Aᵏ` circuits with `R' = R^ℓ`, no hitting set needed) is
not formalized: the paper uses it only to motivate Lemma 4.7.
-/

namespace PCP.DinurReingold
section
namespace AssignmentTester

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {φ : (X → Bool) → Prop} {R q : ℕ} {δ ε : ℝ}

noncomputable section

/-- The support of the new, aggregated circuit `i`: the union of the supports of the `k` old
circuits `A.support (Fam.F i j)`. -/
def serialSupport (A : AssignmentTester X Y φ R q δ ε) {M k : ℕ} {β : ℝ}
    (Fam : HittingSetFamily R M k (1 - ε) β) (i : Fin M) : Finset (X ⊕ Y) :=
  Finset.univ.biUnion fun j : Fin k => A.support (Fam.F i j)

/-- Each aggregated circuit reads at most `k * q` variables. -/
theorem serialSupport_card_le (A : AssignmentTester X Y φ R q δ ε) {M k : ℕ} {β : ℝ}
    (Fam : HittingSetFamily R M k (1 - ε) β) (i : Fin M) :
    (A.serialSupport Fam i).card ≤ k * q := by
  calc (A.serialSupport Fam i).card
      ≤ ∑ j : Fin k, (A.support (Fam.F i j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, q := Finset.sum_le_sum fun j _ => A.support_card_le (Fam.F i j)
    _ = k * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Membership in an old circuit's support implies membership in the new circuit's (union)
support. -/
theorem mem_serialSupport_of_mem (A : AssignmentTester X Y φ R q δ ε) {M k : ℕ} {β : ℝ}
    (Fam : HittingSetFamily R M k (1 - ε) β) (i : Fin M) (j : Fin k)
    {z : X ⊕ Y} (hz : z ∈ A.support (Fam.F i j)) : z ∈ A.serialSupport Fam i :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩

/-- The serial aggregate depends only on the union of the old circuit supports. -/
theorem serialAggregate_reads_serialSupport (A : AssignmentTester X Y φ R q δ ε)
    {M k : ℕ} {β : ℝ} (Fam : HittingSetFamily R M k (1 - ε) β) (i : Fin M)
    (a a' : X → Bool) (b b' : Y → Bool)
    (ha : ∀ x, Sum.inl x ∈ A.serialSupport Fam i → a x = a' x)
    (hb : ∀ y, Sum.inr y ∈ A.serialSupport Fam i → b y = b' y) :
    aggregateCircuits (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2)
        Fam i (a, b) =
      aggregateCircuits (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2)
        Fam i (a', b') := by
  have hEq : ∀ j : Fin k, A.ψ (Fam.F i j) a b = A.ψ (Fam.F i j) a' b' := by
    intro j
    apply A.reads_support (Fam.F i j) a a' b b'
    · intro x hx
      exact ha x (A.mem_serialSupport_of_mem Fam i j hx)
    · intro y hy
      exact hb y (A.mem_serialSupport_of_mem Fam i j hy)
  simp only [aggregateCircuits_apply, decide_eq_decide]
  exact forall_congr' fun j => by rw [hEq j]

/-- **Lemma 4.7** (Derandomized Serial Error Reduction).

Given an assignment tester `A` with parameters `(R, q, δ, ε)` and a hitting-set family witnessing
Lemma 2.4 for `N = R`, `μ = 1 - ε` (the fraction of old circuits any `δ`-far assignment already
forces to reject, by `A.soundness`), and an arbitrary target `β`, Corollary 2.5's aggregation
produces a new assignment tester with parameters `(M, k * q, δ, β)`: the same distance parameter
`δ`, the hitting-set family's target error `β`, `M` output circuits, and query complexity bounded
by `k * q` (each new circuit is the AND of `k` old circuits, each reading at most `q` variables).

This matches the paper's own claimed parameters (with `R' = M = poly(1/β) · R` and
`q' = O(k · q) = O(log(1/β)/(1-ε) · q)`, both left implicit here since `M`/`k` are supplied
directly by the hypothesis `Fam` rather than derived from an asymptotic existence bound — see
`exists_hittingSetFamily`'s docstring). -/
theorem exists_serialErrorReduction (A : AssignmentTester X Y φ R q δ ε)
    {M k : ℕ} {β : ℝ} (Fam : HittingSetFamily R M k (1 - ε) β) :
    Nonempty (AssignmentTester X Y φ M (k * q) δ β) := by
  refine ⟨{
    ψ := fun i a b => aggregateCircuits (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2)
      Fam i (a, b)
    support := A.serialSupport Fam
    support_card_le := A.serialSupport_card_le Fam
    reads_support := A.serialAggregate_reads_serialSupport Fam
    completeness := ?_
    soundness := ?_ }⟩
  · intro a ha
    obtain ⟨b, hb⟩ := A.completeness a ha
    refine ⟨b, fun i => ?_⟩
    exact aggregateCircuits_true_of_forall
      (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2) Fam (a, b) hb i
  · intro a hfar b
    have hacc : ((Finset.univ.filter fun n : Fin R =>
        (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2) n (a, b) = true).card : ℝ)
        ≤ (1 - (1 - ε)) * R := by
      simpa only [show (1 : ℝ) - (1 - ε) = ε by ring] using A.soundness a hfar b
    exact card_accept_aggregateCircuits_le
      (fun n (z : (X → Bool) × (Y → Bool)) => A.ψ n z.1 z.2) Fam (a, b) hacc

end

end AssignmentTester
end
end PCP.DinurReingold
