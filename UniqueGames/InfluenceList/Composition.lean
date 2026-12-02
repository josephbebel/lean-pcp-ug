import UniqueGames.InfluenceList.Analytic

/-!
# Composition with a permutation outer game

This file proves the finite composition step of influence-list soundness: from the pointwise
local influence-list inequality to global soundness of the composed long-code test against an
outer permutation game whose bounded-list value is small.  The analytic input is stated
separately in `UniqueGames.InfluenceList.Analytic`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Uniform-average monotonicity over a finite type. -/
theorem influenceListAvg_le_avg_of_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) : Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ha => hfg a) (by positivity)

/-- Uniform average of an affine expression. -/
theorem influenceListAvg_const_add_mul
    {α : Type*} [Fintype α] [Nonempty α] (τ c : ℝ) (I : α → ℝ) :
    Probability.avg (fun a : α => τ + c * I a) = τ + c * Probability.avg I := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
  rw [nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero]
  rw [Finset.card_univ]
  ring

/--
A finite outer unique game whose constraints are permutations of one common
label-coordinate space `Fin R`.
-/
structure PermutationOuter (R : ℕ) [NeZero R] where
  V : Type*
  E : Type*
  vFintype : Fintype V
  eFintype : Fintype E
  eNonempty : Nonempty E
  source : E → V
  target : E → V
  perm : E → Equiv.Perm (Fin R)

attribute [instance] PermutationOuter.vFintype
attribute [instance] PermutationOuter.eFintype
attribute [instance] PermutationOuter.eNonempty

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- A bounded-list assignment satisfies an outer edge if the endpoint lists contain a compatible
pair. -/
def listSatisfied (L : G.V → Finset (Fin R)) (e : G.E) : Prop :=
  ∃ i : Fin R, i ∈ L (G.source e) ∧ G.perm e i ∈ L (G.target e)

/-- Uniform list-satisfied edge fraction. -/
def listValue (L : G.V → Finset (Fin R)) : ℝ := by
  classical
  exact Probability.avg fun e : G.E => if G.listSatisfied L e then 1 else 0

/-- Bounded-list soundness for the outer permutation game: every assignment of lists of size at
most `N` satisfies at most a `ν` fraction of the edges. -/
def ListSound (N : ℕ) (ν : ℝ) : Prop :=
  ∀ L : G.V → Finset (Fin R),
    (∀ v, (L v).card ≤ N) →
      G.listValue L ≤ ν

/-- A family of q-ary long-code partition endpoints over the outer vertices. -/
structure VertexPartitionFamily (q : ℕ) [NeZero q] where
  table : G.V → LongCodeInfluencePartition q R
  nonneg : ∀ v, LongCodeInfluencePartitionNonneg (table v)
  sumsToOne : ∀ v, LongCodeInfluencePartitionSumsToOne (table v)
  balanced : ∀ v, LongCodeInfluencePartitionBalanced (table v)

/-- Decoded influence-score lists at every outer vertex. -/
def decodedScoreLists
    {q : ℕ} [NeZero q] (Ldeg : ℕ) (θ : ℝ)
    (P : G.VertexPartitionFamily q) (v : G.V) : Finset (Fin R) :=
  longCodeInfluenceScoreList (q := q) (R := R) Ldeg θ (P.table v)

/-- Uniform inner value obtained by averaging the local cross acceptance over outer edges. -/
def innerValue
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (P : G.VertexPartitionFamily q) : ℝ :=
  Probability.avg fun e : G.E =>
    longCodeTransportedPartitionCrossAcceptance
      (q := q) (R := R) (G.perm e) ρ
      (P.table (G.source e)) (P.table (G.target e))

/-- The decoded score lists have the cardinality promised by the score mass budget. -/
theorem decodedScoreLists_card_le
    {q : ℕ} [NeZero q] (Ldeg : ℕ) {θ : ℝ} {N : ℕ}
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (v : G.V) :
    ((G.decodedScoreLists (q := q) Ldeg θ P v).card) ≤ N := by
  have hcard_real :
      ((G.decodedScoreLists (q := q) Ldeg θ P v).card : ℝ)
        ≤
      ((Ldeg : ℝ) * (1 - 1 / q)) / θ := by
    exact longCodeInfluenceScoreList_card_le_of_partition
      (q := q) (R := R) Ldeg θ hθ
      (P.nonneg v) (P.sumsToOne v) (P.balanced v)
  have hcard_real_N :
      ((G.decodedScoreLists (q := q) Ldeg θ P v).card : ℝ) ≤ (N : ℝ) :=
    le_trans hcard_real hN
  exact_mod_cast hcard_real_N

/--
Pointwise local influence-list soundness averages to a bound by the decoded
outer list value.
-/
theorem innerValue_le_tau_add_listValue
    {q : ℕ} [NeZero q] {ρ τ θ : ℝ} {Ldeg : ℕ}
    (hlocal : LongCodeInfluenceListLocalSoundness q ρ τ Ldeg θ)
    (P : G.VertexPartitionFamily q) :
    G.innerValue (q := q) ρ P ≤
      τ + (1 - τ) *
        G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
  classical
  calc
    G.innerValue (q := q) ρ P
        ≤
      Probability.avg (fun e : G.E =>
        τ + (1 - τ) *
          (if G.listSatisfied
              (G.decodedScoreLists (q := q) Ldeg θ P) e then 1 else 0)) := by
          unfold innerValue
          apply influenceListAvg_le_avg_of_mono
          intro e
          have hpoint :=
            hlocal (G.perm e) (P.table (G.source e)) (P.table (G.target e))
              (P.nonneg (G.source e)) (P.nonneg (G.target e))
              (P.sumsToOne (G.source e)) (P.sumsToOne (G.target e))
              (P.balanced (G.source e)) (P.balanced (G.target e))
          by_cases hcompat : longCodeScoreListsCompatible Ldeg θ (G.perm e)
              (P.table (G.source e)) (P.table (G.target e))
          · have hsat : G.listSatisfied (G.decodedScoreLists (q := q) Ldeg θ P) e := by
              simpa [listSatisfied, decodedScoreLists, longCodeScoreListsCompatible] using hcompat
            rw [ite_eq_left hsat]
            rw [ite_eq_left hcompat] at hpoint
            exact hpoint
          · have hsat : ¬ G.listSatisfied (G.decodedScoreLists (q := q) Ldeg θ P) e := by
              simpa [listSatisfied, decodedScoreLists, longCodeScoreListsCompatible] using hcompat
            rw [ite_eq_right hsat]
            rw [ite_eq_right hcompat] at hpoint
            exact hpoint
    _ =
      τ + (1 - τ) *
        G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
          unfold listValue
          exact influenceListAvg_const_add_mul τ (1 - τ)
            (fun e : G.E =>
              if G.listSatisfied
                (G.decodedScoreLists (q := q) Ldeg θ P) e then 1 else 0)

/--
Global soundness from local influence-list soundness and outer bounded-list
soundness.
-/
theorem innerValue_le_of_listSound
    {q : ℕ} [NeZero q] {ρ τ θ ν : ℝ} {Ldeg N : ℕ}
    (hlocal : LongCodeInfluenceListLocalSoundness q ρ τ Ldeg θ)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.innerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  have hlocal_avg := G.innerValue_le_tau_add_listValue hlocal P
  have hlist :
      G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) ≤ ν :=
    hListSound (G.decodedScoreLists (q := q) Ldeg θ P)
      (G.decodedScoreLists_card_le (q := q) Ldeg P hθ hN)
  have hmul :
      (1 - τ) * G.listValue (G.decodedScoreLists (q := q) Ldeg θ P)
        ≤
      (1 - τ) * ν := by
    exact mul_le_mul_of_nonneg_left hlist (sub_nonneg.mpr hτ_le_one)
  nlinarith

/--
Global soundness directly from the per-fiber two-function no-common-influence
input and outer bounded-list soundness.
-/
theorem innerValue_le_of_twoFunction_listSound
    {q : ℕ} [NeZero q] {ρ fiberBound τ θ ν : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ fiberBound Ldeg θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hfiber_sum : (q : ℝ) * fiberBound ≤ τ)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.innerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_listSound
    (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    (influenceListLocalSoundness_of_twoFunction
      (q := q) (ρ := ρ) (fiberBound := fiberBound)
      (τ := τ) (θ := θ) (L := Ldeg)
      hanalytic hρ hfiber_sum)
    hListSound P hθ hN hτ_le_one

end PermutationOuter

end

end
end UniqueGames
