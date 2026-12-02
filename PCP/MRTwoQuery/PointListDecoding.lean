import PCP.MRTwoQuery.LDRC
import Codes.ListDecoding.Code
import Probability.Events.Averaging

/-!
# List decoding for left assignments and point evaluations (Section 6)

This file proves two list-decoding results of Section 6 of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error", used by the projection step of Section 18 (Proposition 18.3). Both concern a
locally decode/reject code (LDRC):

* **Proposition 6.11**: over a generic
  `(δ_min, l_max)`-LDRC, every *left* assignment `C_A` also defines a list
  decoding, with the larger list size `(1/δ) · l_max(δ²)` and the larger error
  `O(δ)`, valid for `√δ_min ≤ δ < 1`.  Proved in the `GenericLDRC` namespace.

* **Lemma 6.8**: over a point-variant reader whose
  decoded code has relative distance `1 - ε`, every point evaluation `pe : W → R`
  determines a candidate list of size `(2/δ) · l_max(δ)` (those `g ∈ D_dec`
  agreeing with `pe` on a `δ' = δ / l_max(δ)` fraction of `W`), under the side
  condition `δ' ≥ 2√ε`.  See the section header before `pointRepetitionCode`.

The list-*size* bounds come from popular-vote counting `s = ⌊1/δ⌋` plus the per-slot
`l* ≤ l_max(δ²)` length bound of `C.listDecoding` (Proposition 6.11), and from the finite Plotkin /
Proposition-5.4 bound (`Codes.ListDecoding.Code`) applied to the `W`-indexed repetition code (Lemma
6.8).

Proposition 6.11's `O(δ)` edge bound `(soundnessConstant + 1)·δ` splits into `BAD₁`
(per-vertex fiber averaging) and `BAD₂` (the `s`-slot union bound). Lemma 6.8's edge bound
splits into `BAD₁` (via `C.listDecoding`) and `BAD₂` (the δ'-agreement bound, via the
point-variant W-degree uniformity and the regular pushforward
`Probability.eventProb_comp_le_of_fiber_card_const`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped BigOperators

open Probability (eventProb)

namespace GenericLDRC

variable {D : FunctionDomain}

/-- The "vote" of an edge `e` for the value `σ ∈ Σ_B,dec` under a left
assignment `C_A`: the projection image `proj(a, C_A(a), label(e))` equals `σ`.
This is the Section-6.11 voting relation. -/
def Votes (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (e : C.evalGraph.graph.Edge) (σ : C.SigmaB.Decoded) : Prop :=
  C.evalGraph.graph.proj (C.evalGraph.graph.left e) (CA (C.evalGraph.graph.left e))
      (C.evalGraph.graph.label e) = σ

instance (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (e : C.evalGraph.graph.Edge) (σ : C.SigmaB.Decoded) :
    Decidable (C.Votes CA e σ) := by
  classical
  exact Classical.propDecidable _

/-- The number of edges into `b` that vote (under `C_A`) for `σ`. -/
def voteCount (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (b : C.evalGraph.graph.B) (σ : C.SigmaB.Decoded) : ℕ := by
  classical
  exact
    (Finset.univ.filter
      (fun e : C.evalGraph.graph.Edge =>
        C.evalGraph.graph.right e = b ∧ C.Votes CA e σ)).card

/-- The set of *popular* values at `b` under `C_A` for confidence `δ`: those
`σ ∈ Σ_B,dec` whose vote count is at least `δ · Δ_G(b)`. -/
def popularValues (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (b : C.evalGraph.graph.B) : Finset C.SigmaB.Decoded := by
  classical
  exact
    Finset.univ.filter
      (fun σ : C.SigmaB.Decoded =>
        δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) ≤ (C.voteCount CA b σ : ℝ))

/-- The edges into `b` voting for `σ` (the `voteCount` set). -/
private def voteSet (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (b : C.evalGraph.graph.B) (σ : C.SigmaB.Decoded) :
    Finset C.evalGraph.graph.Edge := by
  classical
  exact
    Finset.univ.filter
      (fun e : C.evalGraph.graph.Edge =>
        C.evalGraph.graph.right e = b ∧ C.Votes CA e σ)

private lemma voteCount_eq_voteSet_card (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (b : C.evalGraph.graph.B) (σ : C.SigmaB.Decoded) :
    C.voteCount CA b σ = (C.voteSet CA b σ).card := rfl

/-- Vote sets for distinct popular values are disjoint: an edge votes for the
single value `proj(left e, C_A(left e), label e)`. -/
private lemma voteSet_pairwiseDisjoint (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (b : C.evalGraph.graph.B)
    (s : Finset C.SigmaB.Decoded) :
    (s : Set C.SigmaB.Decoded).PairwiseDisjoint (C.voteSet CA b) := by
  classical
  intro σ₁ _ σ₂ _ hne
  refine Finset.disjoint_left.2 ?_
  intro e he₁ he₂
  simp only [voteSet, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  apply hne
  have h1 : C.Votes CA e σ₁ := he₁.2
  have h2 : C.Votes CA e σ₂ := he₂.2
  unfold GenericLDRC.Votes at h1 h2
  rw [← h1, ← h2]

/-- The vote sets all sit inside the `Δ_G(b)` edges into `b`. -/
private lemma voteSet_subset_edgesInto (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (b : C.evalGraph.graph.B) (σ : C.SigmaB.Decoded) :
    C.voteSet CA b σ ⊆
      Finset.univ.filter (fun e : C.evalGraph.graph.Edge =>
        C.evalGraph.graph.right e = b) := by
  classical
  intro e he
  simp only [voteSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

/-- `Δ_G(b)` as the cardinality of the edge-filter into `b`. -/
private lemma edgesInto_card_eq_rightDegree (C : GenericLDRC D)
    (b : C.evalGraph.graph.B) :
    (Finset.univ.filter (fun e : C.evalGraph.graph.Edge =>
      C.evalGraph.graph.right e = b)).card =
      C.evalGraph.graph.rightDegreeAt b := by
  classical
  unfold ComposableConstraintGraph.rightDegreeAt
  rw [Fintype.card_subtype]

/-- Counting bound: the total vote mass over the popular values does not exceed
`Δ_G(b)` (each edge into `b` votes for one value). In the paper: "there are
at most `s` such elements `σ`". -/
private lemma sum_voteCount_popular_le_rightDegree (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (b : C.evalGraph.graph.B) :
    ∑ σ ∈ C.popularValues CA δ b, C.voteCount CA b σ ≤
      C.evalGraph.graph.rightDegreeAt b := by
  classical
  have hdisj :
      (C.popularValues CA δ b : Set C.SigmaB.Decoded).PairwiseDisjoint
        (C.voteSet CA b) :=
    C.voteSet_pairwiseDisjoint CA b (C.popularValues CA δ b)
  have hcard :
      ∑ σ ∈ C.popularValues CA δ b, (C.voteSet CA b σ).card =
        ((C.popularValues CA δ b).biUnion (C.voteSet CA b)).card :=
    (Finset.card_biUnion hdisj).symm
  have hsubset :
      (C.popularValues CA δ b).biUnion (C.voteSet CA b) ⊆
        Finset.univ.filter (fun e : C.evalGraph.graph.Edge =>
          C.evalGraph.graph.right e = b) := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨σ, _, heσ⟩
    exact C.voteSet_subset_edgesInto CA b σ heσ
  calc
    ∑ σ ∈ C.popularValues CA δ b, C.voteCount CA b σ
        = ∑ σ ∈ C.popularValues CA δ b, (C.voteSet CA b σ).card := by
          simp only [voteCount_eq_voteSet_card]
    _ = ((C.popularValues CA δ b).biUnion (C.voteSet CA b)).card := hcard
    _ ≤ (Finset.univ.filter (fun e : C.evalGraph.graph.Edge =>
          C.evalGraph.graph.right e = b)).card := Finset.card_le_card hsubset
    _ = C.evalGraph.graph.rightDegreeAt b := C.edgesInto_card_eq_rightDegree b

/-- Each popular value carries vote mass at least `δ · Δ_G(b)`, so the popular
mass is at least `|popular| · δ · Δ_G(b)`. -/
private lemma card_mul_le_sum_voteCount_popular (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (b : C.evalGraph.graph.B) :
    ((C.popularValues CA δ b).card : ℝ) *
        (δ * (C.evalGraph.graph.rightDegreeAt b : ℝ)) ≤
      ∑ σ ∈ C.popularValues CA δ b, (C.voteCount CA b σ : ℝ) := by
  classical
  have hlb :
      ∀ σ ∈ C.popularValues CA δ b,
        δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) ≤ (C.voteCount CA b σ : ℝ) := by
    intro σ hσ
    simpa only [popularValues, Finset.mem_filter, Finset.mem_univ, true_and]
      using hσ
  calc
    ((C.popularValues CA δ b).card : ℝ) *
          (δ * (C.evalGraph.graph.rightDegreeAt b : ℝ))
        = ∑ _σ ∈ C.popularValues CA δ b,
            δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ C.popularValues CA δ b, (C.voteCount CA b σ : ℝ) :=
          Finset.sum_le_sum hlb

/-- **Popular-vote counting**: for a positive-degree right
vertex `b` and confidence `δ > 0`, at most `s = ⌊1/δ⌋` values are popular. -/
theorem popularValues_card_le_floor (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) {δ : ℝ} (hδ : 0 < δ)
    (b : C.evalGraph.graph.B)
    (hdeg : 0 < C.evalGraph.graph.rightDegreeAt b) :
    (C.popularValues CA δ b).card ≤ ⌊(1 : ℝ) / δ⌋₊ := by
  classical
  have hΔ : (0 : ℝ) < (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
    exact_mod_cast hdeg
  -- `|popular| · δ · Δ ≤ Δ`
  have hmass :
      ((C.popularValues CA δ b).card : ℝ) *
          (δ * (C.evalGraph.graph.rightDegreeAt b : ℝ)) ≤
        (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
    refine le_trans (C.card_mul_le_sum_voteCount_popular CA δ b) ?_
    have hsum := C.sum_voteCount_popular_le_rightDegree CA δ b
    have : (∑ σ ∈ C.popularValues CA δ b, (C.voteCount CA b σ : ℝ)) ≤
        (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hsum
      rwa [Nat.cast_sum] at this
    exact this
  -- divide by `Δ > 0` to get `|popular| · δ ≤ 1`, hence `|popular| ≤ 1/δ`
  have hcardδ : ((C.popularValues CA δ b).card : ℝ) * δ ≤ 1 := by
    have hkey : ((C.popularValues CA δ b).card : ℝ) * δ *
        (C.evalGraph.graph.rightDegreeAt b : ℝ) ≤
        1 * (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
      rw [one_mul]
      nlinarith [hmass]
    exact le_of_mul_le_mul_right hkey hΔ
  have hcardle : ((C.popularValues CA δ b).card : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    exact hcardδ
  exact Nat.le_floor hcardle

/-- The popular floor count `s = ⌊1/δ⌋`. -/
def popularSlots (δ : ℝ) : ℕ := ⌊(1 : ℝ) / δ⌋₊

/-- The padded length-`s` list of popular values at `b` (the paper's "pad
the list arbitrarily", with the supplied `default`). -/
def popularList (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded) (b : C.evalGraph.graph.B) :
    List C.SigmaB.Decoded := by
  classical
  exact List.takeD (popularSlots δ) (C.popularValues CA δ b).toList default

private lemma popularList_length (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded) (b : C.evalGraph.graph.B) :
    (C.popularList CA δ default b).length = popularSlots δ := by
  classical
  unfold popularList
  exact List.takeD_length _ _ _

/-- The `j`-th popular-value assignment `C_{B,j} : B → Σ_B,dec`. Well-defined for `j : Fin s`
since `popularList` has length exactly `s`. -/
def popularAssignment (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded) (j : Fin (popularSlots δ)) :
    C.evalGraph.graph.B → C.SigmaB.Decoded :=
  fun b => (C.popularList CA δ default b).get
    (j.cast (C.popularList_length CA δ default b).symm)

/-- `C.listDecoding`'s message list for the `j`-th popular-value assignment at
confidence `δ²` (the paper's list `g_{j,1}, …, g_{j,l*}`). -/
def slotMessages (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded)
    (hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ)) (h1 : δ ^ (2 : ℕ) < 1)
    (j : Fin (popularSlots δ)) : List D.Decoded :=
  (C.listDecoding (C.popularAssignment CA δ default j) hmin h1).choose

private lemma slotMessages_spec (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded)
    (hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ)) (h1 : δ ^ (2 : ℕ) < 1)
    (j : Fin (popularSlots δ)) :
    ((C.slotMessages CA δ default hmin h1 j).length : ℝ) ≤
        C.quality.listMax.bound (δ ^ (2 : ℕ)) ∧
      ∀ CA' : C.evalGraph.graph.A → C.SigmaA.Decoded,
        eventProb (fun e =>
            C.evalGraph.SatisfiesEdgeUnder CA'
              (C.popularAssignment CA δ default j) e ∧
              ∀ f ∈ C.slotMessages CA δ default hmin h1 j,
                ¬ C.evalGraph.ReadsUnder CA' (C.popularAssignment CA δ default j) e f)
          ≤ C.soundnessConstant * δ ^ (2 : ℕ) :=
  (C.listDecoding (C.popularAssignment CA δ default j) hmin h1).choose_spec

/-- The full `g_1, …, g_{l'}` list for Proposition 6.11: concatenate the `s`
slot lists, one per popular-value assignment (`l' = s · l*`). -/
def aSideMessages (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) (δ : ℝ)
    (default : C.SigmaB.Decoded)
    (hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ)) (h1 : δ ^ (2 : ℕ) < 1) :
    List D.Decoded :=
  (List.finRange (popularSlots δ)).flatMap
    (fun j => C.slotMessages CA δ default hmin h1 j)

/-- **List-size bound** of Proposition 6.11:
`l' = s · l* ≤ (1/δ) · l_max(δ²)`, using `s = ⌊1/δ⌋ ≤ 1/δ` and the per-slot
`l* ≤ l_max(δ²)` bound from `C.listDecoding`. -/
theorem aSideMessages_length_le (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) {δ : ℝ} (hδ : 0 < δ)
    (default : C.SigmaB.Decoded)
    (hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ)) (h1 : δ ^ (2 : ℕ) < 1) :
    ((C.aSideMessages CA δ default hmin h1).length : ℝ) ≤
      (1 / δ) * C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
  classical
  have hbound_pos : 0 < C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
    have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
    exact C.quality.listMax.positive _ hδ2 h1
  -- rewrite the flatMap length as a `Fin s` sum of slot lengths
  have hlen :
      ((C.aSideMessages CA δ default hmin h1).length : ℝ) =
        ∑ j : Fin (popularSlots δ),
          ((C.slotMessages CA δ default hmin h1 j).length : ℝ) := by
    unfold aSideMessages
    rw [List.length_flatMap]
    rw [← Fin.sum_univ_def (fun j => (C.slotMessages CA δ default hmin h1 j).length)]
    push_cast
    rfl
  rw [hlen]
  -- each slot length ≤ l_max(δ²)
  have hslot :
      ∀ j : Fin (popularSlots δ),
        ((C.slotMessages CA δ default hmin h1 j).length : ℝ) ≤
          C.quality.listMax.bound (δ ^ (2 : ℕ)) :=
    fun j => (C.slotMessages_spec CA δ default hmin h1 j).1
  -- sum ≤ s · l_max(δ²)
  have hsum :
      ∑ j : Fin (popularSlots δ),
          ((C.slotMessages CA δ default hmin h1 j).length : ℝ) ≤
        (popularSlots δ : ℝ) * C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
    calc
      ∑ j : Fin (popularSlots δ),
          ((C.slotMessages CA δ default hmin h1 j).length : ℝ)
          ≤ ∑ _j : Fin (popularSlots δ),
              C.quality.listMax.bound (δ ^ (2 : ℕ)) :=
            Finset.sum_le_sum (fun j _ => hslot j)
      _ = (popularSlots δ : ℝ) * C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- s = ⌊1/δ⌋ ≤ 1/δ
  have hs : (popularSlots δ : ℝ) ≤ 1 / δ := by
    unfold popularSlots
    have hpos : (0 : ℝ) ≤ 1 / δ := by positivity
    exact Nat.floor_le hpos
  refine le_trans hsum ?_
  exact mul_le_mul_of_nonneg_right hs (le_of_lt hbound_pos)

/-- `δ_min ≤ δ²` from the Proposition-6.11 side condition `√δ_min ≤ δ`. -/
private lemma deltaMin_le_sq_of_sqrt_le (C : GenericLDRC D) {δ : ℝ}
    (hδ : Real.sqrt C.quality.deltaMin ≤ δ) :
    C.quality.deltaMin ≤ δ ^ (2 : ℕ) := by
  have hmin_nonneg : 0 ≤ C.quality.deltaMin := le_of_lt C.quality.deltaMin_pos
  have hsqrt_nonneg : 0 ≤ Real.sqrt C.quality.deltaMin := Real.sqrt_nonneg _
  have hsq : (Real.sqrt C.quality.deltaMin) ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) := by
    have hδ_nonneg : 0 ≤ δ := le_trans hsqrt_nonneg hδ
    exact (sq_le_sq₀ hsqrt_nonneg hδ_nonneg).2 hδ
  rwa [Real.sq_sqrt hmin_nonneg] at hsq

/-- `δ² < 1` from `δ < 1` and `√δ_min ≤ δ` (so `δ ≥ 0`). -/
private lemma sq_lt_one_of_lt_one (C : GenericLDRC D) {δ : ℝ}
    (hδ : Real.sqrt C.quality.deltaMin ≤ δ) (hδ1 : δ < 1) :
    δ ^ (2 : ℕ) < 1 := by
  have hδ_nonneg : 0 ≤ δ := le_trans (Real.sqrt_nonneg _) hδ
  nlinarith

/-- `δ > 0` from the Proposition-6.11 side condition (`δ_min > 0`). -/
private lemma delta_pos_of_sqrt_le (C : GenericLDRC D) {δ : ℝ}
    (hδ : Real.sqrt C.quality.deltaMin ≤ δ) : 0 < δ :=
  lt_of_lt_of_le (Real.sqrt_pos.2 C.quality.deltaMin_pos) hδ

/-- If the right alphabet `Σ_B,dec` is empty, an assignment `C_B` forces `B`, hence the edge set,
to be empty, so every event has probability `0`. This is the degenerate case of
Proposition 6.11, which therefore needs no nonemptiness hypothesis. -/
private lemma eventProb_eq_zero_of_isEmpty_sigmaB (C : GenericLDRC D)
    [IsEmpty C.SigmaB.Decoded]
    (CB : C.evalGraph.graph.B → C.SigmaB.Decoded)
    (E : C.evalGraph.graph.Edge → Prop) :
    @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge E = 0 := by
  classical
  have hB : IsEmpty C.evalGraph.graph.B := ⟨fun b => isEmptyElim (CB b)⟩
  have hE : IsEmpty C.evalGraph.graph.Edge :=
    ⟨fun e => hB.elim (C.evalGraph.graph.right e)⟩
  refine le_antisymm ?_ (Probability.eventProb_nonneg _)
  refine le_of_le_of_eq
    (Probability.eventProb_mono (E := E) (F := fun _ : C.evalGraph.graph.Edge => False)
      (fun e _ => hE.elim e)) ?_
  exact Probability.eventProb_false

/-- **Prop 6.11 BAD₁ probability bound**.  Partitioning the
edges by their right endpoint `right e` and applying the finite fiber-averaging
principle `Probability.eventProb_le_of_fiber_card_bound`: the probability that an edge is
satisfied under `(C_A, C_B)` while its `C_B`-value is *not popular* is at most
`δ`.  On each fiber `right e = b`, a satisfied edge votes for `C_B b`, so the bad
fiber injects into `voteSet CA b (CB b)`, of cardinality `voteCount CA b (CB b)`;
since `C_B b` is not popular this count is `< δ · Δ_G(b) = δ · card {e // right e = b}`. -/
private lemma bad1_prob_le (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (CB : C.evalGraph.graph.B → C.SigmaB.Decoded) {δ : ℝ} (hδ : 0 ≤ δ) :
    @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
        (fun e => C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
          CB (C.evalGraph.graph.right e) ∉
            C.popularValues CA δ (C.evalGraph.graph.right e))
      ≤ δ := by
  classical
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun e => C.evalGraph.graph.right e)
    (E := fun e => C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
      CB (C.evalGraph.graph.right e) ∉
        C.popularValues CA δ (C.evalGraph.graph.right e))
    hδ (fun b => ?_)
  -- On the fiber `right e = b`, rewrite `right e` to `b` inside the predicate.
  by_cases hpop : CB b ∈ C.popularValues CA δ b
  · -- popular value: the fiber predicate is vacuous, count is `0`.
    have hzero :
        Fintype.card {e : C.evalGraph.graph.Edge //
          C.evalGraph.graph.right e = b ∧
            (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
              CB (C.evalGraph.graph.right e) ∉
                C.popularValues CA δ (C.evalGraph.graph.right e))} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun e => ?_⟩
      obtain ⟨hr, _, hnp⟩ := e.2
      rw [hr] at hnp
      exact hnp hpop
    rw [hzero]
    have hΔ : (0 : ℝ) ≤
        (Fintype.card {e : C.evalGraph.graph.Edge //
          C.evalGraph.graph.right e = b} : ℝ) := by positivity
    simpa using mul_nonneg hδ hΔ
  · -- not popular: bad fiber ⊆ vote fiber, of size `voteCount < δ·Δ`.
    have hsub :
        Fintype.card {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = b ∧
              (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
                CB (C.evalGraph.graph.right e) ∉
                  C.popularValues CA δ (C.evalGraph.graph.right e))} ≤
          Fintype.card {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = b ∧ C.Votes CA e (CB b)} := by
      apply Fintype.card_subtype_mono
      intro e he
      obtain ⟨hr, hsat, _⟩ := he
      refine ⟨hr, ?_⟩
      have hproj : C.evalGraph.graph.proj (C.evalGraph.graph.left e)
          (CA (C.evalGraph.graph.left e)) (C.evalGraph.graph.label e)
            = CB (C.evalGraph.graph.right e) := hsat.2
      unfold GenericLDRC.Votes
      rw [hproj, hr]
    have hcard_eq :
        Fintype.card {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = b ∧ C.Votes CA e (CB b)} =
          C.voteCount CA b (CB b) := by
      unfold GenericLDRC.voteCount
      rw [Fintype.card_subtype]
    have hlt : (C.voteCount CA b (CB b) : ℝ) <
        δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) := by
      by_contra hge
      have hge' : δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) ≤
          (C.voteCount CA b (CB b) : ℝ) := not_lt.mp hge
      exact hpop (by
        simp only [GenericLDRC.popularValues, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact hge')
    have hΔcard :
        (C.evalGraph.graph.rightDegreeAt b : ℝ) =
          (Fintype.card {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = b} : ℝ) := rfl
    calc
      (Fintype.card {e : C.evalGraph.graph.Edge //
          C.evalGraph.graph.right e = b ∧
            (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
              CB (C.evalGraph.graph.right e) ∉
                C.popularValues CA δ (C.evalGraph.graph.right e))} : ℝ)
          ≤ (Fintype.card {e : C.evalGraph.graph.Edge //
              C.evalGraph.graph.right e = b ∧ C.Votes CA e (CB b)} : ℝ) := by
            exact_mod_cast hsub
      _ = (C.voteCount CA b (CB b) : ℝ) := by rw [hcard_eq]
      _ ≤ δ * (C.evalGraph.graph.rightDegreeAt b : ℝ) := le_of_lt hlt
      _ = δ * (Fintype.card {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = b} : ℝ) := by rw [hΔcard]

/-- In the padding regime `L.length ≤ n`, `takeD` appends a `default` block, so the
original list is a prefix and every element of `L` is a member. -/
private lemma mem_takeD_of_mem_of_length_le {α : Type*} {d : α} :
    ∀ {n : ℕ} {L : List α} {x : α}, x ∈ L → L.length ≤ n → x ∈ List.takeD n L d
  | 0, L, x, hx, hL => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)] at hx; exact absurd hx (List.not_mem_nil)
  | _ + 1, [], x, hx, _ => by exact absurd hx (List.not_mem_nil)
  | n + 1, y :: ys, x, hx, hL => by
      rw [List.takeD_succ]
      simp only [List.head?_cons, Option.getD_some, List.tail_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (mem_takeD_of_mem_of_length_le hx' (by simpa using hL))

/-- A popular value at `b` appears as `C_{B,j}(b)` for some slot `j ∈ [s]`: since
`popularValues` has card `≤ s`, the padded list `popularList` (length exactly `s`) contains all
of `popularValues`. -/
private lemma mem_popularValues_imp_exists_slot (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) {δ : ℝ} (hδ : 0 < δ)
    (default : C.SigmaB.Decoded) (b : C.evalGraph.graph.B)
    (hdeg : 0 < C.evalGraph.graph.rightDegreeAt b)
    {σ : C.SigmaB.Decoded} (hσ : σ ∈ C.popularValues CA δ b) :
    ∃ j : Fin (popularSlots δ), C.popularAssignment CA δ default j b = σ := by
  classical
  have hlen_le : (C.popularValues CA δ b).toList.length ≤ popularSlots δ := by
    rw [Finset.length_toList]
    exact C.popularValues_card_le_floor CA hδ b hdeg
  have hmem : σ ∈ C.popularList CA δ default b :=
    mem_takeD_of_mem_of_length_le (Finset.mem_toList.2 hσ) hlen_le
  obtain ⟨n, hn⟩ := List.get_of_mem hmem
  refine ⟨n.cast (C.popularList_length CA δ default b), ?_⟩
  unfold popularAssignment
  rw [← hn]
  congr 1

/-- **Prop 6.11 BAD₂ probability bound**.  A popular value
`C_B(b)` equals some `C_{B,j}(b)`; a satisfied edge then satisfies the `j`-th
popular assignment, and reading none of `aSideMessages` entails reading none of
`slotMessages j`.  A union bound over the `s` slots, with `C.listDecoding` at `δ²`
per slot and `s = ⌊1/δ⌋ ≤ 1/δ`, gives `s · soundnessConstant · δ² ≤ soundnessConstant · δ`. -/
private lemma bad2_prob_le (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded)
    (CB : C.evalGraph.graph.B → C.SigmaB.Decoded) {δ : ℝ} (hδ : 0 < δ)
    (default : C.SigmaB.Decoded)
    (hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ)) (h1 : δ ^ (2 : ℕ) < 1) :
    @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
        (fun e => C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
          CB (C.evalGraph.graph.right e) ∈
            C.popularValues CA δ (C.evalGraph.graph.right e) ∧
          ∀ f ∈ C.aSideMessages CA δ default hmin h1, ¬ C.evalGraph.ReadsUnder CA CB e f)
      ≤ C.soundnessConstant * δ := by
  classical
  set P : Fin (popularSlots δ) → C.evalGraph.graph.Edge → Prop :=
    fun j e => C.evalGraph.SatisfiesEdgeUnder CA (C.popularAssignment CA δ default j) e ∧
      ∀ f ∈ C.slotMessages CA δ default hmin h1 j,
        ¬ C.evalGraph.ReadsUnder CA (C.popularAssignment CA δ default j) e f with hP
  have hreduce : ∀ e,
      (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
        CB (C.evalGraph.graph.right e) ∈
          C.popularValues CA δ (C.evalGraph.graph.right e) ∧
        ∀ f ∈ C.aSideMessages CA δ default hmin h1, ¬ C.evalGraph.ReadsUnder CA CB e f) →
      ∃ j, P j e := by
    rintro e ⟨hsat, hpop, hnoread⟩
    have hdeg : 0 < C.evalGraph.graph.rightDegreeAt (C.evalGraph.graph.right e) :=
      Fintype.card_pos_iff.2 ⟨⟨e, rfl⟩⟩
    obtain ⟨j, hj⟩ :=
      C.mem_popularValues_imp_exists_slot CA hδ default _ hdeg hpop
    refine ⟨j, ?_, ?_⟩
    · exact ⟨hsat.1, hsat.2.trans hj.symm⟩
    · intro f hf hread
      refine hnoread f ?_ ?_
      · exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, hf⟩
      · show C.evalGraph.ReadsUnder CA CB e f
        unfold GenericComposableEvaluationGraph.ReadsUnder at hread ⊢
        rw [hj] at hread
        exact hread
  calc
    @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
        (fun e => C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
          CB (C.evalGraph.graph.right e) ∈
            C.popularValues CA δ (C.evalGraph.graph.right e) ∧
          ∀ f ∈ C.aSideMessages CA δ default hmin h1, ¬ C.evalGraph.ReadsUnder CA CB e f)
        ≤ @eventProb _ C.evalGraph.graph.fintypeEdge (fun e => ∃ j, P j e) :=
          Probability.eventProb_mono hreduce
    _ ≤ ∑ j, @eventProb _ C.evalGraph.graph.fintypeEdge (P j) :=
          Probability.eventProb_exists_le_sum P
    _ ≤ ∑ _j : Fin (popularSlots δ), C.soundnessConstant * δ ^ (2 : ℕ) :=
          Finset.sum_le_sum (fun j _ => (C.slotMessages_spec CA δ default hmin h1 j).2 CA)
    _ = (popularSlots δ : ℝ) * (C.soundnessConstant * δ ^ (2 : ℕ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (1 / δ) * (C.soundnessConstant * δ ^ (2 : ℕ)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (le_of_lt C.soundnessConstant_pos) (by positivity))
          unfold popularSlots
          exact Nat.floor_le (by positivity)
    _ = C.soundnessConstant * δ := by
          field_simp

/--
**Proposition 6.11 (List decoding for assignment to A vertices).**

Over a generic `(δ_min, l_max)`-LDRC `C`, every *left* assignment `C_A` also
defines a list decoding.  For every `δ` with `√δ_min ≤ δ < 1` there is a list
`g_1, …, g_{l'}` of decoded messages with the (enlarged) size bound
`l' ≤ (1/δ) · l_max(δ²)` such that, for *every* assignment `C_B`, the bad event
"`e` is satisfied under `(C_A, C_B)` although `e` reads none of the `g_j`" has
probability at most `(soundnessConstant + 1) · δ` (an `O(δ)` bound; the `+1`
accounts for the `BAD₁` averaging term).

The **list-size** bound `(1/δ) · l_max(δ²)` comes
from popular-vote counting `s = ⌊1/δ⌋` and the per-slot `l* ≤ l_max(δ²)` bound of
`C.listDecoding` (`aSideMessages_length_le`).  The `O(δ)` bound splits the bad
event into `BAD₁` (`C_B(b)` not popular: `≤ δ` by per-vertex fiber averaging,
`bad1_prob_le`) and `BAD₂` (`C_B(b)` popular but reading no slot message:
`≤ soundnessConstant · δ` by the `s`-slot union bound, `bad2_prob_le`). -/
theorem proposition611_listDecoding_for_A_assignment (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) {δ : ℝ}
    (hδ : Real.sqrt C.quality.deltaMin ≤ δ) (hδ1 : δ < 1) :
    ∃ messages : List D.Decoded,
      (messages.length : ℝ) ≤ (1 / δ) * C.quality.listMax.bound (δ ^ (2 : ℕ)) ∧
        ∀ CB : C.evalGraph.graph.B → C.SigmaB.Decoded,
          @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
            (fun e : C.evalGraph.graph.Edge =>
              C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
                ∀ f, f ∈ messages → ¬ C.evalGraph.ReadsUnder CA CB e f)
            ≤ (C.soundnessConstant + 1) * δ := by
  classical
  have hδ_pos : 0 < δ := C.delta_pos_of_sqrt_le hδ
  have hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ) := C.deltaMin_le_sq_of_sqrt_le hδ
  have h1 : δ ^ (2 : ℕ) < 1 := C.sq_lt_one_of_lt_one hδ hδ1
  have hbound_nonneg : 0 ≤ C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
    have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
    exact le_of_lt (C.quality.listMax.positive _ hδ2 h1)
  by_cases hne : Nonempty C.SigmaB.Decoded
  · -- Nonempty `Σ_B,dec`: the list of `s · l*` slot messages.
    obtain ⟨default⟩ := hne
    refine ⟨C.aSideMessages CA δ default hmin h1, ?_, ?_⟩
    · exact C.aSideMessages_length_le CA hδ_pos default hmin h1
    · intro CB
      -- Split the bad event `Bad e := satisfied ∧ reads no gⱼ` into
      -- `BAD₁` (`C_B(right e)` not popular) and `BAD₂` (popular, reads no gⱼ):
      -- `BAD₁ ≤ δ` (per-vertex averaging, `bad1_prob_le`) and
      -- `BAD₂ ≤ soundnessConstant·δ` (slot union bound, `bad2_prob_le`).
      have hsplit : ∀ e,
          (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ C.aSideMessages CA δ default hmin h1 →
              ¬ C.evalGraph.ReadsUnder CA CB e f) →
          (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
              CB (C.evalGraph.graph.right e) ∉
                C.popularValues CA δ (C.evalGraph.graph.right e)) ∨
            (C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
              CB (C.evalGraph.graph.right e) ∈
                C.popularValues CA δ (C.evalGraph.graph.right e) ∧
              ∀ f ∈ C.aSideMessages CA δ default hmin h1,
                ¬ C.evalGraph.ReadsUnder CA CB e f) ∨ False := by
        rintro e ⟨hsat, hnoread⟩
        by_cases hpop : CB (C.evalGraph.graph.right e) ∈
            C.popularValues CA δ (C.evalGraph.graph.right e)
        · exact Or.inr (Or.inl ⟨hsat, hpop, hnoread⟩)
        · exact Or.inl ⟨hsat, hpop⟩
      refine le_trans (Probability.eventProb_union3_le hsplit) ?_
      have hb1 := C.bad1_prob_le CA CB (le_of_lt hδ_pos)
      have hb2 := C.bad2_prob_le CA CB hδ_pos default hmin h1
      have h0 : @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
          (fun _ => False) = 0 := Probability.eventProb_false
      linarith [hb1, hb2, h0]
  · -- Empty `Σ_B,dec`: there are no edges, so the probability is `0`.
    have : IsEmpty C.SigmaB.Decoded := not_nonempty_iff.1 hne
    refine ⟨[], ?_, ?_⟩
    · simpa using mul_nonneg (by positivity) hbound_nonneg
    · intro CB
      rw [C.eventProb_eq_zero_of_isEmpty_sigmaB CB]
      have : 0 < (C.soundnessConstant + 1) * δ :=
        mul_pos (by linarith [C.soundnessConstant_pos]) hδ_pos
      linarith

end GenericLDRC


/-! ## Lemma 6.8: list decoding for point evaluations -/

/-!
**Lemma 6.8**.  Over a point-variant construction whose
`D_dec` code has relative distance `1 - ε` and obeys the side condition
`δ / l_max(δ) ≥ 2√ε`, for every point evaluation `pe : W → R` there are at most
`(2/δ) · l_max(δ)` decoded functions `g` agreeing with `pe` on a
`δ' = δ / l_max(δ)` fraction of `W`, and the displayed bad edge event
(satisfied ∧ `evalp = pe` ∧ reads no element of `{fᵢ} ∩ {gⱼ}`) has probability
`O(δ)`.

The **list-size** conclusion `l' ≤ (2/δ) · l_max(δ)` is proved by applying the
finite Plotkin / Proposition-5.4 bound
`Codes.Agreement.codeListDecoding_card_le_two_div_delta_of_two_sqrt` to the
`W`-indexed *repetition code* (codeword for `g ∈ D_dec` has symbol `g(pnt v)` at
position `v ∈ W`).  The `O(δ)` edge-probability bounds (`BAD₁`/`BAD₂`) come from the
reader's list-decoding soundness bound applied to the explicit
agreement list.
-/

/--
The `W`-indexed repetition code from the proof of Lemma 6.8: the
codeword for a decoded message `g ∈ D_dec` assigns to the position `v ∈ W` the
symbol `g(pnt v)`.  Because the symbols only depend on `pnt v`, the `W`-indexed
code is a repetition of the `D_dec` code, so it inherits the same
relative distance. -/
def pointRepetitionCode {D : FunctionDomain} {W : Type*}
    (pnt : W → D.Point) (g : D.Decoded) (v : W) : D.Value :=
  g.1 (pnt v)

/--
The `W`-indexed point-evaluation list from Lemma 6.8: all decoded
functions `g ∈ D_dec` agreeing with the point evaluation `pe` on at least a `δ'`
fraction of the vertices `v ∈ W`, i.e. `g(pnt v) = pe v`.  This is exactly the
`δ'`-admissible set of the repetition code with received word `pe`. -/
def pointAgreementList {D : FunctionDomain} {W : Type*} [Fintype W]
    (pnt : W → D.Point) (pe : W → D.Value) (δ' : ℝ) : Finset D.Decoded :=
  Codes.Agreement.tauAdmissibleSet (pointRepetitionCode pnt) pe δ'

/-- Agreement lists are invariant under reindexing the point side by an equivalence `W ≃ W'`. -/
theorem pointAgreementList_comp_equiv {D : FunctionDomain} {W W' : Type*}
    [Fintype W] [Fintype W']
    (e : W ≃ W') (pnt : W' → D.Point) (pe : W' → D.Value) (δ' : ℝ) :
    pointAgreementList (fun w : W => pnt (e w)) (fun w : W => pe (e w)) δ' =
      pointAgreementList pnt pe δ' := by
  classical
  have hagree : ∀ g : D.Decoded,
      Codes.Agreement.wordAgreementProb
          (pointRepetitionCode (fun w : W => pnt (e w)))
          (fun w : W => pe (e w)) g =
        Codes.Agreement.wordAgreementProb (pointRepetitionCode pnt) pe g := by
    intro g
    unfold Codes.Agreement.wordAgreementProb
    exact Probability.eventProb_equiv e
      (fun w : W => pointRepetitionCode (fun w : W => pnt (e w)) g w = pe (e w))
      (fun w' : W' => pointRepetitionCode pnt g w' = pe w')
      (fun w => by simp [pointRepetitionCode])
  ext g
  unfold pointAgreementList Codes.Agreement.tauAdmissibleSet
  simp [hagree g]

/-- Any finite word-agreement probability is at most one. -/
private theorem wordAgreementProb_le_one
    {Message Index Symbol : Type*} [Fintype Index]
    (E : Message → Index → Symbol) (w : Index → Symbol) (x : Message) :
    Codes.Agreement.wordAgreementProb E w x ≤ 1 := by
  classical
  unfold Codes.Agreement.wordAgreementProb Probability.eventProb Probability.avg
  by_cases hcard : Fintype.card Index = 0
  · simp [hcard]
  · have hcard_pos_nat : 0 < Fintype.card Index := Nat.pos_of_ne_zero hcard
    have hcard_pos : (0 : ℝ) < (Fintype.card Index : ℝ) := by
      exact_mod_cast hcard_pos_nat
    rw [div_le_iff₀ hcard_pos]
    calc ∑ x_1, (if E x x_1 = w x_1 then (1 : ℝ) else 0)
        ≤ ∑ _ : Index, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : E x i = w i <;> simp [h]
      _ = (Fintype.card Index : ℝ) := by
          simp
      _ ≤ 1 * (Fintype.card Index : ℝ) := by
          ring_nf
          exact le_rfl

/-- If the agreement threshold exceeds `1`, the point-agreement list is empty. So Lemma 6.8
needs no upper bound on the threshold. -/
theorem pointAgreementList_eq_empty_of_one_lt
    {D : FunctionDomain} {W : Type*} [Fintype W]
    (pnt : W → D.Point) (pe : W → D.Value) {δ' : ℝ} (hδ' : 1 < δ') :
    pointAgreementList pnt pe δ' = ∅ := by
  classical
  ext g
  constructor
  · intro hg
    have hmem := (Codes.Agreement.mem_tauAdmissibleSet
      (pointRepetitionCode pnt) pe δ' g).1 hg
    have hle := wordAgreementProb_le_one (pointRepetitionCode pnt) pe g
    linarith
  · intro h
    cases h

/--
The paper's relative-distance hypothesis — the `D_dec` code has relative
distance `1 - ε` — transported to the `W`-indexed repetition code: distinct
decoded messages agree on at most an `ε` fraction of the vertices `v ∈ W`
(the "repetition" statement in the proof of Lemma 6.8). -/
def PointRepetitionDistance {D : FunctionDomain} {W : Type*} [Fintype W]
    (pnt : W → D.Point) (ε : ℝ) : Prop :=
  Codes.Agreement.CodeAgreementAtMost (Index := W) (pointRepetitionCode pnt) ε

/-- A regular point association preserves the decoded-domain relative-distance
bound. This is Lemma 6.8's observation that the
`W`-indexed code `g ↦ (v ↦ g(pnt v))` is a repetition of the original
`D_dec` code, hence has the same agreement bound. -/
theorem pointRepetitionDistance_of_regular
    {D : FunctionDomain} {W : Type*} [Fintype W] [Fintype D.Point] [DecidableEq D.Point]
    (pnt : W → D.Point) {ε : ℝ}
    (hregular : ∃ m : ℕ, ∀ p : D.Point, Fintype.card {w : W // pnt w = p} = m)
    (hdist : ∀ f g : D.Decoded, f ≠ g →
      Probability.eventProb (fun p : D.Point => f.1 p = g.1 p) ≤ ε) :
    PointRepetitionDistance pnt ε := by
  classical
  unfold PointRepetitionDistance Codes.Agreement.CodeAgreementAtMost
    Codes.Agreement.codeAgreementProb
  intro f g hfg
  unfold pointRepetitionCode
  obtain ⟨m, hm⟩ := hregular
  exact le_trans
    (Probability.eventProb_comp_le_of_fiber_card_const
      (f := pnt) (P := fun p : D.Point => f.1 p = g.1 p) (d := m) hm)
    (hdist f g hfg)

/-- **Lemma 6.8 list-size bound (Proposition 5.4 on the repetition code).**  For the `W`-indexed
repetition code of relative distance `1 - ε`, the number of decoded functions agreeing with `pe` on
at least a `δ'` fraction of `W` is at most `2 / δ'`, under the paper's side condition `δ' ≥ 2√ε`. -/
theorem pointAgreementList_card_le_two_div_delta'
    {D : FunctionDomain} {W : Type*} [Fintype W]
    (pnt : W → D.Point) (pe : W → D.Value) {ε δ' : ℝ}
    (hδ'_pos : 0 < δ') (hδ'_le_one : δ' ≤ 1)
    (hε_nonneg : 0 ≤ ε) (hside : 2 * Real.sqrt ε ≤ δ')
    (hdist : PointRepetitionDistance pnt ε) :
    ((pointAgreementList pnt pe δ').card : ℝ) ≤ 2 / δ' := by
  unfold pointAgreementList
  exact Codes.Agreement.codeListDecoding_card_le_two_div_delta_of_two_sqrt
    (pointRepetitionCode pnt) pe hδ'_pos hδ'_le_one hε_nonneg hside hdist

/--
**Lemma 6.8 list-size bound in paper parameters.**  With the agreement
threshold `δ' = δ / l_max(δ)` and the side condition `δ / l_max(δ) ≥ 2√ε`, the
point-evaluation list has size at most `(2/δ) · l_max(δ) = 2 / δ'`. -/
theorem pointAgreementList_card_le_two_over_delta_mul_lMax
    {D : FunctionDomain} {W : Type*} [Fintype W]
    (pnt : W → D.Point) (pe : W → D.Value) {ε δ lMaxδ : ℝ}
    (hδ_pos : 0 < δ)
    (hlMax_pos : 0 < lMaxδ)
    (hε_nonneg : 0 ≤ ε)
    (hside : 2 * Real.sqrt ε ≤ δ / lMaxδ)
    (hdist : PointRepetitionDistance pnt ε) :
    ((pointAgreementList pnt pe (δ / lMaxδ)).card : ℝ)
      ≤ (2 / δ) * lMaxδ := by
  have hδ'_pos : 0 < δ / lMaxδ := div_pos hδ_pos hlMax_pos
  by_cases hδ'_le_one : δ / lMaxδ ≤ 1
  · have hcard :=
      pointAgreementList_card_le_two_div_delta' pnt pe hδ'_pos hδ'_le_one
        hε_nonneg hside hdist
    have hrewrite : 2 / (δ / lMaxδ) = (2 / δ) * lMaxδ := by
      field_simp
    rwa [hrewrite] at hcard
  · have hδ'_gt_one : 1 < δ / lMaxδ := lt_of_not_ge hδ'_le_one
    have hempty := pointAgreementList_eq_empty_of_one_lt pnt pe hδ'_gt_one
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_of_lt hlMax_pos)

namespace RightTuplePointEvaluationGraph

variable {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
variable {tuple : Fin N → Fin k → D.Point}

/--
The point-evaluation match `evalp(a, C_A(a)) = pe(a)` from Lemma 6.8 (ii),
specialized to the right-evaluator point side (the `W`-vertex is `a ∈ A`). -/
def PointEvalMatches (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.base.graph.A → SigmaA.Decoded) (pe : G.base.graph.A → D.Value)
    (a : G.base.graph.A) : Prop :=
  G.evalPoint a (CA a) = pe a

end RightTuplePointEvaluationGraph

/-- **Lemma 6.8 BAD₂ per-message bound**.  When an edge reads a
message `g` and the point evaluation matches `pe`, the point vertex `left e`
agrees with `pe` on `g`: `g(pnt(left e)) = pe(left e)`.  Pushing this down the
W-uniform `left` map (`pointDegree_eq`) bounds the edge probability by the word
agreement of `g` with `pe` over the vertex set. -/
private lemma eventProb_pointMatch_reads_le_wordAgreement
    {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}
    (C : RightPointReaderLDRC D Target k N tuple)
    (pnt : C.evalGraph.base.graph.A → D.Point)
    (hpnt : ∀ a, C.evalGraph.point a = pnt a)
    (pe : C.evalGraph.base.graph.A → D.Value)
    (CA : C.evalGraph.base.graph.A → C.SigmaA.Decoded)
    (CB : C.evalGraph.base.graph.B → Target.Decoded)
    (g : D.Decoded) :
    @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
        (fun e => C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
          C.evalGraph.EdgeReadsUnder CA CB e g)
      ≤ Codes.Agreement.wordAgreementProb (pointRepetitionCode pnt) pe g := by
  classical
  have hmono : ∀ e,
      (C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
        C.evalGraph.EdgeReadsUnder CA CB e g) →
      pointRepetitionCode pnt g (C.evalGraph.base.graph.left e) =
        pe (C.evalGraph.base.graph.left e) := by
    rintro e ⟨hmatch, hread⟩
    unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
      RightTuplePointEvaluationGraph.EdgeReads at hread
    obtain ⟨_, hpv⟩ := hread
    unfold RightTuplePointEvaluationGraph.PointVertexReads at hpv
    unfold RightTuplePointEvaluationGraph.PointEvalMatches at hmatch
    unfold pointRepetitionCode
    rw [← hpnt (C.evalGraph.base.graph.left e), ← hpv, hmatch]
  have hreg : ∀ a : C.evalGraph.base.graph.A,
      Fintype.card {e : C.evalGraph.base.graph.Edge //
        C.evalGraph.base.graph.left e = a} = C.evalGraph.pointDegree :=
    fun a => C.evalGraph.pointDegree_eq a
  refine le_trans (Probability.eventProb_mono hmono) ?_
  refine le_trans (Probability.eventProb_comp_le_of_fiber_card_const
    (fun e => C.evalGraph.base.graph.left e)
    (fun a => pointRepetitionCode pnt g a = pe a) hreg) ?_
  exact le_of_eq rfl

/--
**Lemma 6.8 (List decoding for point evaluations)**, over a right
point-variant reader LDRC `C`.

For every point evaluation `pe : A → R` and every `δ` with `δ_min ≤ δ < 1` and
`l_max(δ) > 0`, writing `δ' = δ / l_max(δ)` for the agreement threshold, there is a
candidate list `gs = pointAgreementList pnt pe δ'` of decoded functions with:

* (list size, by Plotkin / Proposition 5.4 on the
  repetition code) `gs.card ≤ (2/δ) · l_max(δ)`; and

* (edge bound, `O(δ)`) for `C`'s list-decoding output `messages` of
  `C_B` and `δ`, and every `C_A`, the bad event — `e` satisfied (i), the point
  evaluation matches (ii, `evalp(a, C_A(a)) = pe(a)`), and `e` reads no element
  of `{messages} ∩ {gs}` (iii) — has probability at most
  `(soundnessConstant + 1) · δ`.  This splits into `BAD₁` (reads none of
  `messages`: bounded by `C.listDecoding`) and `BAD₂` (reads some `fⱼ ∈ messages`
  with `fⱼ ∉ gs`: the δ'-agreement bound, via the point-variant W-degree
  uniformity `pointDegree_eq` and the regular pushforward
  `eventProb_comp_le_of_fiber_card_const`).

`hdist` is the repetition-code distance `1 - ε` and `hside` is the
side condition `2√ε ≤ δ / l_max(δ)`. -/
theorem lemma68_pointListDecoding
    {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}
    (C : RightPointReaderLDRC D Target k N tuple)
    (pnt : C.evalGraph.base.graph.A → D.Point)
    (hpnt : ∀ a, C.evalGraph.point a = pnt a)
    (pe : C.evalGraph.base.graph.A → D.Value)
    {ε δ : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hδ_min : C.quality.deltaMin ≤ δ) (hδ_lt_one : δ < 1)
    (hlMax_pos : 0 < C.quality.listMax.bound δ)
    (hside : 2 * Real.sqrt ε ≤ δ / C.quality.listMax.bound δ)
    (hdist : PointRepetitionDistance pnt ε) :
    ∃ gs : Finset D.Decoded,
      ((gs.card : ℝ) ≤ (2 / δ) * C.quality.listMax.bound δ) ∧
        ∀ (CB : C.evalGraph.base.graph.B → Target.Decoded),
          ∃ messages : List D.Decoded,
            (messages.length : ℝ) ≤ C.quality.listMax.bound δ ∧
              ∀ CA : C.evalGraph.base.graph.A → C.SigmaA.Decoded,
                @Probability.eventProb C.evalGraph.base.graph.Edge
                    C.evalGraph.base.graph.fintypeEdge
                    (fun e : C.evalGraph.base.graph.Edge =>
                      C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
                        C.evalGraph.PointEvalMatches CA pe
                          (C.evalGraph.base.graph.left e) ∧
                        (∀ f, f ∈ messages → f ∈ gs →
                          ¬ C.evalGraph.EdgeReadsUnder CA CB e f))
                  ≤ (C.soundnessConstant + 1) * δ := by
  classical
  -- The candidate list `gs` is the point-agreement list of the repetition code.
  refine ⟨pointAgreementList pnt pe (δ / C.quality.listMax.bound δ), ?_, ?_⟩
  · -- list-size bound (Proposition 5.4 on the repetition code).
    have hδ_pos : 0 < δ := lt_of_lt_of_le C.quality.deltaMin_pos hδ_min
    exact pointAgreementList_card_le_two_over_delta_mul_lMax pnt pe
      hδ_pos hlMax_pos hε_nonneg hside hdist
  · intro CB
    rcases C.listDecoding CB hδ_min hδ_lt_one with ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    have hδ_pos : 0 < δ := lt_of_lt_of_le C.quality.deltaMin_pos hδ_min
    -- Split the bad event into `BAD₁` (reads none of `messages` at all) and `BAD₂`
    -- (reads some `fⱼ ∈ messages` with `fⱼ ∉ gs`, and the point evaluation matches).
    have hsplit : ∀ e,
        (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
          C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
          (∀ f, f ∈ messages → f ∈ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) →
            ¬ C.evalGraph.EdgeReadsUnder CA CB e f)) →
        (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            ∀ f, f ∈ messages → ¬ C.evalGraph.EdgeReadsUnder CA CB e f) ∨
          (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            ∃ f, f ∈ messages ∧
              f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
              C.evalGraph.EdgeReadsUnder CA CB e f) ∨ False := by
      rintro e ⟨hsat, hmatch, hinter⟩
      by_cases hall : ∀ f, f ∈ messages → ¬ C.evalGraph.EdgeReadsUnder CA CB e f
      · exact Or.inl ⟨hsat, hall⟩
      · push Not at hall
        obtain ⟨f, hfm, hreads⟩ := hall
        refine Or.inr (Or.inl ⟨hsat, hmatch, f, hfm, ?_, hreads⟩)
        exact fun hfgs => hinter f hfm hfgs hreads
    refine le_trans (Probability.eventProb_union3_le hsplit) ?_
    -- BAD₁ is bounded by `C.listDecoding`'s soundness; BAD₂ by the δ'-agreement bound.
    have hb1 := hsound CA
    have hb2 :
        @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
            (fun e => C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
              C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
              ∃ f, f ∈ messages ∧
                f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
                C.evalGraph.EdgeReadsUnder CA CB e f)
          ≤ δ := by
      -- BAD₂: union over `f ∈ messages` (indexed by `Fin len`)
      -- with `f ∉ gs`; each term is `≤ δ' = δ/l_max(δ)` by the word-agreement bound,
      -- summing to `len·δ' ≤ l_max(δ)·δ' = δ`.
      have hδ'_pos : 0 < δ / C.quality.listMax.bound δ := div_pos hδ_pos hlMax_pos
      have hred : ∀ e,
          (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            ∃ f, f ∈ messages ∧
              f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
              C.evalGraph.EdgeReadsUnder CA CB e f) →
          ∃ i : Fin messages.length,
            C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            C.evalGraph.EdgeReadsUnder CA CB e (messages.get i) ∧
            messages.get i ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) := by
        rintro e ⟨_, hmatch, f, hfm, hfgs, hread⟩
        obtain ⟨i, hi⟩ := List.get_of_mem hfm
        exact ⟨i, hmatch, by rw [hi]; exact hread, by rw [hi]; exact hfgs⟩
      refine le_trans (Probability.eventProb_mono hred) ?_
      refine le_trans (Probability.eventProb_exists_le_sum _) ?_
      have hper : ∀ i : Fin messages.length,
          @Probability.eventProb _ C.evalGraph.base.graph.fintypeEdge
            (fun e => C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
              C.evalGraph.EdgeReadsUnder CA CB e (messages.get i) ∧
              messages.get i ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ))
          ≤ δ / C.quality.listMax.bound δ := by
        intro i
        by_cases hgs : messages.get i ∈
            pointAgreementList pnt pe (δ / C.quality.listMax.bound δ)
        · refine le_trans (Probability.eventProb_mono (F := fun _ => False)
            (fun e he => he.2.2 hgs)) ?_
          rw [Probability.eventProb_false]; exact le_of_lt hδ'_pos
        · refine le_trans (Probability.eventProb_mono
            (F := fun e => C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
              C.evalGraph.EdgeReadsUnder CA CB e (messages.get i))
            (fun e he => ⟨he.1, he.2.1⟩)) ?_
          refine le_trans
            (eventProb_pointMatch_reads_le_wordAgreement C pnt hpnt pe CA CB (messages.get i)) ?_
          have hmem : δ / C.quality.listMax.bound δ ≤
              Codes.Agreement.wordAgreementProb (pointRepetitionCode pnt) pe (messages.get i) →
              messages.get i ∈ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) := by
            intro h
            unfold pointAgreementList Codes.Agreement.tauAdmissibleSet
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          exact le_of_lt (not_le.mp (fun h => hgs (hmem h)))
      refine le_trans (Finset.sum_le_sum (fun i _ => hper i)) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : C.quality.listMax.bound δ ≠ 0 := ne_of_gt hlMax_pos
      calc (messages.length : ℝ) * (δ / C.quality.listMax.bound δ)
          ≤ C.quality.listMax.bound δ * (δ / C.quality.listMax.bound δ) :=
            mul_le_mul_of_nonneg_right hlen (le_of_lt hδ'_pos)
        _ = δ := by field_simp
    have h0 : @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
        (fun _ => False) = 0 := Probability.eventProb_false
    linarith [hb1, hb2, h0]

/-- **Lemma 6.8, bad-event bound with explicit lists.** The bad-event bound of
`lemma68_pointListDecoding` for fixed `C_A` and `C_B`, with the two lists of the paper given
explicitly:

* the projection candidates are exactly
  `pointAgreementList pnt pe (δ / l_max(δ))`;
* the inner messages are exactly the reader's own `listDecoding` output for the
  fixed `CB`.

This bound needs neither the distance hypothesis nor the side condition. It is the form used in
§16, where the padded message `f_{b_out,i}` is defined from the inner list decoder's output. -/
theorem lemma68_pointListDecoding_explicit
    {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}
    (C : RightPointReaderLDRC D Target k N tuple)
    (pnt : C.evalGraph.base.graph.A → D.Point)
    (hpnt : ∀ a, C.evalGraph.point a = pnt a)
    (pe : C.evalGraph.base.graph.A → D.Value)
    {δ : ℝ}
    (hδ_min : C.quality.deltaMin ≤ δ) (hδ_lt_one : δ < 1)
    (hlMax_pos : 0 < C.quality.listMax.bound δ)
    (CB : C.evalGraph.base.graph.B → Target.Decoded)
    (CA : C.evalGraph.base.graph.A → C.SigmaA.Decoded) :
    @Probability.eventProb C.evalGraph.base.graph.Edge
        C.evalGraph.base.graph.fintypeEdge
        (fun e : C.evalGraph.base.graph.Edge =>
          C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            C.evalGraph.PointEvalMatches CA pe
              (C.evalGraph.base.graph.left e) ∧
            (∀ f,
              f ∈ (C.listDecoding CB hδ_min hδ_lt_one).choose →
                f ∈ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) →
                  ¬ C.evalGraph.EdgeReadsUnder CA CB e f))
      ≤ (C.soundnessConstant + 1) * δ := by
  classical
  let messages := (C.listDecoding CB hδ_min hδ_lt_one).choose
  change
    @Probability.eventProb C.evalGraph.base.graph.Edge
        C.evalGraph.base.graph.fintypeEdge
        (fun e : C.evalGraph.base.graph.Edge =>
          C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            C.evalGraph.PointEvalMatches CA pe
              (C.evalGraph.base.graph.left e) ∧
            (∀ f,
              f ∈ messages →
                f ∈ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) →
                  ¬ C.evalGraph.EdgeReadsUnder CA CB e f))
      ≤ (C.soundnessConstant + 1) * δ
  have hδ_pos : 0 < δ := lt_of_lt_of_le C.quality.deltaMin_pos hδ_min
  have hlen : (messages.length : ℝ) ≤ C.quality.listMax.bound δ :=
    (C.listDecoding CB hδ_min hδ_lt_one).choose_spec.1
  have hsplit : ∀ e,
      (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
        C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
        (∀ f, f ∈ messages → f ∈ pointAgreementList pnt pe
            (δ / C.quality.listMax.bound δ) →
          ¬ C.evalGraph.EdgeReadsUnder CA CB e f)) →
      (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
          ∀ f, f ∈ messages → ¬ C.evalGraph.EdgeReadsUnder CA CB e f) ∨
        (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
          C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
          ∃ f, f ∈ messages ∧
            f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
            C.evalGraph.EdgeReadsUnder CA CB e f) ∨ False := by
    rintro e ⟨hsat, hmatch, hinter⟩
    by_cases hall : ∀ f, f ∈ messages → ¬ C.evalGraph.EdgeReadsUnder CA CB e f
    · exact Or.inl ⟨hsat, hall⟩
    · push Not at hall
      obtain ⟨f, hfm, hreads⟩ := hall
      refine Or.inr (Or.inl ⟨hsat, hmatch, f, hfm, ?_, hreads⟩)
      exact fun hfgs => hinter f hfm hfgs hreads
  refine le_trans (Probability.eventProb_union3_le hsplit) ?_
  have hb1 := (C.listDecoding CB hδ_min hδ_lt_one).choose_spec.2 CA
  have hb2 :
      @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
          (fun e => C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
            C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            ∃ f, f ∈ messages ∧
              f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
              C.evalGraph.EdgeReadsUnder CA CB e f)
        ≤ δ := by
    have hδ'_pos : 0 < δ / C.quality.listMax.bound δ := div_pos hδ_pos hlMax_pos
    have hred : ∀ e,
        (C.evalGraph.base.graph.SatisfiesEdgeUnder CA CB e ∧
          C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
          ∃ f, f ∈ messages ∧
            f ∉ pointAgreementList pnt pe (δ / C.quality.listMax.bound δ) ∧
            C.evalGraph.EdgeReadsUnder CA CB e f) →
        ∃ i : Fin messages.length,
          C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
          C.evalGraph.EdgeReadsUnder CA CB e (messages.get i) ∧
          messages.get i ∉ pointAgreementList pnt pe
            (δ / C.quality.listMax.bound δ) := by
      rintro e ⟨_, hmatch, f, hfm, hfgs, hread⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hfm
      exact ⟨i, hmatch, by rw [hi]; exact hread, by rw [hi]; exact hfgs⟩
    refine le_trans (Probability.eventProb_mono hred) ?_
    refine le_trans (Probability.eventProb_exists_le_sum _) ?_
    have hper : ∀ i : Fin messages.length,
        @Probability.eventProb _ C.evalGraph.base.graph.fintypeEdge
          (fun e => C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            C.evalGraph.EdgeReadsUnder CA CB e (messages.get i) ∧
            messages.get i ∉ pointAgreementList pnt pe
              (δ / C.quality.listMax.bound δ))
        ≤ δ / C.quality.listMax.bound δ := by
      intro i
      by_cases hgs : messages.get i ∈
          pointAgreementList pnt pe (δ / C.quality.listMax.bound δ)
      · refine le_trans (Probability.eventProb_mono (F := fun _ => False)
          (fun e he => he.2.2 hgs)) ?_
        rw [Probability.eventProb_false]; exact le_of_lt hδ'_pos
      · refine le_trans (Probability.eventProb_mono
          (F := fun e => C.evalGraph.PointEvalMatches CA pe (C.evalGraph.base.graph.left e) ∧
            C.evalGraph.EdgeReadsUnder CA CB e (messages.get i))
          (fun e he => ⟨he.1, he.2.1⟩)) ?_
        refine le_trans
          (eventProb_pointMatch_reads_le_wordAgreement C pnt hpnt pe CA CB (messages.get i)) ?_
        have hmem : δ / C.quality.listMax.bound δ ≤
            Codes.Agreement.wordAgreementProb (pointRepetitionCode pnt) pe (messages.get i) →
            messages.get i ∈ pointAgreementList pnt pe
              (δ / C.quality.listMax.bound δ) := by
          intro h
          unfold pointAgreementList Codes.Agreement.tauAdmissibleSet
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        exact le_of_lt (not_le.mp (fun h => hgs (hmem h)))
    refine le_trans (Finset.sum_le_sum (fun i _ => hper i)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : C.quality.listMax.bound δ ≠ 0 := ne_of_gt hlMax_pos
    calc (messages.length : ℝ) * (δ / C.quality.listMax.bound δ)
        ≤ C.quality.listMax.bound δ * (δ / C.quality.listMax.bound δ) :=
          mul_le_mul_of_nonneg_right hlen (le_of_lt hδ'_pos)
      _ = δ := by field_simp
  have h0 : @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
      (fun _ => False) = 0 := Probability.eventProb_false
  linarith [hb1, hb2, h0]

end

end
end PCP.MRTwoQuery
