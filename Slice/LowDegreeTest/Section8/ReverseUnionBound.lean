import Probability.Events.Basic
import Probability.Events.Bounds
import Probability.Events.ProductConditioning
import Slice.Card
import ForMathlib.Data.Nat.ChooseDescFactorial

/-!
# The reverse union bound on the slice (DFH25 Lemma 1.4)

Let `H` be a `d`-uniform hypergraph on `Fin n` and `Y` an event on the uniform `k`-slice such
that, for every edge `I` of `H`, the conditional probability of `Y` given `I ⊆ S` is at least
`c`. Then the probability that `S` contains an edge of `H` is at most `C · Pr[Y]`, with `C`
depending only on `d` and `c` (`uniformSlice_reverseUnion`). This is Lemma 1.4 of DFH25; the
proof follows DFH25 Section 7: prune `H` to a subhypergraph of bounded branching factor
(Lemma 7.2), and use that bounded-branching edges are uniquely hit with constant probability
(Lemma 7.5, Corollary 7.6). TR26-152 uses it in the proof of Lemma 8.1.

## References

* [DFH25]: Irit Dinur, Yuval Filmus, Prahladh Harsha, *Agreement Tests on Graphs and
  Hypergraphs*.
* Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*,
  ECCC TR26-152.
-/

namespace Slice.LowDegreeTest

noncomputable section

/-- The uniform `k`-slice of `Fin n`, as the finset of `k`-element subsets of `Fin n`
(`Finset.powersetCard`). -/
abbrev uniformSlice (n k : ℕ) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- The slice point `S` hits the hypergraph `H` when it contains one of its edges. -/
def uniformSliceHit {n k : ℕ}
    (H : Finset (Finset (Fin n))) (S : uniformSlice n k) : Prop :=
  ∃ I ∈ H, I ⊆ S.1

/-- `I` is the unique hit of `S`: `S` contains `I`, and every edge of `H` contained in `S` is
`I`. -/
def uniformSliceUniqueHit {n k : ℕ}
    (H : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (S : uniformSlice n k) : Prop :=
  I ⊆ S.1 ∧ ∀ J ∈ H, J ⊆ S.1 → J = I

/-- The hypergraph `H` is `d`-uniform: every edge has exactly `d` elements. -/
def uniformSliceDUniform {n d : ℕ}
    (H : Finset (Finset (Fin n))) : Prop :=
  ∀ I ∈ H, I.card = d

/-- The hypergraph `H` has branching factor `rho` (DFH25 Section 7.1): every set `A` with
`|A| ≤ d` is contained in at most `rho ^ (d - |A|)` edges of `H`. -/
def uniformSliceBranchingFactor {n d : ℕ}
    (H : Finset (Finset (Fin n))) (rho : ℝ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ d →
    ((H.filter (fun I => A ⊆ I)).card : ℝ) ≤ rho ^ (d - A.card)

/-- The branching bound after the first `e` pruning stages: every set `A` with
`d - e ≤ |A|` is contained in at most `rho ^ (d - |A|)` edges of `H`. -/
def uniformSliceBoundedBranchingFactor {n d e : ℕ}
    (H : Finset (Finset (Fin n))) (rho : ℝ) : Prop :=
  ∀ A : Finset (Fin n), d - e ≤ A.card →
    ((H.filter (fun I => A ⊆ I)).card : ℝ) ≤ rho ^ (d - A.card)

/-- The high-degree sets at pruning stage `e`: the `(d - e)`-element sets contained in at
least `rho ^ e` edges of `H`. -/
def uniformSliceHighDegreeFamily {n d e : ℕ}
    (H : Finset (Finset (Fin n))) (rho : ℝ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun A =>
    A.card = d - e ∧
      ((H.filter (fun I => A ⊆ I)).card : ℝ) ≥ rho ^ e)

/-- The edges of `H` that contain no set of `B`. -/
def uniformSliceRemoveExtensions {n : ℕ}
    (H B : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.filter (fun I => ∀ A ∈ B, ¬ A ⊆ I)

/-- Removing the edges that extend a high-degree set at stage `e` extends the branching bound
from stage `e - 1` to stage `e`. -/
lemma uniformSlice_highDegree_residual_boundedBranching
    {n d e : ℕ} {rho : ℝ} (H : Finset (Finset (Fin n)))
    (he : 0 < e) (hed : e ≤ d) (hrho : 0 ≤ rho)
    (hbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho) :
    uniformSliceBoundedBranchingFactor (d := d) (e := e)
      (uniformSliceRemoveExtensions H
        (uniformSliceHighDegreeFamily (d := d) (e := e) H rho)) rho := by
  classical
  let B := uniformSliceHighDegreeFamily (d := d) (e := e) H rho
  let Hnext := uniformSliceRemoveExtensions H B
  change uniformSliceBoundedBranchingFactor (d := d) (e := e) Hnext rho
  intro A hA
  have hfilter_subset : ∀ A,
      Hnext.filter (fun I => A ⊆ I) ⊆
        H.filter (fun I => A ⊆ I) := by
    intro A I hI
    have hI' := Finset.mem_filter.mp hI
    exact Finset.mem_filter.mpr
      ⟨Finset.filter_subset _ _ hI'.1, hI'.2⟩
  by_cases hAe : A.card = d - e
  · have hexp : d - A.card = e := by omega
    by_cases hAB : A ∈ B
    · have hcard0 : (Hnext.filter (fun I => A ⊆ I)).card = 0 := by
        by_contra hne
        have hpos : 0 < (Hnext.filter (fun I => A ⊆ I)).card :=
          Nat.pos_of_ne_zero hne
        obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
        have hI' := Finset.mem_filter.mp hI
        have hnot := (Finset.mem_filter.mp hI'.1).2 A hAB
        exact hnot hI'.2
      rw [hcard0, hexp]
      simpa using (pow_nonneg hrho e)
    · have hdegree_lt :
          ((H.filter (fun I => A ⊆ I)).card : ℝ) < rho ^ e := by
        apply lt_of_not_ge
        intro hge
        apply hAB
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hAe, hge⟩
      have hlt :
          ((Hnext.filter (fun I => A ⊆ I)).card : ℝ) <
            rho ^ (d - A.card) := by
        calc
          ((Hnext.filter (fun I => A ⊆ I)).card : ℝ) ≤
              ((H.filter (fun I => A ⊆ I)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (hfilter_subset A)
          _ < rho ^ e := hdegree_lt
          _ = rho ^ (d - A.card) := by rw [hexp]
      exact hlt.le
  · have hAold : d - (e - 1) ≤ A.card := by omega
    have hH := hbranch A hAold
    calc
      ((Hnext.filter (fun I => A ⊆ I)).card : ℝ) ≤
          ((H.filter (fun I => A ⊆ I)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hfilter_subset A)
      _ ≤ rho ^ (d - A.card) := hH

/-- The hit probability of `H` is at most the hit probability of its high-degree sets plus
that of the remaining edges. -/
lemma uniformSlice_hit_prob_le_highDegree_add_residual
    {n k d e : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ) :
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
      Probability.eventProb (fun S : uniformSlice n k =>
        uniformSliceHit
          (uniformSliceHighDegreeFamily (d := d) (e := e) H rho) S) +
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceHit
            (uniformSliceRemoveExtensions H
              (uniformSliceHighDegreeFamily (d := d) (e := e) H rho)) S) := by
  let B := uniformSliceHighDegreeFamily (d := d) (e := e) H rho
  let Hnext := uniformSliceRemoveExtensions H B
  change Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) +
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit Hnext S)
  have himp : ∀ S : uniformSlice n k,
      uniformSliceHit H S →
        uniformSliceHit B S ∨ uniformSliceHit Hnext S := by
    intro S hS
    rcases hS with ⟨I, hIH, hIS⟩
    by_cases hhigh : ∃ A ∈ B, A ⊆ I
    · rcases hhigh with ⟨A, hAB, hAI⟩
      exact Or.inl ⟨A, hAB, hAI.trans hIS⟩
    · right
      have hIres : I ∈ Hnext := by
        apply Finset.mem_filter.mpr
        refine ⟨hIH, ?_⟩
        intro A hAB hAI
        exact hhigh ⟨A, hAB, hAI⟩
      exact ⟨I, hIres, hIS⟩
  apply le_trans (Probability.eventProb_mono himp)
  exact Probability.eventProb_or_le _ _

/-- The residual families of the pruning: `H` at stage `0`, and at stage `e + 1` the stage-`e`
family with every edge removed that extends one of its high-degree `(d - e - 1)`-sets. -/
def uniformSlicePruningFamily {n d : ℕ}
    (H : Finset (Finset (Fin n))) (rho : ℝ) : ℕ → Finset (Finset (Fin n))
  | 0 => H
  | e + 1 =>
      uniformSliceRemoveExtensions
        (uniformSlicePruningFamily (d := d) H rho e)
        (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
          (uniformSlicePruningFamily (d := d) H rho e) rho)

lemma uniformSlice_initial_boundedBranching
    {n d : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ)
    (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H) :
    uniformSliceBoundedBranchingFactor (d := d) (e := 0) H rho := by
  classical
  intro A hA
  by_cases hEq : A.card = d
  · have hfilter_subset : H.filter (fun I => A ⊆ I) ⊆ {A} := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      have hIcard := hD I hI'.1
      have hEqAI : A = I :=
        Finset.eq_of_subset_of_card_le hI'.2 (by
          simpa [hEq] using hIcard.le)
      exact Finset.mem_singleton.mpr hEqAI.symm
    have hfilter_card : (H.filter (fun I => A ⊆ I)).card ≤ 1 := by
      calc
        (H.filter (fun I => A ⊆ I)).card ≤ ({A} : Finset (Finset (Fin n))).card :=
          Finset.card_le_card hfilter_subset
        _ ≤ 1 := by simp
    calc
      ((H.filter (fun I => A ⊆ I)).card : ℝ) ≤ 1 := by
        exact_mod_cast hfilter_card
      _ = rho ^ (d - A.card) := by simp [hEq]
  · have hgt : d < A.card := by omega
    have hfilter_empty : H.filter (fun I => A ⊆ I) = ∅ := by
      ext I
      constructor
      · intro hI
        have hI' := Finset.mem_filter.mp hI
        have hIcard := hD I hI'.1
        have hAIcard : A.card ≤ I.card := Finset.card_le_card hI'.2
        omega
      · simp
    rw [hfilter_empty]
    simp [pow_nonneg hrho]

lemma uniformSlice_pruningFamily_boundedBranching
    {n d : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ)
    (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H) :
    ∀ m ≤ d, uniformSliceBoundedBranchingFactor (d := d) (e := m)
      (uniformSlicePruningFamily (d := d) H rho m) rho := by
  intro m
  induction m with
  | zero =>
      intro _
      simpa [uniformSlicePruningFamily] using
        uniformSlice_initial_boundedBranching H rho hrho hD
  | succ m ih =>
      intro hmd
      change uniformSliceBoundedBranchingFactor (d := d) (e := m + 1)
        (uniformSliceRemoveExtensions
          (uniformSlicePruningFamily (d := d) H rho m)
          (uniformSliceHighDegreeFamily (d := d) (e := m + 1)
            (uniformSlicePruningFamily (d := d) H rho m) rho)) rho
      exact uniformSlice_highDegree_residual_boundedBranching
        (uniformSlicePruningFamily (d := d) H rho m)
        (by omega) (by omega) hrho
        (ih (by omega))

lemma uniformSlice_pruningFamily_branching
    {n d : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ)
    (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H) :
    uniformSliceBranchingFactor (d := d)
      (uniformSlicePruningFamily (d := d) H rho d) rho := by
  have hbound := uniformSlice_pruningFamily_boundedBranching H rho hrho hD d
    (le_rfl)
  intro A hA
  exact hbound A (by omega)

/-- Iterating the one-stage split: the hit probability of `H` is at most the sum of the
hit probabilities of the high-degree families of the first `m` stages plus that of the
stage-`m` residual family. -/
lemma uniformSlice_hit_prob_le_pruning_prefix
    {n k d m : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ) :
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
      (∑ e ∈ Finset.range m, Probability.eventProb (fun S : uniformSlice n k =>
        uniformSliceHit
          (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
            (uniformSlicePruningFamily (d := d) H rho e) rho) S)) +
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceHit (uniformSlicePruningFamily (d := d) H rho m) S) := by
  induction m with
  | zero => simp [uniformSlicePruningFamily]
  | succ m ih =>
      have hsplit := uniformSlice_hit_prob_le_highDegree_add_residual
        (n := n) (k := k) (d := d) (e := m + 1)
        (uniformSlicePruningFamily (d := d) H rho m) rho
      calc
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
            (∑ e ∈ Finset.range m, Probability.eventProb (fun S : uniformSlice n k =>
              uniformSliceHit
                (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
                  (uniformSlicePruningFamily (d := d) H rho e) rho) S)) +
              Probability.eventProb (fun S : uniformSlice n k =>
                uniformSliceHit (uniformSlicePruningFamily (d := d) H rho m) S) := ih
        _ ≤
            (∑ e ∈ Finset.range m, Probability.eventProb (fun S : uniformSlice n k =>
              uniformSliceHit
                (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
                  (uniformSlicePruningFamily (d := d) H rho e) rho) S)) +
              (Probability.eventProb (fun S : uniformSlice n k =>
                uniformSliceHit
                  (uniformSliceHighDegreeFamily (d := d) (e := m + 1)
                    (uniformSlicePruningFamily (d := d) H rho m) rho) S) +
                Probability.eventProb (fun S : uniformSlice n k =>
                  uniformSliceHit
                    (uniformSlicePruningFamily (d := d) H rho (m + 1)) S)) := by
          exact add_le_add_right hsplit _
        _ =
            (∑ e ∈ Finset.range (m + 1), Probability.eventProb
              (fun S : uniformSlice n k =>
                uniformSliceHit
                  (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
                    (uniformSlicePruningFamily (d := d) H rho e) rho) S)) +
              Probability.eventProb (fun S : uniformSlice n k =>
                uniformSliceHit
                  (uniformSlicePruningFamily (d := d) H rho (m + 1)) S) := by
          rw [Finset.sum_range_succ]
          ring

/-- The `d + 1` candidate families of the pruning: the high-degree families of stages
`1, …, d`, and the final residual family. -/
def uniformSlicePruningPart {n d : ℕ}
    (H : Finset (Finset (Fin n))) (rho : ℝ) : Fin (d + 1) →
      Finset (Finset (Fin n)) :=
  Fin.lastCases
    (uniformSlicePruningFamily (d := d) H rho d)
    (fun e =>
      uniformSliceHighDegreeFamily (d := d) (e := e.val + 1)
        (uniformSlicePruningFamily (d := d) H rho e.val) rho)

/-- One of the `d + 1` pruning candidates has hit probability at least `1 / (d + 1)` times
that of `H`. -/
lemma uniformSlice_exists_pruning_part_hit_ge
    {n k d : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ) :
    ∃ e : Fin (d + 1),
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) /
          ((d + 1 : ℕ) : ℝ) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceHit (uniformSlicePruningPart H rho e) S) := by
  let b : ℕ → ℝ := fun e =>
    Probability.eventProb (fun S : uniformSlice n k =>
      uniformSliceHit
        (uniformSliceHighDegreeFamily (d := d) (e := e + 1)
          (uniformSlicePruningFamily (d := d) H rho e) rho) S)
  let a : Fin (d + 1) → ℝ := fun e =>
    Probability.eventProb (fun S : uniformSlice n k =>
      uniformSliceHit (uniformSlicePruningPart H rho e) S)
  have hcast : ∀ e : Fin d, a e.castSucc = b e.val := by
    intro e
    simp [a, b, uniformSlicePruningPart]
  have hlast : a (Fin.last d) =
      Probability.eventProb (fun S : uniformSlice n k =>
        uniformSliceHit (uniformSlicePruningFamily (d := d) H rho d) S) := by
    simp [a, uniformSlicePruningPart]
  have hsum_eq :
      (∑ e : Fin (d + 1), a e) =
        (∑ e ∈ Finset.range d, b e) +
          Probability.eventProb (fun S : uniformSlice n k =>
            uniformSliceHit (uniformSlicePruningFamily (d := d) H rho d) S) := by
    rw [Fin.sum_univ_castSucc]
    rw [show (∑ e : Fin d, a e.castSucc) =
        ∑ e : Fin d, b e.val by
      apply Finset.sum_congr rfl
      intro e he
      exact hcast e]
    rw [Fin.sum_univ_eq_sum_range]
    rw [hlast]
  have hprefix := uniformSlice_hit_prob_le_pruning_prefix
    (n := n) (k := k) (d := d) (m := d) H rho
  have hsum_lower : Probability.eventProb
      (fun S : uniformSlice n k => uniformSliceHit H S) ≤
      ∑ e : Fin (d + 1), a e := by
    rw [hsum_eq]
    exact hprefix
  by_contra hnone
  have hall : ∀ e : Fin (d + 1), a e <
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) /
        ((d + 1 : ℕ) : ℝ) := by
    intro e
    apply lt_of_not_ge
    intro hle
    exact hnone ⟨e, hle⟩
  have hsum_lt :
      (∑ e : Fin (d + 1), a e) <
        ∑ e : Fin (d + 1),
          Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) /
            ((d + 1 : ℕ) : ℝ) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro e he
      exact le_of_lt (hall e)
    · exact ⟨0, Finset.mem_univ _, hall 0⟩
  have hconst :
      (∑ e : Fin (d + 1),
          Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) /
            ((d + 1 : ℕ) : ℝ)) =
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) := by
    rw [Finset.sum_const, Finset.card_univ]
    norm_num [Fintype.card_fin]
    field_simp
  have hlt : Probability.eventProb
      (fun S : uniformSlice n k => uniformSliceHit H S) <
      Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H S) :=
    hsum_lower.trans_lt (hsum_lt.trans_eq hconst)
  exact (lt_irrefl _ hlt)

/-- Every residual family is a subfamily of the original family. -/
lemma uniformSlice_pruningFamily_subset
    {n d : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ) (m : ℕ) :
    uniformSlicePruningFamily (d := d) H rho m ⊆ H := by
  induction m with
  | zero => exact Finset.Subset.rfl
  | succ m ih =>
      have hstep :
          uniformSlicePruningFamily (d := d) H rho (m + 1) ⊆
            uniformSlicePruningFamily (d := d) H rho m := by
        change uniformSliceRemoveExtensions
            (uniformSlicePruningFamily (d := d) H rho m)
            (uniformSliceHighDegreeFamily (d := d) (e := m + 1)
              (uniformSlicePruningFamily (d := d) H rho m) rho) ⊆
          uniformSlicePruningFamily (d := d) H rho m
        exact Finset.filter_subset _ _
      exact hstep.trans ih

/-- Every residual family of a `d`-uniform family is `d`-uniform. -/
lemma uniformSlice_pruningFamily_dUniform
    {n d : ℕ} {H : Finset (Finset (Fin n))} (hD :
      uniformSliceDUniform (d := d) H) (rho : ℝ) (m : ℕ) :
    uniformSliceDUniform (d := d)
      (uniformSlicePruningFamily (d := d) H rho m) := by
  intro I hI
  exact hD I ((uniformSlice_pruningFamily_subset H rho m) hI)

/-- The high-degree family at stage `e` is `(d - e)`-uniform. -/
lemma uniformSlice_highDegreeFamily_dUniform
    {n d e : ℕ} (H : Finset (Finset (Fin n))) (rho : ℝ) :
    uniformSliceDUniform (d := d - e)
      (uniformSliceHighDegreeFamily (d := d) (e := e) H rho) := by
  intro A hA
  exact (Finset.mem_filter.mp hA).2.1

/-- A pruning candidate with large hit probability, together with the residual/high-degree
case split it falls in. -/
lemma uniformSlice_exists_pruning_candidate
    {n k d : ℕ} {H : Finset (Finset (Fin n))}
    (hD : uniformSliceDUniform (d := d) H) (rho : ℝ) :
    ∃ G : Finset (Finset (Fin n)),
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) /
          ((d + 1 : ℕ) : ℝ) ≤
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit G S) ∧
      ((G = uniformSlicePruningFamily (d := d) H rho d ∧
          G ⊆ H ∧ uniformSliceDUniform (d := d) G) ∨
        ∃ j : Fin d,
          G = uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
            (uniformSlicePruningFamily (d := d) H rho j.val) rho ∧
          uniformSliceDUniform (d := d - (j.val + 1)) G) := by
  rcases uniformSlice_exists_pruning_part_hit_ge (n := n) (k := k)
    (d := d) H rho with ⟨e, he⟩
  refine ⟨uniformSlicePruningPart H rho e, he, ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) e
  · left
    simp only [uniformSlicePruningPart, Fin.lastCases_last]
    refine ⟨trivial, uniformSlice_pruningFamily_subset H rho d,
      uniformSlice_pruningFamily_dUniform hD rho d⟩
  · right
    refine ⟨j, ?_, ?_⟩
    · simp only [uniformSlicePruningPart, Fin.lastCases_castSucc]
    · simpa [uniformSlicePruningPart] using
        (uniformSlice_highDegreeFamily_dUniform
          (d := d) (e := j.val + 1)
          (uniformSlicePruningFamily (d := d) H rho j.val) rho)

/-- An edge of a `d`-uniform family contains at most `2 ^ d` sets of `B`. -/
lemma uniformSlice_support_filter_card_le_two_pow
    {n d : ℕ} (H B : Finset (Finset (Fin n)))
    (hD : uniformSliceDUniform (d := d) H) :
    ∀ J ∈ H, (B.filter (fun I => I ⊆ J)).card ≤ 2 ^ d := by
  intro J hJ
  have hcard :
      (B.filter (fun I => I ⊆ J)).card ≤ J.powerset.card :=
    Finset.card_le_card_of_injOn id (by
      intro I hI
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hI).2)
      (by
        intro I hI I' hI' hEq
        exact hEq)
  simpa [Finset.card_powerset, hD J hJ] using hcard

/-- If each set `I` of `B` is given `N` edges `T I` of the `d`-uniform family `H` containing
it, then `N |B| ≤ 2 ^ d |⋃_{I ∈ B} T I|`. -/
lemma uniformSlice_extension_union_card_ge
    {n d N : ℕ} (H B : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Finset (Fin n)))
    (hD : uniformSliceDUniform (d := d) H)
    (hTsub : ∀ I ∈ B, T I ⊆ H)
    (hTcard : ∀ I ∈ B, (T I).card = N)
    (hText : ∀ I ∈ B, ∀ J ∈ T I, I ⊆ J) :
    N * B.card ≤ 2 ^ d * (B.biUnion T).card := by
  classical
  have hBunion_subset : B.biUnion T ⊆ H := by
    intro J hJ
    rcases Finset.mem_biUnion.mp hJ with ⟨I, hIB, hIJ⟩
    exact hTsub I hIB hIJ
  have hcard_as_sum : ∀ I ∈ B,
      (T I).card = ∑ J ∈ H, if J ∈ T I then (1 : ℕ) else 0 := by
    intro I hIB
    have hfilter : H.filter (fun J => J ∈ T I) = T I := by
      ext J
      constructor
      · intro hJ
        exact (Finset.mem_filter.mp hJ).2
      · intro hJ
        exact Finset.mem_filter.mpr ⟨hTsub I hIB hJ, hJ⟩
    calc
      (T I).card = (H.filter (fun J => J ∈ T I)).card := by
        rw [hfilter]
      _ = ∑ J ∈ H, if J ∈ T I then (1 : ℕ) else 0 := by
        simpa using (Finset.sum_boole (R := ℕ)
          (p := fun J => J ∈ T I) H).symm
  have htotal :
      N * B.card = ∑ J ∈ H, ∑ I ∈ B,
        if J ∈ T I then (1 : ℕ) else 0 := by
    calc
      N * B.card = ∑ I ∈ B, (T I).card := by
        calc
          N * B.card = ∑ I ∈ B, N := by simp [mul_comm]
          _ = ∑ I ∈ B, (T I).card := by
            apply Finset.sum_congr rfl
            intro I hIB
            exact (hTcard I hIB).symm
      _ = ∑ I ∈ B, ∑ J ∈ H,
          if J ∈ T I then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro I hIB
        exact hcard_as_sum I hIB
      _ = ∑ J ∈ H, ∑ I ∈ B,
          if J ∈ T I then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
  have hsupport :
      (∑ J ∈ H, ∑ I ∈ B, if J ∈ T I then (1 : ℕ) else 0) =
        ∑ J ∈ B.biUnion T, ∑ I ∈ B,
          if J ∈ T I then (1 : ℕ) else 0 := by
    symm
    apply Finset.sum_subset hBunion_subset
    intro J hJH hJnot
    apply Finset.sum_eq_zero
    intro I hIB
    by_cases hJTI : J ∈ T I
    · exact False.elim (hJnot (Finset.mem_biUnion.mpr ⟨I, hIB, hJTI⟩))
    · simp [hJTI]
  have hinner : ∀ J ∈ B.biUnion T,
      (∑ I ∈ B, if J ∈ T I then (1 : ℕ) else 0) ≤ 2 ^ d := by
    intro J hJunion
    have hJH : J ∈ H := hBunion_subset hJunion
    have hfilter_subset :
        (B.filter (fun I => J ∈ T I)) ⊆
          B.filter (fun I => I ⊆ J) := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      exact Finset.mem_filter.mpr
        ⟨hI'.1, hText I hI'.1 J hI'.2⟩
    calc
      (∑ I ∈ B, if J ∈ T I then (1 : ℕ) else 0) =
          (B.filter (fun I => J ∈ T I)).card := by
        simp
      _ ≤ (B.filter (fun I => I ⊆ J)).card :=
        Finset.card_le_card hfilter_subset
      _ ≤ 2 ^ d :=
        uniformSlice_support_filter_card_le_two_pow H B hD J hJH
  calc
    N * B.card = ∑ J ∈ H, ∑ I ∈ B,
        if J ∈ T I then (1 : ℕ) else 0 := htotal
    _ = ∑ J ∈ B.biUnion T, ∑ I ∈ B,
        if J ∈ T I then (1 : ℕ) else 0 := hsupport
    _ ≤ ∑ J ∈ B.biUnion T, 2 ^ d := by
      exact Finset.sum_le_sum fun J hJ => hinner J hJ
    _ = 2 ^ d * (B.biUnion T).card := by simp [mul_comm]

/-- If every set of `B` lies in at least `N` edges of `H`, one can choose exactly `N` such
edges for each set of `B`. -/
lemma uniformSlice_exists_extension_choice
    {n N : ℕ} (H B : Finset (Finset (Fin n)))
    (hN : ∀ I ∈ B, N ≤ (H.filter (fun J => I ⊆ J)).card) :
    ∃ T : Finset (Fin n) → Finset (Finset (Fin n)),
      (∀ I ∈ B, T I ⊆ H) ∧
      (∀ I ∈ B, (T I).card = N) ∧
      (∀ I ∈ B, ∀ J ∈ T I, I ⊆ J) := by
  classical
  let T : Finset (Fin n) → Finset (Finset (Fin n)) := fun I =>
    if hI : I ∈ B then
      Classical.choose (Finset.exists_subset_card_eq (hN I hI))
    else ∅
  have hTsub : ∀ I ∈ B, T I ⊆ H := by
    intro I hI
    have hchoice := Classical.choose_spec
      (Finset.exists_subset_card_eq (hN I hI))
    simpa [T, hI] using hchoice.1.trans (Finset.filter_subset _ _)
  have hTcard : ∀ I ∈ B, (T I).card = N := by
    intro I hI
    have hchoice := Classical.choose_spec
      (Finset.exists_subset_card_eq (hN I hI))
    simpa [T, hI] using hchoice.2
  have hText : ∀ I ∈ B, ∀ J ∈ T I, I ⊆ J := by
    intro I hI J hJ
    have hchoice := Classical.choose_spec
      (Finset.exists_subset_card_eq (hN I hI))
    have hJ' : J ∈ Classical.choose
        (Finset.exists_subset_card_eq (hN I hI)) := by
      simpa [T, hI] using hJ
    exact (Finset.mem_filter.mp (hchoice.1 hJ')).2
  exact ⟨T, hTsub, hTcard, hText⟩

/-- Branching bound for the union of chosen extensions, for sets `A` with
`|A| ≤ d - e`. -/
lemma uniformSlice_extension_union_low_branching
    {n d e : ℕ} {rho : ℝ}
    (H B : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Finset (Fin n)))
    (he : 0 < e) (hed : e ≤ d) (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H)
    (hBuniform : uniformSliceDUniform (d := d - e) B)
    (hHbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho)
    (hBbranch :
      uniformSliceBranchingFactor (d := d - e) B rho)
    (hTsub : ∀ I ∈ B, T I ⊆ H)
    (hTcard : ∀ I ∈ B, ((T I).card : ℝ) ≤ rho ^ e)
    (hText : ∀ I ∈ B, ∀ J ∈ T I, I ⊆ J)
    (A : Finset (Fin n)) (hA : A.card ≤ d - e) :
    (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * rho ^ (d - A.card) := by
  classical
  let f : Finset (Fin n) → ℝ := fun I =>
    ((T I).filter (fun J => A ⊆ J)).card
  have hfilter_subset :
      (B.biUnion T).filter (fun J => A ⊆ J) ⊆
        B.biUnion (fun I => (T I).filter (fun J => A ⊆ J)) := by
    intro J hJ
    have hJ' := Finset.mem_filter.mp hJ
    rcases Finset.mem_biUnion.mp hJ'.1 with ⟨I, hIB, hIJ⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨I, hIB, ?_⟩
    exact Finset.mem_filter.mpr ⟨hIJ, hJ'.2⟩
  have hcard :
      ((B.biUnion T).filter (fun J => A ⊆ J)).card ≤
        ∑ I ∈ B, ((T I).filter (fun J => A ⊆ J)).card := by
    calc
      ((B.biUnion T).filter (fun J => A ⊆ J)).card ≤
          (B.biUnion (fun I => (T I).filter (fun J => A ⊆ J))).card :=
        Finset.card_le_card hfilter_subset
      _ ≤ ∑ I ∈ B, ((T I).filter (fun J => A ⊆ J)).card :=
        Finset.card_biUnion_le
  have hcardReal :
      (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
        ∑ I ∈ B, f I := by
    dsimp [f]
    exact_mod_cast hcard
  have hpartition :
      (∑ I ∈ B, f I) =
        ∑ J ∈ A.powerset, ∑ I ∈ B,
          if I ∩ A = J then f I else 0 := by
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hIB
    have hJ : I ∩ A ∈ A.powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    rw [Finset.sum_eq_single (I ∩ A)]
    · simp
    · intro J hJA hne
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot hJ)
  have hclass : ∀ J ∈ A.powerset,
      (∑ I ∈ B, if I ∩ A = J then f I else 0) ≤
        rho ^ (d - A.card) := by
    intro J hJ
    have hJle : J.card ≤ d - e := by
      exact (Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hA
    have hBcard :
        ((B.filter (fun I => J ⊆ I)).card : ℝ) ≤
          rho ^ (d - e - J.card) :=
      hBbranch J hJle
    have hclass_subset :
        B.filter (fun I => I ∩ A = J) ⊆
          B.filter (fun I => J ⊆ I) := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      apply Finset.mem_filter.mpr
      refine ⟨hI'.1, ?_⟩
      rw [← hI'.2]
      exact Finset.inter_subset_left
    have hclass_card :
        ((B.filter (fun I => I ∩ A = J)).card : ℝ) ≤
          rho ^ (d - e - J.card) := by
      calc
        ((B.filter (fun I => I ∩ A = J)).card : ℝ) ≤
            ((B.filter (fun I => J ⊆ I)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hclass_subset
        _ ≤ rho ^ (d - e - J.card) := hBcard
    have hclass_card_le :
        ((B.filter (fun I => I ∩ A = J)).card : ℝ) ≤
          ((B.filter (fun I => J ⊆ I)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hclass_subset
    have hTI : ∀ I ∈ B, I ∩ A = J →
        f I ≤ rho ^ (e - (A \ J).card) := by
      intro I hIB hEq
      have hfT : f I ≤ ((T I).card : ℝ) := by
        dsimp [f]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      by_cases hJA : J = A
      · have hpowEq : rho ^ e = rho ^ (e - (A \ J).card) := by
          rw [hJA]
          simp
        calc
          f I ≤ ((T I).card : ℝ) := hfT
          _ ≤ rho ^ e := hTcard I hIB
          _ = rho ^ (e - (A \ J).card) := hpowEq
      · have hqpos : 0 < (A \ I).card := by
          by_contra hq
          have hq0 : (A \ I).card = 0 := Nat.eq_zero_of_not_pos hq
          have hsub : A ⊆ I :=
            Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hq0)
          apply hJA
          exact hEq.symm.trans (Finset.inter_eq_right.mpr hsub)
        have hdiff : A \ I = A \ J := by
          apply Finset.ext
          intro x
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨hxA, hxI⟩
            refine ⟨hxA, ?_⟩
            intro hxJ
            have hxIA : x ∈ I ∩ A := by
              rw [hEq]
              exact hxJ
            exact hxI (Finset.mem_inter.mp hxIA).1
          · rintro ⟨hxA, hxJ⟩
            refine ⟨hxA, ?_⟩
            intro hxI
            have hxIA : x ∈ I ∩ A := Finset.mem_inter.mpr ⟨hxI, hxA⟩
            apply hxJ
            rw [← hEq]
            exact hxIA
        have hKcard :
            (I ∪ A).card = d - e + (A \ J).card := by
          calc
            (I ∪ A).card = (A ∪ I).card := by rw [Finset.union_comm]
            _ = (A \ I).card + I.card :=
              (Finset.card_sdiff_add_card A I).symm
            _ = I.card + (A \ I).card := Nat.add_comm _ _
            _ = d - e + (A \ J).card := by
              rw [hBuniform I hIB, hdiff]
        have hTfilter_subset :
            (T I).filter (fun Q => A ⊆ Q) ⊆
              H.filter (fun Q => I ∪ A ⊆ Q) := by
          intro Q hQ
          have hQ' := Finset.mem_filter.mp hQ
          apply Finset.mem_filter.mpr
          refine ⟨hTsub I hIB hQ'.1, ?_⟩
          exact Finset.union_subset (hText I hIB Q hQ'.1) hQ'.2
        by_cases hnonempty :
            ((T I).filter (fun Q => A ⊆ Q)).Nonempty
        · rcases hnonempty with ⟨Q, hQ⟩
          have hQ' := Finset.mem_filter.mp hQ
          have hQH : Q ∈ H := hTsub I hIB hQ'.1
          have hKQ : I ∪ A ⊆ Q :=
            Finset.union_subset (hText I hIB Q hQ'.1) hQ'.2
          have hKle : (I ∪ A).card ≤ Q.card :=
            Finset.card_le_card hKQ
          have hqle : (A \ J).card ≤ e := by
            have hQcard := hD Q hQH
            omega
          have hKlower : d - (e - 1) ≤ (I ∪ A).card := by
            have hqposJ : 0 < (A \ J).card := by
              rw [← hdiff]
              exact hqpos
            rw [hKcard]
            omega
          have hHbound := hHbranch (I ∪ A) hKlower
          have hfH :
              f I ≤ ((H.filter (fun Q => I ∪ A ⊆ Q)).card : ℝ) := by
            dsimp [f]
            exact_mod_cast Finset.card_le_card hTfilter_subset
          have hexp : d - (I ∪ A).card = e - (A \ J).card := by
            omega
          calc
            f I ≤ ((H.filter (fun Q => I ∪ A ⊆ Q)).card : ℝ) := hfH
            _ ≤ rho ^ (d - (I ∪ A).card) := hHbound
            _ = rho ^ (e - (A \ J).card) := by rw [hexp]
        · have hzero :
              ((T I).filter (fun Q => A ⊆ Q)).card = 0 := by
            by_contra hne
            exact hnonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hne))
          dsimp [f]
          rw [hzero]
          simpa using (pow_nonneg hrho (e - (A \ J).card))
    have hsum_filter :
        (∑ I ∈ B.filter (fun I => I ∩ A = J),
            (if I ∩ A = J then f I else 0)) =
          ∑ I ∈ B, if I ∩ A = J then f I else 0 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hIB hIn
      by_cases hEq : I ∩ A = J
      · exact False.elim (hIn (Finset.mem_filter.mpr ⟨hIB, hEq⟩))
      · simp [hEq]
    have hinner_eq :
        (∑ I ∈ B, if I ∩ A = J then f I else 0) =
          ∑ I ∈ B.filter (fun I => I ∩ A = J), f I := by
      calc
        (∑ I ∈ B, if I ∩ A = J then f I else 0) =
            ∑ I ∈ B.filter (fun I => I ∩ A = J),
              (if I ∩ A = J then f I else 0) := hsum_filter.symm
        _ = ∑ I ∈ B.filter (fun I => I ∩ A = J), f I := by
          apply Finset.sum_congr rfl
          intro I hI
          simp [Finset.mem_filter.mp hI |>.2]
    by_cases hqJ : (A \ J).card ≤ e
    · have hsum_bound :
          (∑ I ∈ B.filter (fun I => I ∩ A = J), f I) ≤
            ∑ I ∈ B.filter (fun I => I ∩ A = J),
              rho ^ (e - (A \ J).card) := by
        apply Finset.sum_le_sum
        intro I hI
        exact hTI I (Finset.mem_filter.mp hI).1
          (Finset.mem_filter.mp hI).2
      calc
        (∑ I ∈ B, if I ∩ A = J then f I else 0) =
            ∑ I ∈ B.filter (fun I => I ∩ A = J), f I := hinner_eq
        _ ≤ ∑ I ∈ B.filter (fun I => I ∩ A = J),
            rho ^ (e - (A \ J).card) := hsum_bound
        _ = ((B.filter (fun I => I ∩ A = J)).card : ℝ) *
            rho ^ (e - (A \ J).card) := by simp
        _ ≤ ((B.filter (fun I => J ⊆ I)).card : ℝ) *
            rho ^ (e - (A \ J).card) := by
          exact mul_le_mul_of_nonneg_right hclass_card_le (by positivity)
        _ ≤ rho ^ (d - e - J.card) *
            rho ^ (e - (A \ J).card) := by
          exact mul_le_mul_of_nonneg_right hBcard (by positivity)
        _ = rho ^ (d - A.card) := by
          rw [← pow_add]
          congr 1
          have hsplit :
              (A \ J).card + J.card = A.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
          omega
    · have hinnerzero :
          (∑ I ∈ B, if I ∩ A = J then f I else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro I hIB
        by_cases hEq : I ∩ A = J
        · have hzero : f I = 0 := by
            dsimp [f]
            have hzeroCard :
                ((T I).filter (fun Q => A ⊆ Q)).card = 0 := by
              by_contra hne
              rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨Q, hQ⟩
              have hQ' := Finset.mem_filter.mp hQ
              have hQH : Q ∈ H := hTsub I hIB hQ'.1
              have hKQ : I ∪ A ⊆ Q :=
                Finset.union_subset (hText I hIB Q hQ'.1) hQ'.2
              have hKle : (I ∪ A).card ≤ Q.card :=
                Finset.card_le_card hKQ
              have hQcard := hD Q hQH
              have hIcard := hBuniform I hIB
              have hintercard : (I ∩ A).card = J.card :=
                congrArg Finset.card hEq
              have hunion := Finset.card_union_add_card_inter I A
              have hsplit :
                  (A \ J).card + J.card = A.card :=
                Finset.card_sdiff_add_card_eq_card
                  (Finset.mem_powerset.mp hJ)
              omega
            rw [hzeroCard]
            norm_num
          simp [hEq, hzero]
        · simp [hEq]
      calc
        (∑ I ∈ B, if I ∩ A = J then f I else 0) = 0 := hinnerzero
        _ ≤ rho ^ (d - A.card) := by
          exact pow_nonneg hrho _
  calc
    (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
        ∑ I ∈ B, f I := hcardReal
    _ = ∑ J ∈ A.powerset, ∑ I ∈ B,
        if I ∩ A = J then f I else 0 := hpartition
    _ ≤ ∑ J ∈ A.powerset, rho ^ (d - A.card) := by
      exact Finset.sum_le_sum fun J hJ => hclass J hJ
    _ = (A.powerset.card : ℝ) * rho ^ (d - A.card) := by simp
    _ = (2 : ℝ) ^ A.card * rho ^ (d - A.card) := by
      simp [Finset.card_powerset]
    _ ≤ (2 : ℝ) ^ (d - 1) * rho ^ (d - A.card) := by
      apply mul_le_mul_of_nonneg_right
      · have hAle : A.card ≤ d - 1 := by
          omega
        gcongr
        norm_num
      · exact pow_nonneg hrho _

/-- Branching bound for the union of chosen extensions, for sets `A` with
`d - e < |A|`; it follows from the stage-`(e - 1)` bound on `H`. -/
lemma uniformSlice_extension_union_high_branching
    {n d e : ℕ} {rho : ℝ}
    (H B : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Finset (Fin n)))
    (he : 0 < e) (hed : e ≤ d) (hrho : 0 ≤ rho)
    (hHbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho)
    (hTsub : ∀ I ∈ B, T I ⊆ H)
    (A : Finset (Fin n)) (hA : d - e < A.card) :
    (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
      ((2 : ℝ) ^ (d - 1) * rho) ^ (d - A.card) := by
  have hfilter_subset :
      (B.biUnion T).filter (fun J => A ⊆ J) ⊆
        H.filter (fun J => A ⊆ J) := by
    intro J hJ
    have hJ' := Finset.mem_filter.mp hJ
    rcases Finset.mem_biUnion.mp hJ'.1 with ⟨I, hIB, hIJ⟩
    exact Finset.mem_filter.mpr ⟨hTsub I hIB hIJ, hJ'.2⟩
  have hold : d - (e - 1) ≤ A.card := by omega
  have hbase :
      (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
        rho ^ (d - A.card) := by
    calc
      (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
          ((H.filter (fun J => A ⊆ J)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hfilter_subset
      _ ≤ rho ^ (d - A.card) := hHbranch A hold
  have hs : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    exact one_le_pow₀ (by norm_num)
  have hbasepow : rho ^ (d - A.card) ≤
      ((2 : ℝ) ^ (d - 1) * rho) ^ (d - A.card) := by
    rw [mul_pow]
    calc
      rho ^ (d - A.card) = 1 * rho ^ (d - A.card) := by ring
      _ ≤ ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) *
          rho ^ (d - A.card) := by
        exact mul_le_mul_of_nonneg_right
          (one_le_pow₀ hs) (pow_nonneg hrho _)
  exact hbase.trans hbasepow

/-- The union of chosen extensions has branching factor `2 ^ (d - 1) * rho`. -/
lemma uniformSlice_extension_union_branching
    {n d e : ℕ} {rho : ℝ}
    (H B : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Finset (Fin n)))
    (he : 0 < e) (hed : e ≤ d) (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H)
    (hBuniform : uniformSliceDUniform (d := d - e) B)
    (hHbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho)
    (hBbranch :
      uniformSliceBranchingFactor (d := d - e) B rho)
    (hTsub : ∀ I ∈ B, T I ⊆ H)
    (hTcard : ∀ I ∈ B, ((T I).card : ℝ) ≤ rho ^ e)
    (hText : ∀ I ∈ B, ∀ J ∈ T I, I ⊆ J) :
    uniformSliceBranchingFactor (d := d) (B.biUnion T)
      ((2 : ℝ) ^ (d - 1) * rho) := by
  intro A hA
  by_cases hAlow : A.card ≤ d - e
  · have hlow := uniformSlice_extension_union_low_branching H B T he hed hrho
      hD hBuniform hHbranch hBbranch hTsub hTcard hText A hAlow
    have hqpos : 1 ≤ d - A.card := by omega
    have hs : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      exact one_le_pow₀ (by norm_num)
    have hspow : (2 : ℝ) ^ (d - 1) ≤
        ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) := by
      calc
        (2 : ℝ) ^ (d - 1) = ((2 : ℝ) ^ (d - 1)) ^ 1 := by simp
        _ ≤ ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) := by
          have hpow : (1 : ℝ) ≤
              ((2 : ℝ) ^ (d - 1)) ^ (d - A.card - 1) :=
            one_le_pow₀ hs
          calc
            ((2 : ℝ) ^ (d - 1)) ^ 1 =
                1 * (2 : ℝ) ^ (d - 1) := by simp
            _ ≤ ((2 : ℝ) ^ (d - 1)) ^ (d - A.card - 1) *
                (2 : ℝ) ^ (d - 1) := by
              exact mul_le_mul_of_nonneg_right hpow
                (by positivity)
            _ = ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) := by
              calc
                ((2 : ℝ) ^ (d - 1)) ^ (d - A.card - 1) *
                    (2 : ℝ) ^ (d - 1) =
                    ((2 : ℝ) ^ (d - 1)) ^
                      ((d - A.card - 1) + 1) :=
                  (pow_succ _ _).symm
                _ = ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) := by
                  congr 1
                  omega
    calc
      (((B.biUnion T).filter (fun J => A ⊆ J)).card : ℝ) ≤
          (2 : ℝ) ^ (d - 1) * rho ^ (d - A.card) := hlow
      _ ≤ ((2 : ℝ) ^ (d - 1)) ^ (d - A.card) *
            rho ^ (d - A.card) :=
        mul_le_mul_of_nonneg_right hspow (pow_nonneg hrho _)
      _ = ((2 : ℝ) ^ (d - 1) * rho) ^ (d - A.card) := by
        rw [mul_pow]
  · exact uniformSlice_extension_union_high_branching H B T he hed hrho
      hHbranch hTsub A (lt_of_not_ge hAlow)

/-- The high-degree step of the pruning: from high-degree sets `B` at stage `e`, each in at
least `N ≤ rho ^ e` edges, there is a `d`-uniform subfamily of `H` with branching factor
`2 ^ (d - 1) * rho` and at least `N |B| / 2 ^ d` edges. -/
lemma uniformSlice_exists_extension_union
    {n d e N : ℕ} {rho : ℝ}
    (H B : Finset (Finset (Fin n)))
    (he : 0 < e) (hed : e ≤ d) (hrho : 0 ≤ rho)
    (hD : uniformSliceDUniform (d := d) H)
    (hBuniform : uniformSliceDUniform (d := d - e) B)
    (hHbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho)
    (hBbranch :
      uniformSliceBranchingFactor (d := d - e) B rho)
    (hN : ∀ I ∈ B,
      N ≤ (H.filter (fun J => I ⊆ J)).card)
    (hNreal : (N : ℝ) ≤ rho ^ e) :
    ∃ H₀ : Finset (Finset (Fin n)),
      H₀ ⊆ H ∧
      uniformSliceDUniform (d := d) H₀ ∧
      uniformSliceBranchingFactor (d := d) H₀
        ((2 : ℝ) ^ (d - 1) * rho) ∧
      N * B.card ≤ 2 ^ d * H₀.card := by
  rcases uniformSlice_exists_extension_choice H B hN with
    ⟨T, hTsub, hTcard, hText⟩
  have hTcardReal : ∀ I ∈ B, ((T I).card : ℝ) ≤ rho ^ e := by
    intro I hIB
    rw [hTcard I hIB]
    exact hNreal
  have hH₀sub : B.biUnion T ⊆ H := by
    intro J hJ
    rcases Finset.mem_biUnion.mp hJ with ⟨I, hIB, hIJ⟩
    exact hTsub I hIB hIJ
  have hD₀ : uniformSliceDUniform (d := d) (B.biUnion T) := by
    intro J hJ
    exact hD J (hH₀sub hJ)
  have hbranch₀ := uniformSlice_extension_union_branching H B T he hed hrho
    hD hBuniform hHbranch hBbranch hTsub hTcardReal hText
  have hcard₀ := uniformSlice_extension_union_card_ge H B T hD hTsub
    (fun I hIB => hTcard I hIB) hText
  exact ⟨B.biUnion T, hH₀sub, hD₀, hbranch₀, hcard₀⟩

/-- The number of `k`-slice points containing a fixed set `A` with `|A| ≤ k`. -/
lemma uniformSlice_containing_card {n k : ℕ} (A : Finset (Fin n))
    (hA : A.card ≤ k) :
    Fintype.card {S : uniformSlice n k // A ⊆ S.1} =
      Nat.choose (n - A.card) (k - A.card) := by
  let raw : Type := ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    (fun S => A ⊆ S)
  let : Fintype raw :=
    Fintype.subtype (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S => A ⊆ S)) (fun x => by simp)
  let e : {S : uniformSlice n k // A ⊆ S.1} ≃ raw :=
    { toFun := fun S => ⟨S.1, Finset.mem_filter.mpr
          ⟨S.1.2, S.2⟩⟩
      invFun := fun S =>
        ⟨⟨S.1, (Finset.mem_filter.mp S.2).1⟩,
          (Finset.mem_filter.mp S.2).2⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  simpa using
    (Finset.card_filter_powersetCard_subset (s := A)
      (t := (Finset.univ : Finset (Fin n))) k (Finset.subset_univ A) hA)

/-- The slice points containing both `A` and `B` are those containing `A ∪ B`. -/
lemma uniformSlice_joint_containing_card {n k : ℕ}
    (A B : Finset (Fin n)) (hAB : (A ∪ B).card ≤ k) :
    Fintype.card {S : uniformSlice n k // A ⊆ S.1 ∧ B ⊆ S.1} =
      Nat.choose (n - (A ∪ B).card) (k - (A ∪ B).card) := by
  simpa only [Finset.union_subset_iff] using
    uniformSlice_containing_card (A ∪ B) hAB

/-- The probability that a uniform `k`-slice point contains a fixed set `A` with
`|A| ≤ k`. -/
lemma uniformSlice_eventProb_contains {n k : ℕ} (A : Finset (Fin n))
    (hA : A.card ≤ k) :
    Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1) =
      (Nat.choose (n - A.card) (k - A.card) : ℝ) /
        Nat.choose n k := by
  rw [Probability.eventProb_eq_filter_card_div, ← Fintype.card_subtype,
    uniformSlice_containing_card A hA]
  simp [uniformSlice]

/-- A uniform `k`-slice point contains a fixed singleton with probability `k / n`. -/
lemma uniformSlice_eventProb_contains_one {n k : ℕ}
    (A : Finset (Fin n)) (hA : A.card = 1) (hkpos : 0 < k) (hkn : k ≤ n) :
    Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1) =
      (k : ℝ) / n := by
  have hA_le : A.card ≤ k := by omega
  rw [uniformSlice_eventProb_contains A hA_le]
  have hprod := ForMathlib.slice_prob_eq_prod (n := n) (r := k) (J := 1)
    (by omega : 1 ≤ k) hkn
  simpa [hA] using hprod

/-- A uniform `k`-slice point contains a fixed `d`-set with probability at least
`((k / n) / d) ^ d`. -/
lemma uniformSlice_eventProb_contains_ge_pow_div {n k d : ℕ}
    (A : Finset (Fin n)) (hA : A.card = d)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n) :
    (((k : ℝ) / n) / d) ^ d ≤
      Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1) := by
  have hAle : A.card ≤ k := hA.le.trans hdk
  rw [uniformSlice_eventProb_contains A hAle]
  have hprod := ForMathlib.slice_prob_eq_prod (n := n) (r := k) (J := d)
    hdk hkn
  rw [hA]
  rw [hprod]
  have hprodineq :
      (∏ i ∈ Finset.range d, (((k : ℝ) / n) / d)) ≤
        ∏ i ∈ Finset.range d, ((k - i : ℕ) : ℝ) / (n - i) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have hin : i < n := lt_of_lt_of_le hid (hdk.trans hkn)
      have hik : i ≤ k := (Nat.le_of_lt hid).trans hdk
      have hidcast' : (i : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast (show i + 1 ≤ d by omega)
      have hdc : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hnc : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le hdpos (hdk.trans hkn))
      have hnicR : (0 : ℝ) < (n : ℝ) - i := by
        rw [← Nat.cast_sub (Nat.le_of_lt hin)]
        exact_mod_cast (Nat.sub_pos_of_lt hin)
      have hni_le : (n : ℝ) - i ≤ n := by
        rw [← Nat.cast_sub (Nat.le_of_lt hin)]
        exact_mod_cast (Nat.sub_le _ _)
      have hikcast : (0 : ℝ) ≤ (k - i : ℕ) := by positivity
      have hki : (k : ℝ) - i ≤ (k - i : ℕ) := by
        rw [Nat.cast_sub hik]
      have hprod_lower :
          (k : ℝ) ≤ (d : ℝ) * (k - i : ℕ) := by
        have hstep :
            (d : ℝ) * ((k : ℝ) - i) ≤
              (d : ℝ) * (k - i : ℕ) :=
          mul_le_mul_of_nonneg_left hki (by positivity)
        have hbase :
            (k : ℝ) ≤ (d : ℝ) * ((k : ℝ) - i) := by
          have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
          have hkd : 0 ≤ (k : ℝ) - d := by
            exact_mod_cast (Nat.zero_le (k - d))
          have hnonneg : 0 ≤ ((d : ℝ) - 1) * ((k : ℝ) - d) :=
            mul_nonneg hd1 hkd
          have hlast : 0 ≤ (d : ℝ) - 1 - i := by linarith
          have hidentity :
              (d : ℝ) * ((k : ℝ) - i) =
                (k : ℝ) + ((d : ℝ) - 1) * ((k : ℝ) - d) +
                  (d : ℝ) * ((d : ℝ) - 1 - i) := by ring
          have hterm : 0 ≤ (d : ℝ) * ((d : ℝ) - 1 - i) :=
            mul_nonneg (le_of_lt hdc) hlast
          rw [hidentity]
          linarith
        exact hbase.trans hstep
      have hfirst :
          (((k : ℝ) / n) / d) ≤ ((k - i : ℕ) : ℝ) / n := by
        have hkdiv : (k : ℝ) / d ≤ (k - i : ℕ) := by
          apply (div_le_iff₀ hdc).2
          nlinarith [hprod_lower]
        have hkdivn :
            ((k : ℝ) / d) / n ≤ ((k - i : ℕ) : ℝ) / n :=
          (div_le_div_iff_of_pos_right hnc).2 hkdiv
        calc
          (((k : ℝ) / n) / d) = ((k : ℝ) / d) / n := by ring
          _ ≤ ((k - i : ℕ) : ℝ) / n := hkdivn
      exact hfirst.trans
        (div_le_div_of_nonneg_left hikcast hnicR hni_le)
  calc
    (((k : ℝ) / n) / d) ^ d =
        ∏ i ∈ Finset.range d, (((k : ℝ) / n) / d) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range d, ((k - i : ℕ) : ℝ) / (n - i) := hprodineq

/-- Conditioning on a fixed set: `Pr[A ⊆ S ∧ E] = Pr[A ⊆ S] · Pr[E | A ⊆ S]`. -/
lemma uniformSlice_eventProb_contains_and_eq_mul {n k : ℕ}
    (A : Finset (Fin n)) (hA : A.card ≤ k) (hkn : k ≤ n)
    (E : uniformSlice n k → Prop) :
    Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1 ∧ E S) =
      Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1) *
        Probability.eventProb (fun S : {S : uniformSlice n k // A ⊆ S.1} =>
          E S.1) := by
  classical
  have hAcard :
      Fintype.card {S : uniformSlice n k // A ⊆ S.1} =
        Nat.choose (n - A.card) (k - A.card) :=
    uniformSlice_containing_card A hA
  have hres : k - A.card ≤ n - A.card := by omega
  have hpos : 0 < Fintype.card {S : uniformSlice n k // A ⊆ S.1} := by
    rw [hAcard]
    exact Nat.choose_pos hres
  let : Nonempty {S : uniformSlice n k // A ⊆ S.1} :=
    Fintype.card_pos_iff.mp hpos
  let : Nonempty (uniformSlice n k) := by
    rcases (inferInstance :
        Nonempty {S : uniformSlice n k // A ⊆ S.1}) with ⟨S⟩
    exact ⟨S.1⟩
  let e : {S : uniformSlice n k // A ⊆ S.1 ∧ E S} ≃
      {S : {S : uniformSlice n k // A ⊆ S.1} // E S.1} :=
    { toFun := fun S => ⟨⟨S.1, S.2.1⟩, S.2.2⟩
      invFun := fun S => ⟨S.1.1, ⟨S.1.2, S.2⟩⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  rw [Probability.eventProb_eq_filter_card_div,
    Probability.eventProb_eq_filter_card_div,
    Probability.eventProb_eq_filter_card_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
  rw [Fintype.card_congr e]
  have hΩ : (Fintype.card {S : uniformSlice n k // A ⊆ S.1} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card {S : uniformSlice n k // A ⊆ S.1} ≠ 0)
  have hS : (Fintype.card (uniformSlice n k) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (uniformSlice n k) ≠ 0)
  field_simp

/-- Conditional uniform-slice incidence loses at most one factor `k / n` for
each new coordinate. -/
lemma uniformSlice_joint_contains_le_pow {n k : ℕ} (A B : Finset (Fin n))
    (hA : A.card ≤ k) (hUnion : (A ∪ B).card ≤ k)
    (hkn : k ≤ n) (hk : 0 < k) :
    Probability.eventProb (fun S : uniformSlice n k =>
        A ⊆ S.1 ∧ B ⊆ S.1) ≤
      ((k : ℝ) / n) ^ (B \ A).card *
        Probability.eventProb (fun S : uniformSlice n k => A ⊆ S.1) := by
  classical
  have hnpos : 0 < n := lt_of_lt_of_le hk hkn
  have hAn : A.card ≤ n := le_trans hA hkn
  have hcard : (A ∪ B).card - A.card = (B \ A).card := by
    rw [Finset.card_union, Finset.card_sdiff]
    rw [Nat.sub_sub]
    omega
  have hAunion : A.card ≤ (A ∪ B).card :=
    Finset.card_le_card (Finset.subset_union_left)
  have hjoint :
      Probability.eventProb (fun S : uniformSlice n k =>
          A ⊆ S.1 ∧ B ⊆ S.1) =
        Probability.eventProb (fun S : uniformSlice n k => (A ∪ B) ⊆ S.1) := by
    congr 1
    funext S
    simp only [Finset.union_subset_iff]
  rw [hjoint, uniformSlice_eventProb_contains (A ∪ B) hUnion,
    uniformSlice_eventProb_contains A hA]
  have hresJ : (B \ A).card ≤ k - A.card := by omega
  have hresR : k - A.card ≤ n - A.card := by omega
  have hprod := ForMathlib.slice_prob_eq_prod hresJ hresR
  have hnum : n - (A ∪ B).card = (n - A.card) - (B \ A).card := by
    omega
  have hden : k - (A ∪ B).card = (k - A.card) - (B \ A).card := by
    omega
  have hratio :
      (Nat.choose (n - (A ∪ B).card) (k - (A ∪ B).card) : ℝ) /
          Nat.choose (n - A.card) (k - A.card) ≤
        ((k : ℝ) / n) ^ (B \ A).card := by
    rw [hnum, hden, hprod]
    have hfactor : ∀ i ∈ Finset.range (B \ A).card,
        0 ≤ ((k - A.card - i : ℕ) : ℝ) /
            (((n - A.card : ℕ) : ℝ) - i) ∧
          ((k - A.card - i : ℕ) : ℝ) /
            (((n - A.card : ℕ) : ℝ) - i) ≤ (k : ℝ) / n := by
      intro i hi
      have hiq : i < (B \ A).card := Finset.mem_range.mp hi
      have hikA : i ≤ k - A.card := by omega
      have hinA : i ≤ n - A.card := by omega
      have hnumcast :
          ((k - A.card - i : ℕ) : ℝ) = (k : ℝ) - A.card - i := by
        rw [Nat.cast_sub hikA, Nat.cast_sub hA]
      have hdenpos : 0 < ((n - A.card : ℕ) : ℝ) - i := by
        have hdenposN : 0 < n - A.card - i := by omega
        have hdenposR : 0 < ((n - A.card - i : ℕ) : ℝ) := by
          exact_mod_cast hdenposN
        rw [Nat.cast_sub hinA] at hdenposR
        exact hdenposR
      have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hnum_nonneg : 0 ≤ ((k - A.card - i : ℕ) : ℝ) := by
        positivity
      rw [hnumcast] at hnum_nonneg
      rw [Nat.cast_sub hAn] at hdenpos
      rw [hnumcast, Nat.cast_sub hAn]
      constructor
      · exact div_nonneg hnum_nonneg (le_of_lt hdenpos)
      · rw [div_le_iff₀ hdenpos]
        field_simp [ne_of_gt hnposR]
        have hkey : 0 ≤ ((n : ℝ) - k) * (A.card + i) := by
          positivity
        nlinarith
    calc
      ∏ i ∈ Finset.range (B \ A).card,
          ((k - A.card - i : ℕ) : ℝ) /
            (((n - A.card : ℕ) : ℝ) - i) ≤
        ∏ i ∈ Finset.range (B \ A).card, (k : ℝ) / n := by
          exact Finset.prod_le_prod₀
            (fun i hi => (hfactor i hi).1)
            (fun i hi => (hfactor i hi).2)
      _ = ((k : ℝ) / n) ^ (B \ A).card := by
        simp
        rw [div_pow]
  have hdenres : (0 : ℝ) <
      Nat.choose (n - A.card) (k - A.card) := by
    exact_mod_cast Nat.choose_pos hresR
  have hratio' :
      (Nat.choose (n - (A ∪ B).card) (k - (A ∪ B).card) : ℝ) ≤
        ((k : ℝ) / n) ^ (B \ A).card *
          (Nat.choose (n - A.card) (k - A.card) : ℝ) := by
    exact (div_le_iff₀ hdenres).mp hratio
  have hdenom : (0 : ℝ) < Nat.choose n k := by
    exact_mod_cast Nat.choose_pos hkn
  calc
    (Nat.choose (n - (A ∪ B).card) (k - (A ∪ B).card) : ℝ) /
        Nat.choose n k ≤
      (((k : ℝ) / n) ^ (B \ A).card *
        (Nat.choose (n - A.card) (k - A.card) : ℝ)) /
          Nat.choose n k := by
            exact div_le_div_of_nonneg_right hratio' (le_of_lt hdenom)
    _ = ((k : ℝ) / n) ^ (B \ A).card *
        ((Nat.choose (n - A.card) (k - A.card) : ℝ) /
          Nat.choose n k) := by ring

/-- Exact-intersection edges inject into the edges containing the intersection. -/
lemma uniformSlice_exactIntersection_card_le {n : ℕ}
    (H : Finset (Finset (Fin n))) (I : Finset (Fin n)) (K : I.powerset) :
    Fintype.card {J : H // J.1 ≠ I ∧ I ∩ J.1 = K.1} ≤
      (H.filter (fun J => K.1 ⊆ J)).card := by
  let JType : Type := {J : H // J.1 ≠ I ∧ I ∩ J.1 = K.1}
  let KType : Type := {J : H // K.1 ⊆ J.1}
  let f : JType → KType := fun J =>
    ⟨J.1, by
      intro x hx
      have hx' : x ∈ I ∩ J.1 := by
        rw [J.2.2]
        exact hx
      exact (Finset.mem_inter.mp hx').2⟩
  have hinj : Function.Injective f := by
    intro J₁ J₂ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : KType => x.1.1) h
  have hcard : Fintype.card JType ≤ Fintype.card KType :=
    Fintype.card_le_of_injective f hinj
  have hKcard : Fintype.card KType =
      (H.filter (fun J => K.1 ⊆ J)).card := by
    let raw : Type := H.filter (fun J => K.1 ⊆ J)
    let : Fintype raw :=
      Fintype.subtype (H.filter (fun J => K.1 ⊆ J)) (fun x => by simp)
    let e : KType ≃ raw :=
      { toFun := fun J => ⟨J.1.1, Finset.mem_filter.mpr
            ⟨J.1.2, J.2⟩⟩
        invFun := fun J => ⟨⟨J.1, (Finset.mem_filter.mp J.2).1⟩,
            (Finset.mem_filter.mp J.2).2⟩
        left_inv := by intro J; rfl
        right_inv := by intro J; rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  simpa [JType, KType] using hcard.trans_eq hKcard

/-- DFH25 Lemma 7.5: if the `d`-uniform `H` has branching factor `c / (k / n)` and `I ∈ H`,
then `Pr[I ⊆ S and some other edge J ⊆ S] ≤ 2 ^ d c · Pr[I ⊆ S]`. -/
lemma uniformSlice_competingEdge_prob_le {n k d : ℕ} {c : ℝ}
    (H : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (hD : uniformSliceDUniform (d := d) H) (hI : I ∈ H)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hbranch : uniformSliceBranchingFactor (d := d) H
      (c / ((k : ℝ) / n))) :
    Probability.eventProb (fun S : uniformSlice n k =>
        I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) ≤
      (2 : ℝ) ^ d * c *
        Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) := by
  classical
  have hId : I.card = d := hD I hI
  have hIle : I.card ≤ k := hId.le.trans hdk
  have hkpos : 0 < k := lt_of_lt_of_le hdpos hdk
  have hnpos : 0 < n := lt_of_lt_of_le hkpos hkn
  let p : ℝ := (k : ℝ) / n
  have hp : 0 < p := by
    dsimp [p]
    positivity
  let JType (K : I.powerset) : Type :=
    {J : H // J.1 ≠ I ∧ I ∩ J.1 = K.1}
  have hKbound : ∀ K : I.powerset,
      Probability.eventProb (fun S : uniformSlice n k =>
          ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) ≤
        c * Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) := by
    intro K
    let base : ℝ :=
      Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1)
    have hKsubI : K.1 ⊆ I := Finset.mem_powerset.mp K.2
    have hKle : K.1.card ≤ d :=
      (Finset.card_le_card hKsubI).trans_eq hId
    have hbranchK :
        ((H.filter (fun J => K.1 ⊆ J)).card : ℝ) ≤
          (c / p) ^ (d - K.1.card) := by
      simpa [p] using hbranch K.1 hKle
    by_cases hKI : K.1 = I
    · have hfalse : ∀ S : uniformSlice n k,
          ¬ (∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) := by
        intro S hS
        rcases hS with ⟨J, hIS, hJS⟩
        have hEq : I ∩ J.1.1 = I := J.2.2.trans hKI
        have hIsubJ : I ⊆ J.1.1 := by
          simpa only [hEq] using (Finset.inter_subset_right :
            I ∩ J.1.1 ⊆ J.1.1)
        have hJd : J.1.1.card = d := hD J.1.1 J.1.2
        have hIJ : I = J.1.1 :=
          Finset.eq_of_subset_of_card_le hIsubJ (by simp [hId, hJd])
        exact J.2.1 hIJ.symm
      have hle :
          Probability.eventProb (fun S : uniformSlice n k =>
              ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) ≤
            Probability.eventProb (fun _ : uniformSlice n k => False) :=
        Probability.eventProb_mono hfalse
      have hzero :
          Probability.eventProb (fun S : uniformSlice n k =>
              ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) = 0 := by
        apply le_antisymm
        · simpa using hle
        · exact Probability.eventProb_nonneg _
      rw [hzero]
      exact mul_nonneg hc0 (Probability.eventProb_nonneg _)
    · have hKlt : K.1.card < d := by
        have hKsubI' : K.1 ⊂ I := by
          apply Finset.ssubset_iff_subset_ne.mpr
          exact ⟨hKsubI, hKI⟩
        simpa [hId] using Finset.card_lt_card hKsubI'
      have hinner := Probability.eventProb_exists_le_sum
        (fun J : JType K => fun S : uniformSlice n k =>
          I ⊆ S.1 ∧ J.1.1 ⊆ S.1)
      have hEach : ∀ J : JType K,
          Probability.eventProb (fun S : uniformSlice n k =>
              I ⊆ S.1 ∧ J.1.1 ⊆ S.1) ≤
            p ^ (d - K.1.card) * base := by
        intro J
        have hJd : J.1.1.card = d := hD J.1.1 J.1.2
        have hExp : (J.1.1 \ I).card = d - K.1.card := by
          rw [Finset.card_sdiff, hJd, J.2.2]
        by_cases hUnion : (I ∪ J.1.1).card ≤ k
        · have hjoint := uniformSlice_joint_contains_le_pow I J.1.1
            hIle hUnion hkn hkpos
          rw [hExp] at hjoint
          simpa [p, base] using hjoint
        · have hfalse : ∀ S : uniformSlice n k,
              ¬ (I ⊆ S.1 ∧ J.1.1 ⊆ S.1) := by
            intro S hS
            apply hUnion
            exact (Finset.card_le_card
              (Finset.union_subset hS.1 hS.2)).trans_eq
              (Finset.mem_powersetCard.mp S.2).2
          have hle :
              Probability.eventProb (fun S : uniformSlice n k =>
                  I ⊆ S.1 ∧ J.1.1 ⊆ S.1) ≤
                Probability.eventProb (fun _ : uniformSlice n k => False) :=
            Probability.eventProb_mono hfalse
          have hzero :
              Probability.eventProb (fun S : uniformSlice n k =>
                  I ⊆ S.1 ∧ J.1.1 ⊆ S.1) = 0 := by
            apply le_antisymm
            · simpa using hle
            · exact Probability.eventProb_nonneg _
          rw [hzero]
          exact mul_nonneg
            (pow_nonneg (le_of_lt hp) _) (Probability.eventProb_nonneg _)
      have hfactor_nonneg :
          0 ≤ p ^ (d - K.1.card) * base :=
        mul_nonneg (pow_nonneg (le_of_lt hp) _)
          (Probability.eventProb_nonneg _)
      have hsum_le :
          (∑ J : JType K,
            Probability.eventProb (fun S : uniformSlice n k =>
              I ⊆ S.1 ∧ J.1.1 ⊆ S.1)) ≤
            ∑ J : JType K, p ^ (d - K.1.card) * base := by
        exact Finset.sum_le_sum fun J _ => hEach J
      have hcard_le :
          (Fintype.card (JType K) : ℝ) ≤
            (H.filter (fun J => K.1 ⊆ J)).card := by
        exact_mod_cast uniformSlice_exactIntersection_card_le H I K
      have hcount_le :
          (Fintype.card (JType K) : ℝ) *
              (p ^ (d - K.1.card) * base) ≤
            (c / p) ^ (d - K.1.card) *
              (p ^ (d - K.1.card) * base) := by
        calc
          (Fintype.card (JType K) : ℝ) *
                (p ^ (d - K.1.card) * base) ≤
              ((H.filter (fun J => K.1 ⊆ J)).card : ℝ) *
                (p ^ (d - K.1.card) * base) :=
            mul_le_mul_of_nonneg_right hcard_le hfactor_nonneg
          _ ≤ (c / p) ^ (d - K.1.card) *
                (p ^ (d - K.1.card) * base) :=
            mul_le_mul_of_nonneg_right hbranchK hfactor_nonneg
      have hcancel :
          (c / p) ^ (d - K.1.card) * p ^ (d - K.1.card) =
            c ^ (d - K.1.card) := by
        rw [div_pow]
        field_simp [ne_of_gt hp]
      have hcpow : c ^ (d - K.1.card) ≤ c := by
        have hqpos : 0 < d - K.1.card := by omega
        obtain ⟨q, hq⟩ :=
          Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
        rw [hq]
        calc
          c ^ (q + 1) = c ^ q * c := by rw [pow_succ]
          _ ≤ 1 * c := by
            exact mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) hc0
          _ = c := one_mul c
      calc
        Probability.eventProb (fun S : uniformSlice n k =>
            ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) ≤
          ∑ J : JType K, Probability.eventProb (fun S : uniformSlice n k =>
            I ⊆ S.1 ∧ J.1.1 ⊆ S.1) := hinner
        _ ≤ ∑ J : JType K, p ^ (d - K.1.card) * base := hsum_le
        _ = (Fintype.card (JType K) : ℝ) *
            (p ^ (d - K.1.card) * base) := by
              simp [nsmul_eq_mul]
        _ ≤ (c / p) ^ (d - K.1.card) *
            (p ^ (d - K.1.card) * base) := hcount_le
        _ = c ^ (d - K.1.card) * base := by
          rw [← mul_assoc, hcancel]
        _ ≤ c * base :=
          mul_le_mul_of_nonneg_right hcpow (Probability.eventProb_nonneg _)
  let KType : Type := I.powerset
  have hsubset : ∀ S : uniformSlice n k,
      (I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) →
        ∃ K : KType, ∃ J : JType K,
          I ⊆ S.1 ∧ J.1.1 ⊆ S.1 := by
    intro S hS
    rcases hS.2 with ⟨J, hJ, hJne, hJS⟩
    let K : KType := ⟨I ∩ J, Finset.mem_powerset.mpr Finset.inter_subset_left⟩
    refine ⟨K, ⟨⟨J, hJ⟩, ?_⟩, hS.1, hJS⟩
    exact ⟨hJne, rfl⟩
  have houter := Probability.eventProb_exists_le_sum
    (fun K : KType => fun S : uniformSlice n k =>
      ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1)
  calc
    Probability.eventProb (fun S : uniformSlice n k =>
        I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) ≤
      Probability.eventProb (fun S : uniformSlice n k =>
        ∃ K : KType, ∃ J : JType K,
          I ⊆ S.1 ∧ J.1.1 ⊆ S.1) :=
      Probability.eventProb_mono hsubset
    _ ≤ ∑ K : KType, Probability.eventProb (fun S : uniformSlice n k =>
        ∃ J : JType K, I ⊆ S.1 ∧ J.1.1 ⊆ S.1) := houter
    _ ≤ ∑ K : KType, c * Probability.eventProb
        (fun S : uniformSlice n k => I ⊆ S.1) := by
      exact Finset.sum_le_sum fun K _ => hKbound K
    _ = (2 : ℝ) ^ d * c *
        Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) := by
      simp [KType, Finset.card_powerset, hId, nsmul_eq_mul]
      ring

/-- DFH25 Corollary 7.6: under the hypotheses of `uniformSlice_competingEdge_prob_le`, `I` is
the unique hit of `S` with probability at least `(1 - 2 ^ d c) · Pr[I ⊆ S]`. -/
lemma uniformSlice_uniqueHit_prob_ge {n k d : ℕ} {c : ℝ}
    (H : Finset (Finset (Fin n))) (I : Finset (Fin n))
    (hD : uniformSliceDUniform (d := d) H) (hI : I ∈ H)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hbranch : uniformSliceBranchingFactor (d := d) H
      (c / ((k : ℝ) / n))) :
    Probability.eventProb (fun S : uniformSlice n k =>
        uniformSliceUniqueHit H I S) ≥
      (1 - (2 : ℝ) ^ d * c) *
        Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) := by
  have hpartition : ∀ S : uniformSlice n k,
      (I ⊆ S.1) →
        uniformSliceUniqueHit H I S ∨
          (I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) := by
    intro S hIS
    by_cases hUnique : ∀ J ∈ H, J ⊆ S.1 → J = I
    · exact Or.inl ⟨hIS, hUnique⟩
    · right
      refine ⟨hIS, ?_⟩
      by_contra hNoCompetitor
      apply hUnique
      intro J hJ hJS
      by_contra hJI
      exact hNoCompetitor ⟨J, hJ, hJI, hJS⟩
  have hbase_le :
      Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceUniqueHit H I S) +
          Probability.eventProb (fun S : uniformSlice n k =>
            I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) := by
    calc
      Probability.eventProb (fun S : uniformSlice n k => I ⊆ S.1) ≤
          Probability.eventProb (fun S : uniformSlice n k =>
            uniformSliceUniqueHit H I S ∨
              (I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1)) :=
        Probability.eventProb_mono hpartition
      _ ≤ Probability.eventProb (fun S : uniformSlice n k =>
            uniformSliceUniqueHit H I S) +
          Probability.eventProb (fun S : uniformSlice n k =>
            I ⊆ S.1 ∧ ∃ J ∈ H, J ≠ I ∧ J ⊆ S.1) :=
        Probability.eventProb_or_le _ _
  have hcompetitor := uniformSlice_competingEdge_prob_le H I hD hI
    hdpos hdk hkn hc0 hc1 hbranch
  linarith

/-- Lower bound on the hit probability of a hypergraph with bounded branching factor:
`(1 - 2 ^ d c) ∑_{I ∈ H} Pr[I ⊆ S] ≤ Pr[S hits H]`, since unique hits of distinct edges are
disjoint events. -/
lemma uniformSlice_hit_prob_ge_of_branching {n k d : ℕ} {c : ℝ}
    (H : Finset (Finset (Fin n)))
    (hD : uniformSliceDUniform (d := d) H)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hbranch : uniformSliceBranchingFactor (d := d) H
      (c / ((k : ℝ) / n))) :
    (1 - (2 : ℝ) ^ d * c) *
        ∑ I : H, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) ≤
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) := by
  classical
  have hunique : ∀ I : H,
      (1 - (2 : ℝ) ^ d * c) *
          Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceUniqueHit H I.1 S) := by
    intro I
    exact uniformSlice_uniqueHit_prob_ge H I.1 hD I.2
      hdpos hdk hkn hc0 hc1 hbranch
  have hsumUnique :
      (∑ I : H, Probability.eventProb (fun S : uniformSlice n k =>
        uniformSliceUniqueHit H I.1 S)) ≤
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) := by
    have hpoint : ∀ S : uniformSlice n k,
        (∑ I : H, @ite ℝ (uniformSliceUniqueHit H I.1 S)
          (Classical.propDecidable _) 1 0) ≤
          @ite ℝ (uniformSliceHit H S) (Classical.propDecidable _) 1 0 := by
      intro S
      by_cases hex : ∃ I : H, uniformSliceUniqueHit H I.1 S
      · rcases hex with ⟨I, hI⟩
        have hsum' :
            (∑ J : H, @ite ℝ (uniformSliceUniqueHit H J.1 S)
              (Classical.propDecidable _) 1 0) =
              @ite ℝ (uniformSliceUniqueHit H I.1 S)
                (Classical.propDecidable _) 1 0 :=
          Fintype.sum_eq_single I (fun J hne => by
            by_cases hJ : uniformSliceUniqueHit H J.1 S
            · have hEq : J = I := by
                apply Subtype.ext
                exact hI.2 J.1 J.2 hJ.1
              exact False.elim (hne hEq)
            · exact ite_eq_right hJ)
        have hhit : uniformSliceHit H S :=
          ⟨I.1, I.2, hI.1⟩
        have hsum :
            (∑ J : H, @ite ℝ (uniformSliceUniqueHit H J.1 S)
              (Classical.propDecidable _) 1 0) = 1 := by
          rw [hsum', ite_eq_left hI]
        rw [hsum]
        simp [hhit]
      · have hzero :
            (∑ I : H, @ite ℝ (uniformSliceUniqueHit H I.1 S)
              (Classical.propDecidable _) 1 0) = 0 :=
          by
            apply Fintype.sum_eq_zero
            intro I
            by_cases hI : uniformSliceUniqueHit H I.1 S
            · exact False.elim (hex ⟨I, hI⟩)
            · exact ite_eq_right hI
        rw [hzero]
        by_cases hhit : uniformSliceHit H S <;> simp [hhit]
    unfold Probability.eventProb Probability.avg
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun S _ => by
        convert hpoint S using 1)
      (Nat.cast_nonneg _)
  calc
    (1 - (2 : ℝ) ^ d * c) *
          ∑ I : H, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) =
        ∑ I : H, (1 - (2 : ℝ) ^ d * c) *
          Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
            rw [Finset.mul_sum]
    _ ≤ ∑ I : H, Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceUniqueHit H I.1 S) :=
      Finset.sum_le_sum fun I _ => hunique I
    _ ≤ Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) :=
      hsumUnique

lemma uniformSlice_extension_union_hit_ge
    {n k d e N : ℕ} {rho : ℝ}
    (B H₀ : Finset (Finset (Fin n)))
    (hrho : 0 ≤ rho) (he : 0 < e) (hed : e ≤ d)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hBuniform : uniformSliceDUniform (d := d - e) B)
    (hD₀ : uniformSliceDUniform (d := d) H₀)
    (hbranch₀ : uniformSliceBranchingFactor (d := d) H₀
      ((2 : ℝ) ^ (d - 1) * rho))
    (hcard : N * B.card ≤ 2 ^ d * H₀.card)
    (hNlower : rho ^ e / 2 ≤ (N : ℝ))
    (hcoeff : 0 ≤ 1 - (2 : ℝ) ^ d *
      (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) :
    ((1 - (2 : ℝ) ^ d *
        (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) *
        (rho * ((k : ℝ) / n)) ^ e /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) ≤
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
  classical
  let p : ℝ := (k : ℝ) / n
  let lambda : ℝ := (2 : ℝ) ^ (d - 1) * rho
  let q : ℝ := lambda * p
  let coeff : ℝ := 1 - (2 : ℝ) ^ d * q
  have hkpos : 0 < k := lt_of_lt_of_le hdpos hdk
  have hnpos : 0 < n := lt_of_lt_of_le hkpos hkn
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos (by exact_mod_cast hkpos) (by exact_mod_cast hnpos)
  have hq0 : 0 ≤ q := by
    dsimp [q, lambda]
    exact mul_nonneg (by positivity) (le_of_lt hp)
  have hcoeff_eq : coeff = 1 - (2 : ℝ) ^ d *
      (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n)) := by
    rfl
  have hcoeff' : 0 ≤ coeff := by
    rw [hcoeff_eq]
    exact hcoeff
  have hq1 : q ≤ 1 := by
    have hpowpos : 0 < (2 : ℝ) ^ d := by positivity
    have hpowone : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
      exact one_le_pow₀ (by norm_num)
    dsimp [coeff] at hcoeff'
    nlinarith [hq0, hpowpos, hpowone]
  have hbranch_q : uniformSliceBranchingFactor (d := d) H₀
      (q / p) := by
    have hqp : q / p = lambda := by
      dsimp [q]
      field_simp [ne_of_gt hp]
    rw [hqp]
    exact hbranch₀
  have hhit_lower := uniformSlice_hit_prob_ge_of_branching H₀ hD₀
    hdpos hdk hkn hq0 hq1 hbranch_q
  have hsum_lower :
      (H₀.card : ℝ) * (p / (d : ℝ)) ^ d ≤
        ∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
    calc
      (H₀.card : ℝ) * (p / (d : ℝ)) ^ d =
          ∑ I : H₀, (p / (d : ℝ)) ^ d := by simp
      _ ≤ ∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
        apply Finset.sum_le_sum
        intro I hI
        simpa [p] using
          uniformSlice_eventProb_contains_ge_pow_div I.1
            (hD₀ I.1 I.2) hdpos hdk hkn
  have hcoeff_sum : coeff *
      ((H₀.card : ℝ) * (p / (d : ℝ)) ^ d) ≤
        Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
    calc
      coeff * ((H₀.card : ℝ) * (p / (d : ℝ)) ^ d) ≤
          coeff * (∑ I : H₀, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1)) :=
        mul_le_mul_of_nonneg_left hsum_lower hcoeff'
      _ ≤ Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
        simpa [coeff, q] using hhit_lower
  have hcard_real : (N : ℝ) * (B.card : ℝ) ≤
      (2 : ℝ) ^ d * (H₀.card : ℝ) := by
    exact_mod_cast hcard
  have hcard_lower :
      ((rho ^ e / 2) * (B.card : ℝ)) / (2 : ℝ) ^ d ≤
        (H₀.card : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ d)).2
    calc
      (rho ^ e / 2) * (B.card : ℝ) ≤
          (N : ℝ) * (B.card : ℝ) := by
        exact mul_le_mul_of_nonneg_right hNlower (by positivity)
      _ ≤ (H₀.card : ℝ) * (2 : ℝ) ^ d := by
        simpa [mul_comm] using hcard_real
  have hscaled : coeff *
      ((((rho ^ e / 2) * (B.card : ℝ)) / (2 : ℝ) ^ d) *
        (p / (d : ℝ)) ^ d) ≤
      Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcard_lower (by positivity)) hcoeff').trans
      hcoeff_sum
  have hBhit_upper :
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) ≤
        (B.card : ℝ) * p ^ (d - e) := by
    have hHitSum :
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) ≤
          ∑ I : B, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
      calc
        Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit B S) ≤
            Probability.eventProb (fun S : uniformSlice n k =>
              ∃ I : B, I.1 ⊆ S.1) := by
          apply Probability.eventProb_mono
          intro S hS
          rcases hS with ⟨I, hIB, hIS⟩
          exact ⟨⟨I, hIB⟩, hIS⟩
        _ ≤ ∑ I : B, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) :=
          Probability.eventProb_exists_le_sum
            (fun I : B => fun S : uniformSlice n k => I.1 ⊆ S.1)
    have hchoose : (Nat.choose n k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hkn))
    have hempty : Probability.eventProb
        (fun S : uniformSlice n k => (∅ : Finset (Fin n)) ⊆ S.1) = 1 := by
      rw [uniformSlice_eventProb_contains ∅ (by simp)]
      simp [hchoose]
    have hemptyTrue : Probability.eventProb
        (fun _ : uniformSlice n k => True) = 1 := by
      simpa only [Finset.empty_subset] using hempty
    calc
      Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit B S) ≤
          ∑ I : B, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) := hHitSum
      _ ≤ ∑ I : B, p ^ (d - e) := by
        apply Finset.sum_le_sum
        intro I hI
        have hIcard : I.1.card = d - e := hBuniform I.1 I.2
        have hIle : I.1.card ≤ k := by omega
        have hjoint := uniformSlice_joint_contains_le_pow
          (n := n) (k := k) (∅ : Finset (Fin n)) I.1
          (by simp) (by simpa using hIle) hkn hkpos
        simpa [p, hIcard, hemptyTrue] using hjoint
      _ = (B.card : ℝ) * p ^ (d - e) := by simp
  have hCnonneg : 0 ≤ coeff * (rho * p) ^ e /
      ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) := by
    apply div_nonneg
    · exact mul_nonneg hcoeff' (by positivity)
    · positivity
  have hkey : (rho * p) ^ e * p ^ (d - e) =
      rho ^ e * p ^ d := by
    rw [mul_pow]
    calc
      rho ^ e * p ^ e * p ^ (d - e) =
          rho ^ e * (p ^ e * p ^ (d - e)) := by ring
      _ = rho ^ e * p ^ (e + (d - e)) := by rw [← pow_add]
      _ = rho ^ e * p ^ d := by
        rw [show e + (d - e) = d by omega]
  have hidentity :
      (coeff * (rho * p) ^ e /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
          ((B.card : ℝ) * p ^ (d - e)) =
        coeff * ((((rho ^ e / 2) * (B.card : ℝ)) /
          (2 : ℝ) ^ d) * (p / (d : ℝ)) ^ d) := by
    have hpd : (p / (d : ℝ)) ^ d = p ^ d / (d : ℝ) ^ d := by
      exact div_pow p (d : ℝ) d
    calc
      (coeff * (rho * p) ^ e /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
          ((B.card : ℝ) * p ^ (d - e)) =
          coeff * ((rho * p) ^ e * p ^ (d - e)) *
            (B.card : ℝ) /
              ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) := by ring
      _ = coeff * (rho ^ e * p ^ d) * (B.card : ℝ) /
            ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) := by rw [hkey]
      _ = coeff * ((((rho ^ e / 2) * (B.card : ℝ)) /
            (2 : ℝ) ^ d) * (p / (d : ℝ)) ^ d) := by
        rw [hpd]
        rw [show (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ d * 2 by
          rw [pow_succ]]
        ring
  calc
    (coeff * (rho * p) ^ e /
        ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) ≤
      (coeff * (rho * p) ^ e /
        ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
        ((B.card : ℝ) * p ^ (d - e)) :=
      mul_le_mul_of_nonneg_left hBhit_upper hCnonneg
    _ = coeff * ((((rho ^ e / 2) * (B.card : ℝ)) /
          (2 : ℝ) ^ d) * (p / (d : ℝ)) ^ d) := hidentity
    _ ≤ Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H₀ S) := hscaled

lemma uniformSlice_high_degree_candidate
    {n k d e : ℕ} {rho : ℝ}
    (H B : Finset (Finset (Fin n)))
    (hrho1 : 1 ≤ rho) (he : 0 < e) (hed : e ≤ d)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hD : uniformSliceDUniform (d := d) H)
    (hBuniform : uniformSliceDUniform (d := d - e) B)
    (hHbranch :
      uniformSliceBoundedBranchingFactor (d := d) (e := e - 1) H rho)
    (hBbranch :
      uniformSliceBranchingFactor (d := d - e) B rho)
    (hBhigh : ∀ I ∈ B,
      rho ^ e ≤ ((H.filter (fun J => I ⊆ J)).card : ℝ))
    (hcoeff : 0 ≤ 1 - (2 : ℝ) ^ d *
      (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) :
    ∃ H₀ : Finset (Finset (Fin n)),
      H₀ ⊆ H ∧
      uniformSliceDUniform (d := d) H₀ ∧
      uniformSliceBranchingFactor (d := d) H₀
        ((2 : ℝ) ^ (d - 1) * rho) ∧
      ((1 - (2 : ℝ) ^ d *
          (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) *
          (rho * ((k : ℝ) / n)) ^ e /
            ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
          Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit B S) ≤
        Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
  have hrho : 0 ≤ rho := by linarith
  let N : ℕ := Nat.floor (rho ^ e)
  have hpow0 : 0 ≤ rho ^ e := pow_nonneg hrho e
  have hpow1 : (1 : ℝ) ≤ rho ^ e := one_le_pow₀ hrho1
  have hNreal : (N : ℝ) ≤ rho ^ e := by
    dsimp [N]
    exact Nat.floor_le hpow0
  have hNpos : 0 < N := by
    dsimp [N]
    exact Nat.floor_pos.mpr hpow1
  have hNone : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N from (Nat.succ_le_iff).2 hNpos)
  have hfloorlt : rho ^ e < (N : ℝ) + 1 := by
    dsimp [N]
    exact Nat.lt_floor_add_one _
  have hNlower : rho ^ e / 2 ≤ (N : ℝ) := by
    nlinarith [hfloorlt, hNone]
  have hN : ∀ I ∈ B,
      N ≤ (H.filter (fun J => I ⊆ J)).card := by
    intro I hIB
    have hNle : (N : ℝ) ≤
        ((H.filter (fun J => I ⊆ J)).card : ℝ) :=
      hNreal.trans (hBhigh I hIB)
    exact_mod_cast hNle
  rcases uniformSlice_exists_extension_union H B he hed hrho hD
      hBuniform hHbranch hBbranch hN hNreal with
    ⟨H₀, hH₀sub, hD₀, hbranch₀, hcard₀⟩
  have hhit := uniformSlice_extension_union_hit_ge B H₀ hrho he hed
    hdpos hdk hkn hBuniform hD₀ hbranch₀ hcard₀ hNlower hcoeff
  exact ⟨H₀, hH₀sub, hD₀, hbranch₀, hhit⟩

/-- DFH25 Lemma 7.2, induction step: combines the high-degree and residual cases of the
pruning. -/
lemma uniformSlice_pruning_induction_step
    {n k d : ℕ} {rho K L : ℝ}
    (H : Finset (Finset (Fin n)))
    (hrho1 : 1 ≤ rho) (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hD : uniformSliceDUniform (d := d) H)
    (hKpos : 0 < K) (hL0 : 0 ≤ L) (hLK : L ≤ K)
    (hcoeff : 0 ≤ 1 - (2 : ℝ) ^ d *
      (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n)))
    (hL : ∀ j : Fin d,
      L ≤ (1 - (2 : ℝ) ^ d *
        (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) *
        (rho * ((k : ℝ) / n)) ^ (j.val + 1) /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d))
    (hrec : ∀ j : Fin d,
      ∃ B : Finset (Finset (Fin n)),
        B ⊆ uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
          (uniformSlicePruningFamily (d := d) H rho j.val) rho ∧
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit
            (uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
              (uniformSlicePruningFamily (d := d) H rho j.val) rho) S) ≤
          K * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit B S) ∧
        uniformSliceDUniform (d := d - (j.val + 1)) B ∧
        uniformSliceBranchingFactor (d := d - (j.val + 1)) B rho) :
    ∃ H₀ : Finset (Finset (Fin n)),
      H₀ ⊆ H ∧
      uniformSliceDUniform (d := d) H₀ ∧
      uniformSliceBranchingFactor (d := d) H₀
        ((2 : ℝ) ^ (d - 1) * rho) ∧
      L / (((d + 1 : ℕ) : ℝ) * K) *
          Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
  classical
  rcases uniformSlice_exists_pruning_candidate (n := n) (k := k) (d := d)
      (hD := hD) rho with ⟨G, hGhit, hGcase⟩
  rcases hGcase with ⟨hGeq, hGsub, hGD⟩ | ⟨j, hGeq, hGjD⟩
  · subst G
    have hbranch_rho := uniformSlice_pruningFamily_branching H rho
      (by linarith [hrho1]) hD
    have hfactor : rho ≤ (2 : ℝ) ^ (d - 1) * rho := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) :=
        one_le_pow₀ (by norm_num)
      calc
        rho = 1 * rho := by ring
        _ ≤ (2 : ℝ) ^ (d - 1) * rho :=
          mul_le_mul_of_nonneg_right hpow (by linarith [hrho1])
    have hbranch_target : uniformSliceBranchingFactor (d := d)
        (uniformSlicePruningFamily (d := d) H rho d)
        ((2 : ℝ) ^ (d - 1) * rho) := by
      intro A hA
      calc
        ((uniformSlicePruningFamily (d := d) H rho d).filter
            (fun I => A ⊆ I)).card ≤
            rho ^ (d - A.card) := hbranch_rho A hA
        _ ≤ ((2 : ℝ) ^ (d - 1) * rho) ^ (d - A.card) := by
          gcongr
    have hDpos : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
    have hratio : L / (((d + 1 : ℕ) : ℝ) * K) ≤
        1 / ((d + 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ (mul_pos hDpos hKpos)).2
      calc
        L ≤ K := hLK
        _ = (1 / ((d + 1 : ℕ) : ℝ)) *
            (((d + 1 : ℕ) : ℝ) * K) := by field_simp
    have hscaled := mul_le_mul_of_nonneg_right hratio
      (Probability.eventProb_nonneg
        (fun S : uniformSlice n k => uniformSliceHit H S))
    refine ⟨uniformSlicePruningFamily (d := d) H rho d, hGsub,
      uniformSlice_pruningFamily_dUniform hD rho d, hbranch_target, ?_⟩
    calc
      L / (((d + 1 : ℕ) : ℝ) * K) *
          Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H S) ≤
          1 / ((d + 1 : ℕ) : ℝ) *
            Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) := hscaled
      _ = Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H S) /
              ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit
              (uniformSlicePruningFamily (d := d) H rho d) S) := hGhit
  · rcases hrec j with ⟨B, hBsub, hBhit, hBuniform, hBbranch⟩
    have hDprev : uniformSliceDUniform (d := d)
        (uniformSlicePruningFamily (d := d) H rho j.val) :=
      uniformSlice_pruningFamily_dUniform hD rho j.val
    have hHbranch : uniformSliceBoundedBranchingFactor (d := d)
        (e := j.val) (uniformSlicePruningFamily (d := d) H rho j.val) rho :=
      uniformSlice_pruningFamily_boundedBranching H rho
        (by linarith [hrho1]) hD j.val (by omega)
    have hBhigh : ∀ I ∈ B,
        rho ^ (j.val + 1) ≤
          (((uniformSlicePruningFamily (d := d) H rho j.val).filter
            (fun J => I ⊆ J)).card : ℝ) := by
      intro I hIB
      have hIG := hBsub hIB
      have hIG' := Finset.mem_filter.mp hIG
      exact hIG'.2.2
    rcases uniformSlice_high_degree_candidate
        (uniformSlicePruningFamily (d := d) H rho j.val) B hrho1
        (by omega) (by omega) hdpos hdk hkn hDprev hBuniform hHbranch hBbranch
        hBhigh hcoeff with
      ⟨H₀, hH₀sub, hD₀, hbranch₀, hH₀hit⟩
    have hchain : Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H S) /
          ((d + 1 : ℕ) : ℝ) ≤
        K * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit B S) := by
      rw [hGeq] at hGhit
      exact hGhit.trans hBhit
    have hLKscale : L / (((d + 1 : ℕ) : ℝ) * K) *
        Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        L * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit B S) := by
      calc
        L / (((d + 1 : ℕ) : ℝ) * K) *
            Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) =
            (L / K) *
              (Probability.eventProb
                (fun S : uniformSlice n k => uniformSliceHit H S) /
                ((d + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hKpos]
        _ ≤ (L / K) *
            (K * Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit B S)) :=
          mul_le_mul_of_nonneg_left hchain
            (div_nonneg hL0 (le_of_lt hKpos))
        _ = L * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit B S) := by
          field_simp [ne_of_gt hKpos]
    have hfactor_hit : L * Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit B S) ≤
        ((1 - (2 : ℝ) ^ d *
          (((2 : ℝ) ^ (d - 1) * rho) * ((k : ℝ) / n))) *
          (rho * ((k : ℝ) / n)) ^ (j.val + 1) /
            ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)) *
          Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit B S) :=
      mul_le_mul_of_nonneg_right (hL j)
        (Probability.eventProb_nonneg
          (fun S : uniformSlice n k => uniformSliceHit B S))
    exact ⟨H₀, hH₀sub.trans
        (uniformSlice_pruningFamily_subset H rho j.val), hD₀, hbranch₀,
      hLKscale.trans (hfactor_hit.trans hH₀hit)⟩

/-- DFH25 Lemma 7.2 for `1`-uniform hypergraphs: a subfamily `H₀ ⊆ H` with branching factor
`c / (k / n)` and hit probability at least `c / 6` times that of `H`. -/
lemma uniformSlice_pruning_one {n k : ℕ} {c : ℝ}
    (H : Finset (Finset (Fin n)))
    (hD : uniformSliceDUniform (d := 1) H)
    (hcpos : 0 < c) (hcmax : c ≤ 1 / 3)
    (hpk : (k : ℝ) / n ≤ c)
    (hkpos : 0 < k) (hkn : k ≤ n) :
    ∃ H₀ : Finset (Finset (Fin n)),
      H₀ ⊆ H ∧
      c / 6 * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) ∧
      uniformSliceDUniform (d := 1) H₀ ∧
      uniformSliceBranchingFactor (d := 1) H₀
        (c / ((k : ℝ) / n)) := by
  classical
  let p : ℝ := (k : ℝ) / n
  have hnpos : 0 < n := lt_of_lt_of_le hkpos hkn
  have hp0 : 0 < p := by
    dsimp [p]
    exact div_pos (by exact_mod_cast hkpos) (by exact_mod_cast hnpos)
  have hpc : p ≤ c := by
    simpa [p] using hpk
  have h1floor : (1 : ℝ) ≤ c / p := by
    apply (le_div_iff₀ hp0).2
    simpa using hpc
  have hfloorpos : 0 < Nat.floor (c / p) :=
    Nat.floor_pos.mpr h1floor
  have hfloorle : ((Nat.floor (c / p) : ℕ) : ℝ) ≤ c / p :=
    Nat.floor_le (by positivity)
  have hbranch_of_card :
      ∀ (G : Finset (Finset (Fin n))),
        uniformSliceDUniform (d := 1) G →
        ((G.card : ℝ) ≤ c / p) →
        uniformSliceBranchingFactor (d := 1) G (c / p) := by
    intro G hG hGcard A hA
    by_cases hA0 : A.card = 0
    · have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
      subst A
      simpa using hGcard
    · have hA1 : A.card = 1 := by omega
      have hfilter_subset :
          G.filter (fun I => A ⊆ I) ⊆ {A} := by
        intro I hI
        have hAI : A ⊆ I := (Finset.mem_filter.mp hI).2
        have hIcard : I.card = 1 :=
          hG I (Finset.mem_filter.mp hI).1
        have hEq : A = I :=
          Finset.eq_of_subset_of_card_le hAI (by
            simpa [hA1] using hIcard.le)
        exact Finset.mem_singleton.mpr hEq.symm
      have hfilter_card :
          (G.filter (fun I => A ⊆ I)).card ≤ 1 := by
        calc
          (G.filter (fun I => A ⊆ I)).card ≤
              ({A} : Finset (Finset (Fin n))).card :=
            Finset.card_le_card hfilter_subset
          _ ≤ 1 := by simp
      calc
        ((G.filter (fun I => A ⊆ I)).card : ℝ) ≤ 1 := by
          exact_mod_cast hfilter_card
        _ = (c / p) ^ (1 - A.card) := by simp [hA1]
  by_cases hcard : (H.card : ℝ) ≤ c / p
  · refine ⟨H, subset_rfl, ?_, hD, ?_⟩
    · have hhit0 := Probability.eventProb_nonneg
        (fun S : uniformSlice n k => uniformSliceHit H S)
      have hc6 : c / 6 ≤ (1 : ℝ) := by nlinarith [hcmax]
      have hscale := mul_le_mul_of_nonneg_right hc6 hhit0
      simpa using hscale
    · simpa [p] using hbranch_of_card H hD hcard
  · have hcardgt : c / p < (H.card : ℝ) := lt_of_not_ge hcard
    have hNlt : ((Nat.floor (c / p) : ℕ) : ℝ) < (H.card : ℝ) :=
      lt_of_le_of_lt hfloorle hcardgt
    have hNle : Nat.floor (c / p) ≤ H.card :=
      (Nat.cast_lt.mp hNlt).le
    obtain ⟨H₀, hH₀sub, hNcard⟩ :=
      Finset.exists_subset_card_eq hNle
    have hD₀ : uniformSliceDUniform (d := 1) H₀ := by
      intro I hI
      exact hD I (hH₀sub hI)
    have hbranch₀p :
        uniformSliceBranchingFactor (d := 1) H₀ (c / p) :=
      hbranch_of_card H₀ hD₀ (by
        rw [hNcard]
        exact hfloorle)
    have hbranch₀ :
        uniformSliceBranchingFactor (d := 1) H₀
          (c / ((k : ℝ) / n)) := by
      simpa [p] using hbranch₀p
    have hLower := uniformSlice_hit_prob_ge_of_branching
      (n := n) (k := k) (d := 1) (c := c) H₀ hD₀
      (by omega) hkpos hkn (le_of_lt hcpos) (by nlinarith [hcmax]) hbranch₀
    have hsum :
        (∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1)) =
          (H₀.card : ℝ) * p := by
      calc
        (∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1)) =
            ∑ I : H₀, p := by
          apply Finset.sum_congr rfl
          intro I hI
          simpa [p] using
            uniformSlice_eventProb_contains_one I.1
              (hD₀ I.1 I.2) hkpos hkn
        _ = (H₀.card : ℝ) * p := by simp
    rw [hsum] at hLower
    norm_num at hLower
    rw [hNcard] at hLower
    have hNnat : 1 ≤ Nat.floor (c / p) :=
      (Nat.succ_le_iff).2 hfloorpos
    have hNcast : (1 : ℝ) ≤ (Nat.floor (c / p) : ℕ) := by
      exact_mod_cast hNnat
    have hfloorlt : c / p < (Nat.floor (c / p) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hNhalf_div : (c / p) / 2 ≤ (Nat.floor (c / p) : ℕ) := by
      nlinarith [hfloorlt, hNcast, h1floor]
    have hNhalf : c / (2 * p) ≤ (Nat.floor (c / p) : ℕ) := by
      calc
        c / (2 * p) = (c / p) / 2 := by
          field_simp [ne_of_gt hp0]
        _ ≤ (Nat.floor (c / p) : ℕ) := hNhalf_div
    have hNp : c / 2 ≤ (Nat.floor (c / p) : ℕ) * p := by
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * p)).mp hNhalf
      nlinarith [hmul]
    have hcoeff : (1 : ℝ) / 3 ≤ 1 - 2 * c := by
      nlinarith [hcmax]
    have hcoeff_nonneg : 0 ≤ 1 - 2 * c := by
      linarith
    have hmul1 := mul_le_mul_of_nonneg_left hNp hcoeff_nonneg
    have hmul2 := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hcpos)
    have hmass :
        c / 6 ≤ (1 - 2 * c) *
          ((Nat.floor (c / p) : ℕ) * p) := by
      nlinarith [hmul1, hmul2]
    have hhitHle :
        Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H S) ≤ 1 :=
      Probability.eventProb_le_one _
    have hscale := mul_le_mul_of_nonneg_left hhitHle
      (by positivity : 0 ≤ c / 6)
    have hdesired :
        c / 6 * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H S) ≤
          Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
      calc
        c / 6 * Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) ≤ c / 6 := by
          simpa using hscale
        _ ≤ (1 - 2 * c) *
              ((Nat.floor (c / p) : ℕ) * p) := hmass
        _ ≤ Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H₀ S) := hLower
    exact ⟨H₀, hH₀sub, hdesired, hD₀, hbranch₀⟩

/-- DFH25 Lemma 7.2 for small density: for `0 < c ≤ 1 / 2 ^ (d + 1)` and
`k / n ≤ c / 2 ^ (d² + d)` (with `d ≤ k`, `0 < k ≤ n`), every `d`-uniform `H`
has a `d`-uniform subfamily `H₀` with branching factor `c / (k / n)` whose hit probability is
at least `1 / K` times that of `H`, with `K` depending only on `d` and `c`. -/
lemma uniformSlice_pruning_small :
    ∀ d : ℕ, ∀ {c : ℝ},
      0 < c →
      c ≤ 1 / (2 : ℝ) ^ (d + 1) →
      ∃ K : ℝ, 0 < K ∧ ∀ {n k : ℕ},
        ((k : ℝ) / n) ≤ c / (2 : ℝ) ^ (d * d + d) →
        d ≤ k → 0 < k → k ≤ n →
        ∀ H : Finset (Finset (Fin n)),
          uniformSliceDUniform (d := d) H →
          ∃ H₀ : Finset (Finset (Fin n)),
            H₀ ⊆ H ∧
            uniformSliceDUniform (d := d) H₀ ∧
            uniformSliceBranchingFactor (d := d) H₀
              (c / ((k : ℝ) / n)) ∧
            Probability.eventProb
                (fun S : uniformSlice n k => uniformSliceHit H S) ≤
              K * Probability.eventProb
                (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c hcpos hcsmall
    by_cases hd0 : d = 0
    · subst d
      refine ⟨1, by norm_num, ?_⟩
      intro n k hp hdk hkpos hkn H hD
      have hbranch0 : uniformSliceBranchingFactor (d := 0) H
          (c / ((k : ℝ) / n)) := by
        intro A hA
        have hbound := uniformSlice_initial_boundedBranching H
          (c / ((k : ℝ) / n)) (by positivity) hD
        exact hbound A (by omega)
      refine ⟨H, subset_rfl, hD, hbranch0, ?_⟩
      simp
    by_cases hd1 : d = 1
    · subst d
      have hcmax : c ≤ 1 / 3 := by
        have := hcsmall
        norm_num at this ⊢
        nlinarith
      refine ⟨6 / c, by positivity, ?_⟩
      intro n k hp hdk hkpos hkn H hD
      have hpk : (k : ℝ) / n ≤ c := by
        calc
          (k : ℝ) / n ≤ c / (2 : ℝ) ^ (1 * 1 + 1) := hp
          _ ≤ c := by norm_num; nlinarith [hcpos]
      rcases uniformSlice_pruning_one H hD hcpos hcmax hpk hkpos hkn with
        ⟨H₀, hH₀sub, hH₀hit, hD₀, hbranch₀⟩
      have hH₀hit' : Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H S) ≤
          (6 / c) * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
        calc
          Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) =
              (6 / c) * (c / 6) *
                Probability.eventProb
                  (fun S : uniformSlice n k => uniformSliceHit H S) := by
            field_simp [ne_of_gt hcpos]
          _ ≤ (6 / c) * Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H₀ S) := by
            calc
              (6 / c) * (c / 6) *
                  Probability.eventProb
                    (fun S : uniformSlice n k => uniformSliceHit H S) =
                  (6 / c) * (c / 6 *
                    Probability.eventProb
                      (fun S : uniformSlice n k => uniformSliceHit H S)) := by
                ring
              _ ≤ (6 / c) * Probability.eventProb
                  (fun S : uniformSlice n k => uniformSliceHit H₀ S) :=
                mul_le_mul_of_nonneg_left hH₀hit (by positivity)
      refine ⟨H₀, hH₀sub, hD₀, ?_, hH₀hit'⟩
      simpa using hbranch₀
    have hd2 : 2 ≤ d := by omega
    let gamma : ℝ := c / (2 : ℝ) ^ (d - 1)
    have hgamma_pos : 0 < gamma := by
      dsimp [gamma]
      positivity
    have hKfamily : ∀ j : Fin d, ∃ Kj : ℝ, 0 < Kj ∧
        ∀ {n k : ℕ},
          ((k : ℝ) / n) ≤ gamma /
              (2 : ℝ) ^ ((d - (j.val + 1)) * (d - (j.val + 1)) +
                (d - (j.val + 1))) →
          d - (j.val + 1) ≤ k → 0 < k → k ≤ n →
          ∀ G : Finset (Finset (Fin n)),
            uniformSliceDUniform (d := d - (j.val + 1)) G →
            ∃ B : Finset (Finset (Fin n)),
              B ⊆ G ∧
              uniformSliceDUniform (d := d - (j.val + 1)) B ∧
              uniformSliceBranchingFactor (d := d - (j.val + 1)) B
                (gamma / ((k : ℝ) / n)) ∧
              Probability.eventProb
                  (fun S : uniformSlice n k => uniformSliceHit G S) ≤
                Kj * Probability.eventProb
                  (fun S : uniformSlice n k => uniformSliceHit B S) := by
      intro j
      let e := j.val + 1
      let q := d - e
      have hq : q < d := by
        dsimp [q, e]
        omega
      have hqsmall : gamma ≤ 1 / (2 : ℝ) ^ (q + 1) := by
        dsimp [q, e]
        have hq1 : q + 1 ≤ 2 * d := by omega
        have hpow : (2 : ℝ) ^ (q + 1) ≤
            (2 : ℝ) ^ (2 * d) :=
          pow_le_pow_right₀ (by norm_num) hq1
        dsimp [gamma]
        calc
          c / (2 : ℝ) ^ (d - 1) ≤
              (1 / (2 : ℝ) ^ (d + 1)) /
                (2 : ℝ) ^ (d - 1) := by
            gcongr
          _ = 1 / (2 : ℝ) ^ (2 * d) := by
            have hpowadd : (2 : ℝ) ^ (d + 1) *
                (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ (2 * d) := by
              rw [← pow_add]
              congr 1
              omega
            rw [div_div, hpowadd]
          _ ≤ 1 / (2 : ℝ) ^ (q + 1) := by
            apply (div_le_div_iff_of_pos_left (by norm_num)
              (by positivity) (by positivity)).2
            exact hpow
      obtain ⟨Kj, hKjpos, hKj⟩ :=
        ih q hq (c := gamma) hgamma_pos hqsmall
      refine ⟨Kj, hKjpos, ?_⟩
      intro n k hpq hqk hkpos hkn G hG
      obtain ⟨B, hBsub, hBuniform, hBbranch, hBhit⟩ :=
        hKj (n := n) (k := k) (by simpa [q, e] using hpq)
          (by simpa [q, e] using hqk) hkpos hkn G (by simpa [q, e] using hG)
      refine ⟨B, hBsub, hBuniform, ?_, hBhit⟩
      simpa [q, e] using hBbranch
    choose Kj hKjpos hKj using hKfamily
    let K : ℝ := 1 + ∑ j : Fin d, Kj j
    have hKpos : 0 < K := by
      have hsum : 0 ≤ ∑ j : Fin d, Kj j :=
        Finset.sum_nonneg (fun j _ => (hKjpos j).le)
      dsimp [K]
      linarith
    have hKjle : ∀ j : Fin d, Kj j ≤ K := by
      intro j
      have hsum : Kj j ≤ ∑ i : Fin d, Kj i := by
        apply Finset.single_le_sum
        · intro i hi
          exact (hKjpos i).le
        · exact Finset.mem_univ j
      dsimp [K]
      linarith
    let L : ℝ := (1 - (2 : ℝ) ^ d * c) * gamma ^ d /
      ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d)
    have hLpos : 0 < L := by
      dsimp [L]
      have hprod : (2 : ℝ) ^ d * c ≤ 1 / 2 := by
        calc
          (2 : ℝ) ^ d * c ≤ (2 : ℝ) ^ d *
              (1 / (2 : ℝ) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left hcsmall (by positivity)
          _ = 1 / 2 := by
            rw [pow_succ]
            field_simp
      have hnum : 0 < 1 - (2 : ℝ) ^ d * c := by
        linarith
      positivity
    let Kfinal : ℝ := (((d + 1 : ℕ) : ℝ) * K) / L
    have hKfinalpos : 0 < Kfinal := by
      dsimp [Kfinal]
      positivity
    refine ⟨Kfinal, hKfinalpos, ?_⟩
    intro n k hp hdk hkpos hkn H hD
    let p : ℝ := (k : ℝ) / n
    let rho : ℝ := gamma / p
    have hp0 : 0 < p := by
      dsimp [p]
      exact div_pos (by exact_mod_cast hkpos)
        (by exact_mod_cast (lt_of_lt_of_le hkpos hkn))
    have hdenexp : d - 1 ≤ d * d + d := by
      have hdd : d ≤ d * d := by nlinarith
      omega
    have hdenpow : (2 : ℝ) ^ (d - 1) ≤
        (2 : ℝ) ^ (d * d + d) :=
      pow_le_pow_right₀ (by norm_num) hdenexp
    have hpgamma : p ≤ gamma := by
      dsimp [gamma]
      calc
        p ≤ c / (2 : ℝ) ^ (d * d + d) := by simpa [p] using hp
        _ ≤ c / (2 : ℝ) ^ (d - 1) := by
          exact (div_le_div_iff_of_pos_left hcpos
            (by positivity) (by positivity)).2 hdenpow
    have hgamma0 : 0 ≤ gamma := by
      dsimp [gamma]
      positivity
    have hgamma1 : gamma ≤ 1 := by
      dsimp [gamma]
      apply (div_le_iff₀ (by positivity)).2
      have hc1 : c ≤ 1 := by
        calc
          c ≤ 1 / (2 : ℝ) ^ (d + 1) := hcsmall
          _ ≤ 1 := by
            apply (div_le_one (by positivity)).2
            exact one_le_pow₀ (by norm_num)
      calc
        c ≤ 1 := hc1
        _ ≤ 1 * (2 : ℝ) ^ (d - 1) := by
          simpa using (one_le_pow₀ (by norm_num) :
            (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1))
    have hrho1 : 1 ≤ rho := by
      dsimp [rho]
      exact (le_div_iff₀ hp0).2 (by simpa using hpgamma)
    have hscale : (2 : ℝ) ^ (d - 1) * rho * p = c := by
      dsimp [rho, gamma]
      field_simp [ne_of_gt hp0]
    have hcsmall' : (2 : ℝ) ^ d * c ≤ 1 / 2 := by
      calc
        (2 : ℝ) ^ d * c ≤ (2 : ℝ) ^ d *
            (1 / (2 : ℝ) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hcsmall (by positivity)
        _ = 1 / 2 := by
          rw [pow_succ]
          field_simp
    have hcoeff : 0 ≤ 1 - (2 : ℝ) ^ d *
        (((2 : ℝ) ^ (d - 1) * rho) * p) := by
      rw [hscale]
      linarith
    have hL : ∀ j : Fin d,
        (1 - (2 : ℝ) ^ d * c) * gamma ^ d /
            ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) ≤
          (1 - (2 : ℝ) ^ d *
            (((2 : ℝ) ^ (d - 1) * rho) * p)) *
            (rho * p) ^ (j.val + 1) /
              ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) := by
      intro j
      have hej : j.val + 1 ≤ d := by omega
      have hpow : gamma ^ d ≤ gamma ^ (j.val + 1) :=
        pow_le_pow_of_le_one hgamma0 hgamma1 hej
      have hcoeffc : 0 ≤ 1 - (2 : ℝ) ^ d * c := by
        linarith [hcsmall']
      rw [hscale]
      have hrhop : rho * p = gamma := by
        dsimp [rho]
        field_simp
      rw [hrhop]
      gcongr
    have hex : ∀ j : Fin d, ∃ B : Finset (Finset (Fin n)),
          B ⊆ uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
            (uniformSlicePruningFamily (d := d) H rho j.val) rho ∧
          Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit
              (uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
                (uniformSlicePruningFamily (d := d) H rho j.val) rho) S) ≤
            (Kj j) * Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit B S) ∧
          uniformSliceDUniform (d := d - (j.val + 1)) B ∧
          uniformSliceBranchingFactor (d := d - (j.val + 1)) B rho := by
      intro j
      let e := j.val + 1
      let q := d - e
      have hq : q < d := by
        dsimp [q, e]
        omega
      have hqk : q ≤ k := by
        dsimp [q]
        exact (Nat.sub_le d e).trans hdk
      have hqexp : d - 1 + q * q + q ≤ d * d + d := by
        have hq' : q ≤ d := by omega
        have hqle : q ≤ d - 1 := by omega
        have hq1 : q + 1 ≤ d := by omega
        have hprod : q * (q + 1) ≤ (d - 1) * d :=
          Nat.mul_le_mul hqle hq1
        calc
          d - 1 + q * q + q = d - 1 + q * (q + 1) := by ring
          _ ≤ d - 1 + (d - 1) * d := Nat.add_le_add_left hprod _
          _ ≤ d * d + d := by
            rw [Nat.sub_mul]
            omega
      have hqpow : (2 : ℝ) ^ (d - 1 + q * q + q) ≤
          (2 : ℝ) ^ (d * d + d) :=
        pow_le_pow_right₀ (by norm_num) hqexp
      have hpq : p ≤ gamma / (2 : ℝ) ^ (q * q + q) := by
        dsimp [gamma]
        calc
          p ≤ c / (2 : ℝ) ^ (d * d + d) := by simpa [p] using hp
          _ ≤ (c / (2 : ℝ) ^ (d - 1)) /
              (2 : ℝ) ^ (q * q + q) := by
            have hrew : (2 : ℝ) ^ (d - 1) *
                (2 : ℝ) ^ (q * q + q) =
                (2 : ℝ) ^ (d - 1 + q * q + q) := by
              rw [← pow_add]
              congr 1
              omega
            rw [div_div, hrew]
            exact (div_le_div_iff_of_pos_left hcpos
              (by positivity) (by positivity)).2 hqpow
      obtain ⟨B, hBsub, hBuniform, hBbranch, hBhit⟩ :=
        (hKj j) (by simpa [q, e] using hpq)
          (by simpa [q, e] using hqk) hkpos hkn
          (uniformSliceHighDegreeFamily (d := d) (e := e)
            (uniformSlicePruningFamily (d := d) H rho j.val) rho)
          (by simpa [q, e] using (uniformSlice_highDegreeFamily_dUniform
            (d := d) (e := e)
            (uniformSlicePruningFamily (d := d) H rho j.val) rho))
      refine ⟨B, ?_, ?_, hBuniform, ?_⟩
      · simpa [e] using hBsub
      · simpa [e] using hBhit
      · simpa [q, e, rho] using hBbranch
    choose B hBsub hBhit hBuniform hBbranch using hex
    have hrec : ∀ j : Fin d, ∃ B : Finset (Finset (Fin n)),
        B ⊆ uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
          (uniformSlicePruningFamily (d := d) H rho j.val) rho ∧
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit
            (uniformSliceHighDegreeFamily (d := d) (e := j.val + 1)
              (uniformSlicePruningFamily (d := d) H rho j.val) rho) S) ≤
          K * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit B S) ∧
        uniformSliceDUniform (d := d - (j.val + 1)) B ∧
        uniformSliceBranchingFactor (d := d - (j.val + 1)) B rho := by
      intro j
      refine ⟨B j, hBsub j, ?_, hBuniform j, hBbranch j⟩
      exact (hBhit j).trans
        (mul_le_mul_of_nonneg_right (hKjle j)
          (Probability.eventProb_nonneg _))
    have hL0 : 0 ≤
        (1 - (2 : ℝ) ^ d * c) * gamma ^ d /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) := by
      have hnum : 0 ≤ 1 - (2 : ℝ) ^ d * c := by
        linarith [hcsmall']
      exact div_nonneg (mul_nonneg hnum (pow_nonneg hgamma0 d))
        (by positivity)
    have hLleK :
        (1 - (2 : ℝ) ^ d * c) * gamma ^ d /
          ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) ≤ K := by
      have hnum : (1 - (2 : ℝ) ^ d * c) * gamma ^ d ≤ 1 := by
        have ha0 : 0 ≤ 1 - (2 : ℝ) ^ d * c := by
          linarith [hcsmall']
        have ha1 : 1 - (2 : ℝ) ^ d * c ≤ 1 := by
          have hprod : 0 ≤ (2 : ℝ) ^ d * c :=
            mul_nonneg (by positivity) (le_of_lt hcpos)
          linarith
        have hb1 : gamma ^ d ≤ 1 := pow_le_one₀ hgamma0 hgamma1
        nlinarith
      have hden : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) :=
          one_le_pow₀ (by norm_num)
        have hcard : (1 : ℝ) ≤ (d : ℝ) ^ d := by
          by_cases hdexp : d = 0
          · simp [hdexp]
          · have hdreal : (1 : ℝ) ≤ d := by
              exact_mod_cast (show 1 ≤ d by omega)
            exact one_le_pow₀ hdreal
        exact one_le_mul_of_one_le_of_one_le hpow hcard
      have hLleone :
          (1 - (2 : ℝ) ^ d * c) * gamma ^ d /
            ((2 : ℝ) ^ (d + 1) * (d : ℝ) ^ d) ≤ 1 := by
        apply (div_le_one (by positivity)).2
        exact hnum.trans hden
      dsimp [K]
      have hsum : 0 ≤ ∑ j : Fin d, Kj j :=
        Finset.sum_nonneg (fun j _ => (hKjpos j).le)
      linarith
    have hL0' : 0 ≤ L := by
      simpa [L] using hL0
    have hLK : L ≤ K := by
      simpa [L] using hLleK
    obtain ⟨H₀, hH₀sub, hD₀, hbranch₀, hH₀hit⟩ :=
      uniformSlice_pruning_induction_step H hrho1 (by omega) hdk hkn hD
        hKpos hL0' hLK (by simpa [p] using hcoeff)
        (by intro j; simpa [p, L] using hL j) hrec
    refine ⟨H₀, hH₀sub, hD₀, ?_, ?_⟩
    · have hbranchscale :
          (2 : ℝ) ^ (d - 1) * rho = c / p := by
        dsimp [rho, gamma]
        field_simp [ne_of_gt hp0]
      rw [hbranchscale] at hbranch₀
      simpa [p] using hbranch₀
    · have hscaled := mul_le_mul_of_nonneg_left hH₀hit
        (by positivity : 0 ≤ (((d + 1 : ℕ) : ℝ) * K) / L)
      dsimp [Kfinal]
      calc
        Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H S) =
            (((d + 1 : ℕ) : ℝ) * K / L) *
              (L / (((d + 1 : ℕ) : ℝ) * K) *
                Probability.eventProb
                  (fun S : uniformSlice n k => uniformSliceHit H S)) := by
          field_simp [ne_of_gt hKpos, ne_of_gt hLpos]
        _ ≤ (((d + 1 : ℕ) : ℝ) * K / L) *
            Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H₀ S) := hscaled

/-- The probability step of DFH25 Lemma 1.4: given a pruned subfamily `H₀` as in the
hypothesis `hprune`, `Pr[S hits H] ≤ (2K / c) Pr[Y]`. -/
lemma uniformSlice_reverseUnion_of_pruning {n k d : ℕ} {c K : ℝ}
    (H : Finset (Finset (Fin n))) (Y : uniformSlice n k → Prop)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hKpos : 0 < K)
    (hprune : ∃ H₀ : Finset (Finset (Fin n)),
      H₀ ⊆ H ∧
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        K * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) ∧
      uniformSliceDUniform (d := d) H₀ ∧
      uniformSliceBranchingFactor (d := d) H₀
        ((c / (2 : ℝ) ^ (d + 1)) / ((k : ℝ) / n)))
    (hY : ∀ I ∈ H,
      c ≤ Probability.eventProb
        (fun S : {S : uniformSlice n k // I ⊆ S.1} => Y S.1)) :
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
      (2 * K / c) * Probability.eventProb Y := by
  classical
  rcases hprune with ⟨H₀, hH₀sub, hHitRatio, hD₀, hbranch₀⟩
  let q : ℝ := c / (2 : ℝ) ^ (d + 1)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hpowpos : 0 < (2 : ℝ) ^ (d + 1) := by positivity
  have hpowone : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) :=
    one_le_pow₀ (by norm_num)
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_iff₀ hpowpos]
    nlinarith
  have hqbranch :
      uniformSliceBranchingFactor (d := d) H₀
        (q / ((k : ℝ) / n)) := by
    simpa [q] using hbranch₀
  have hqLoss : (2 : ℝ) ^ d * q = c / 2 := by
    dsimp [q]
    rw [show (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ d * 2 by
      rw [pow_succ]]
    field_simp
  have huniqueLower : ∀ I : H₀,
      (1 - c / 2) *
          Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          uniformSliceUniqueHit H₀ I.1 S) := by
    intro I
    have hIcard : I.1.card = d := hD₀ I.1 I.2
    have hIle : I.1.card ≤ k := hIcard.le.trans hdk
    have h := uniformSlice_uniqueHit_prob_ge H₀ I.1 hD₀ I.2
      hdpos hdk hkn hq0 hq1 hqbranch
    rw [hqLoss] at h
    exact h
  have hYunique : ∀ I : H₀,
      c / 2 * Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          Y S ∧ uniformSliceUniqueHit H₀ I.1 S) := by
    intro I
    have hIcard : I.1.card = d := hD₀ I.1 I.2
    have hIle : I.1.card ≤ k := hIcard.le.trans hdk
    have hbasePos : 0 <
        Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
      rw [uniformSlice_eventProb_contains I.1 hIle]
      apply div_pos
      · exact_mod_cast Nat.choose_pos
          (by omega : k - I.1.card ≤ n - I.1.card)
      · exact_mod_cast Nat.choose_pos hkn
    have hfactor := uniformSlice_eventProb_contains_and_eq_mul I.1 hIle hkn Y
    have hcond := hY I.1 (hH₀sub I.2)
    have hYbase : c *
        Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          I.1 ⊆ S.1 ∧ Y S) := by
      rw [hfactor]
      have hmul := mul_le_mul_of_nonneg_left hcond
        (Probability.eventProb_nonneg
          (fun S : uniformSlice n k => I.1 ⊆ S.1))
      simpa [mul_comm] using hmul
    have hpartition : ∀ S : uniformSlice n k,
        (I.1 ⊆ S.1) ↔
          (uniformSliceUniqueHit H₀ I.1 S ∨
            (I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S)) := by
      intro S
      constructor
      · intro hIS
        by_cases hU : uniformSliceUniqueHit H₀ I.1 S
        · exact Or.inl hU
        · exact Or.inr ⟨hIS, hU⟩
      · intro hS
        rcases hS with hU | hnotU
        · exact hU.1
        · exact hnotU.1
    have hpartitionProb :
        Probability.eventProb (fun S : uniformSlice n k => I.1 ⊆ S.1) =
          Probability.eventProb (fun S : uniformSlice n k =>
            uniformSliceUniqueHit H₀ I.1 S) +
          Probability.eventProb (fun S : uniformSlice n k =>
            I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S) := by
      unfold Probability.eventProb Probability.avg
      change
        (∑ S : uniformSlice n k, @ite ℝ (I.1 ⊆ S.1)
          (Classical.propDecidable _) 1 0) /
              (Fintype.card (uniformSlice n k) : ℝ) =
          (∑ S : uniformSlice n k,
              @ite ℝ (uniformSliceUniqueHit H₀ I.1 S)
                (Classical.propDecidable _) 1 0) /
              (Fintype.card (uniformSlice n k) : ℝ) +
            (∑ S : uniformSlice n k,
              @ite ℝ (I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S)
                (Classical.propDecidable _) 1 0) /
              (Fintype.card (uniformSlice n k) : ℝ)
      have hsum :
          (∑ S : uniformSlice n k, @ite ℝ (I.1 ⊆ S.1)
            (Classical.propDecidable _) 1 0) =
            ∑ S : uniformSlice n k,
              ((@ite ℝ (uniformSliceUniqueHit H₀ I.1 S)
                  (Classical.propDecidable _) 1 0) +
                (@ite ℝ (I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S)
                  (Classical.propDecidable _) 1 0)) := by
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hIS : I.1 ⊆ S.1
        · by_cases hU : uniformSliceUniqueHit H₀ I.1 S <;>
            simp [hIS, hU]
        · by_cases hU : uniformSliceUniqueHit H₀ I.1 S
          · exact False.elim (hIS hU.1)
          · simp [hIS, hU]
      rw [← add_div, ← Finset.sum_add_distrib]
      exact congrArg (fun x : ℝ =>
        x / (Fintype.card (uniformSlice n k) : ℝ)) hsum
    have hnotUnique :
        Probability.eventProb (fun S : uniformSlice n k =>
          I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S) ≤
          c / 2 * Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
      nlinarith [hpartitionProb, huniqueLower I]
    have hYA : Probability.eventProb (fun S : uniformSlice n k =>
        I.1 ⊆ S.1 ∧ Y S) ≤
        Probability.eventProb (fun S : uniformSlice n k =>
          Y S ∧ uniformSliceUniqueHit H₀ I.1 S) +
        Probability.eventProb (fun S : uniformSlice n k =>
          I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S) := by
      have himp : ∀ S : uniformSlice n k,
          (I.1 ⊆ S.1 ∧ Y S) →
            (Y S ∧ uniformSliceUniqueHit H₀ I.1 S) ∨
              (I.1 ⊆ S.1 ∧ ¬ uniformSliceUniqueHit H₀ I.1 S) := by
        intro S hS
        by_cases hU : uniformSliceUniqueHit H₀ I.1 S
        · exact Or.inl (And.intro hS.2 hU)
        · exact Or.inr (And.intro hS.1 hU)
      apply le_trans (Probability.eventProb_mono himp)
      exact Probability.eventProb_or_le _ _
    nlinarith [hYbase, hnotUnique, hYA]
  have hHitSum :
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
        ∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
    calc
      Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
          Probability.eventProb (fun S : uniformSlice n k =>
            ∃ I : H₀, I.1 ⊆ S.1) := by
        apply Probability.eventProb_mono
        intro S hS
        rcases hS with ⟨I, hI, hIS⟩
        exact ⟨⟨I, hI⟩, hIS⟩
      _ ≤ ∑ I : H₀, Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
        exact Probability.eventProb_exists_le_sum
          (fun I : H₀ => fun S : uniformSlice n k => I.1 ⊆ S.1)
  have hsumLower :
      c / 2 * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
        ∑ I : H₀, Probability.eventProb (fun S : uniformSlice n k =>
          Y S ∧ uniformSliceUniqueHit H₀ I.1 S) := by
    calc
      c / 2 * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
          c / 2 * ∑ I : H₀, Probability.eventProb
            (fun S : uniformSlice n k => I.1 ⊆ S.1) :=
        mul_le_mul_of_nonneg_left hHitSum (by positivity)
      _ = ∑ I : H₀, c / 2 * Probability.eventProb
          (fun S : uniformSlice n k => I.1 ⊆ S.1) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ I : H₀, Probability.eventProb (fun S : uniformSlice n k =>
          Y S ∧ uniformSliceUniqueHit H₀ I.1 S) := by
        exact Finset.sum_le_sum fun I _ => hYunique I
  have hsumUpper :
      (∑ I : H₀, Probability.eventProb (fun S : uniformSlice n k =>
        Y S ∧ uniformSliceUniqueHit H₀ I.1 S)) ≤
        Probability.eventProb Y := by
    have hpoint : ∀ S : uniformSlice n k,
        (∑ I : H₀, @ite ℝ
          (Y S ∧ uniformSliceUniqueHit H₀ I.1 S)
          (Classical.propDecidable _) 1 0) ≤
          @ite ℝ (Y S) (Classical.propDecidable _) 1 0 := by
      intro S
      by_cases hYS : Y S
      · by_cases hex : ∃ I : H₀,
            uniformSliceUniqueHit H₀ I.1 S
        · rcases hex with ⟨I, hI⟩
          have hsum :
              (∑ J : H₀, @ite ℝ
                (Y S ∧ uniformSliceUniqueHit H₀ J.1 S)
                (Classical.propDecidable _) 1 0) = 1 := by
            have hsum' :
                (∑ J : H₀, @ite ℝ
                  (Y S ∧ uniformSliceUniqueHit H₀ J.1 S)
                  (Classical.propDecidable _) 1 0) =
                @ite ℝ (Y S ∧ uniformSliceUniqueHit H₀ I.1 S)
                  (Classical.propDecidable _) 1 0 :=
              Fintype.sum_eq_single I
              (fun J hne => by
                by_cases hJ' : Y S ∧ uniformSliceUniqueHit H₀ J.1 S
                · have hEq : J = I := by
                    apply Subtype.ext
                    exact hI.2 J.1 J.2 hJ'.2.1
                  exact False.elim (hne hEq)
                · exact ite_eq_right hJ')
            simpa [hYS, hI] using hsum'
          rw [hsum]
          simp [hYS]
        · have hzero :
              (∑ J : H₀, @ite ℝ
                (Y S ∧ uniformSliceUniqueHit H₀ J.1 S)
                (Classical.propDecidable _) 1 0) = 0 := by
            apply Fintype.sum_eq_zero
            intro J
            by_cases hJ' : Y S ∧ uniformSliceUniqueHit H₀ J.1 S
            · exact False.elim (hex ⟨J, hJ'.2⟩)
            · exact ite_eq_right hJ'
          rw [hzero]
          simp [hYS]
      · simp [hYS]
    unfold Probability.eventProb Probability.avg
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun S _ => by
        convert hpoint S using 1)
      (Nat.cast_nonneg _)
  have hH₀bound :
      c / 2 * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
        Probability.eventProb Y := hsumLower.trans hsumUpper
  have hHit₀ : Probability.eventProb
      (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
      (2 / c) * Probability.eventProb Y := by
    have hdiv : Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H₀ S) ≤
        (2 * Probability.eventProb Y) / c := by
      rw [le_div_iff₀ hc0]
      nlinarith [hH₀bound]
    convert hdiv using 1
    ring
  calc
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        K * Probability.eventProb
          (fun S : uniformSlice n k => uniformSliceHit H₀ S) := hHitRatio
    _ ≤ K * ((2 / c) * Probability.eventProb Y) :=
      mul_le_mul_of_nonneg_left hHit₀ (le_of_lt hKpos)
    _ = (2 * K / c) * Probability.eventProb Y := by ring

/-- The reverse union bound for large density `c / 2 ^ (d² + 2d + 1) ≤ k / n`. It uses a
single edge of `H` and no pruning. -/
lemma uniformSlice_reverseUnion_large {n k d : ℕ} {c : ℝ}
    (H : Finset (Finset (Fin n))) (Y : uniformSlice n k → Prop)
    (hD : uniformSliceDUniform (d := d) H)
    (hdpos : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hc0 : 0 < c)
    (hpLarge : c / (2 : ℝ) ^ (d * d + 2 * d + 1) ≤ (k : ℝ) / n)
    (hY : ∀ I ∈ H,
      c ≤ Probability.eventProb
        (fun S : {S : uniformSlice n k // I ⊆ S.1} => Y S.1)) :
    Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
      ((((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d) / c) *
        Probability.eventProb Y := by
  classical
  by_cases hH : H.Nonempty
  · rcases hH with ⟨I, hIH⟩
    have hIcard : I.card = d := hD I hIH
    have hIle : I.card ≤ k := hIcard.le.trans hdk
    have hinc := uniformSlice_eventProb_contains_ge_pow_div I hIcard
      hdpos hdk hkn
    have hfactor := uniformSlice_eventProb_contains_and_eq_mul I hIle hkn Y
    have hcond := hY I hIH
    have hbase : c * Probability.eventProb
        (fun S : uniformSlice n k => I ⊆ S.1) ≤
        Probability.eventProb
          (fun S : uniformSlice n k => I ⊆ S.1 ∧ Y S) := by
      rw [hfactor]
      have hmul := mul_le_mul_of_nonneg_left hcond
        (Probability.eventProb_nonneg
          (fun S : uniformSlice n k => I ⊆ S.1))
      simpa [mul_comm] using hmul
    have hglobal : c * Probability.eventProb
        (fun S : uniformSlice n k => I ⊆ S.1) ≤
        Probability.eventProb Y := hbase.trans (Probability.eventProb_mono (by
          intro S hS
          exact hS.2))
    have hYlower : c * (((k : ℝ) / n) / d) ^ d ≤
        Probability.eventProb Y := by
      exact (mul_le_mul_of_nonneg_left hinc (le_of_lt hc0)).trans hglobal
    have hdreal : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hApos : 0 < (2 : ℝ) ^ (d * d + 2 * d + 1) := by positivity
    have hbaseone : (1 : ℝ) ≤
        ((2 : ℝ) ^ (d * d + 2 * d + 1) * ((k : ℝ) / n)) / c := by
      apply (le_div_iff₀ hc0).2
      have hpLarge' := (div_le_iff₀ hApos).mp hpLarge
      nlinarith [hpLarge']
    have hpowone : (1 : ℝ) ≤
        (((2 : ℝ) ^ (d * d + 2 * d + 1) * ((k : ℝ) / n)) / c) ^ d := by
      simpa using (pow_le_pow_left₀ (by norm_num) hbaseone d)
    have hcancel :
        ((((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d) / c) *
            (c * (((k : ℝ) / n) / d) ^ d) =
          ((2 : ℝ) ^ (d * d + 2 * d + 1) * ((k : ℝ) / n) / c) ^ d := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      simp only [mul_pow]
      have hdd : (d : ℝ) ^ d * (d : ℝ)⁻¹ ^ d = 1 := by
        rw [← mul_pow]
        simp [ne_of_gt hdreal]
      calc
        (((d : ℝ) ^ d *
            ((2 : ℝ) ^ (d * d + 2 * d + 1)) ^ d * c⁻¹ ^ d) * c⁻¹) *
              (c * (((k : ℝ) / n) ^ d * (d : ℝ)⁻¹ ^ d)) =
            (d : ℝ) ^ d *
              ((2 : ℝ) ^ (d * d + 2 * d + 1)) ^ d * c⁻¹ ^ d *
                ((k : ℝ) / n) ^ d * (d : ℝ)⁻¹ ^ d := by
          field_simp [ne_of_gt hc0]
        _ = ((d : ℝ) ^ d * (d : ℝ)⁻¹ ^ d) *
              ((2 : ℝ) ^ (d * d + 2 * d + 1)) ^ d * c⁻¹ ^ d *
                ((k : ℝ) / n) ^ d := by ring
        _ = ((2 : ℝ) ^ (d * d + 2 * d + 1)) ^ d * c⁻¹ ^ d *
              ((k : ℝ) / n) ^ d := by rw [hdd]; ring
        _ = ((2 : ℝ) ^ (d * d + 2 * d + 1) *
              ((k : ℝ) / n) * c⁻¹) ^ d := by rw [mul_pow]; ring
    have hCglobal : (1 : ℝ) ≤
        ((((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d) / c) *
          Probability.eventProb Y := by
      calc
        (1 : ℝ) ≤
            ((2 : ℝ) ^ (d * d + 2 * d + 1) * ((k : ℝ) / n) / c) ^ d :=
          hpowone
        _ = ((((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d) / c) *
            (c * (((k : ℝ) / n) / d) ^ d) := hcancel.symm
        _ ≤ ((((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d) / c) *
            Probability.eventProb Y := by
          exact mul_le_mul_of_nonneg_left hYlower (by positivity)
    exact (Probability.eventProb_le_one _).trans hCglobal
  · have hHempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    subst H
    have hzero : Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit ∅ S) = 0 := by
      simp [uniformSliceHit]
    rw [hzero]
    exact mul_nonneg (by positivity) (Probability.eventProb_nonneg _)

/-- **DFH25 Lemma 1.4 (reverse union bound).** For `0 < d` and `0 < c ≤ 1` there is `C > 0`
such that for every `d`-uniform hypergraph `H` on `Fin n` and every event `Y` on the uniform
`k`-slice (`d ≤ k ≤ n`) with `Pr[Y | I ⊆ S] ≥ c` for each edge `I`, the probability that
`S` contains an edge of `H` is at most `C · Pr[Y]`. The proof splits on the density `k / n`. -/
lemma uniformSlice_reverseUnion {d : ℕ} {c : ℝ}
    (hdpos : 0 < d) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ},
      d ≤ k → 0 < k → k ≤ n →
      ∀ H : Finset (Finset (Fin n)),
        uniformSliceDUniform (d := d) H →
        ∀ Y : uniformSlice n k → Prop,
          (∀ I ∈ H,
            c ≤ Probability.eventProb
              (fun S : {S : uniformSlice n k // I ⊆ S.1} => Y S.1)) →
          Probability.eventProb
              (fun S : uniformSlice n k => uniformSliceHit H S) ≤
            C * Probability.eventProb Y := by
  have hpowpos : 0 < (2 : ℝ) ^ (d + 1) := by positivity
  have hcsmallpos : 0 < c / (2 : ℝ) ^ (d + 1) := by
    positivity
  have hcsmall_le : c / (2 : ℝ) ^ (d + 1) ≤
      1 / (2 : ℝ) ^ (d + 1) := by
    apply (div_le_div_iff_of_pos_right hpowpos).2
    exact hc1
  obtain ⟨Ksmall, hKsmallpos, hKsmall⟩ :=
    uniformSlice_pruning_small (d := d)
      (c := c / (2 : ℝ) ^ (d + 1)) hcsmallpos hcsmall_le
  let Csmall : ℝ := 2 * Ksmall / c
  have hCsmallpos : 0 < Csmall := by
    dsimp [Csmall]
    positivity
  let Clarge : ℝ :=
    ((d : ℝ) * (2 : ℝ) ^ (d * d + 2 * d + 1) / c) ^ d / c
  have hClargepos : 0 < Clarge := by
    dsimp [Clarge]
    positivity
  let C : ℝ := Csmall + Clarge
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro n k hdk hkpos hkn H hD Y hY
  by_cases hpSmall :
      ((k : ℝ) / n) ≤
        (c / (2 : ℝ) ^ (d + 1)) /
          (2 : ℝ) ^ (d * d + d)
  · have hprune : ∃ H₀ : Finset (Finset (Fin n)),
        H₀ ⊆ H ∧
        Probability.eventProb (fun S : uniformSlice n k => uniformSliceHit H S) ≤
          Ksmall * Probability.eventProb
            (fun S : uniformSlice n k => uniformSliceHit H₀ S) ∧
        uniformSliceDUniform (d := d) H₀ ∧
        uniformSliceBranchingFactor (d := d) H₀
          ((c / (2 : ℝ) ^ (d + 1)) / ((k : ℝ) / n)) := by
      obtain ⟨H₀, hH₀sub, hD₀, hbranch₀, hHit₀⟩ :=
        hKsmall hpSmall hdk hkpos hkn H hD
      exact ⟨H₀, hH₀sub, hHit₀, hD₀, hbranch₀⟩
    have hsmall := uniformSlice_reverseUnion_of_pruning H Y hdpos hdk hkn
      hc0 hc1 hKsmallpos hprune hY
    have hsmall' : Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        Csmall * Probability.eventProb Y := by
      simpa [Csmall] using hsmall
    exact hsmall'.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [hClargepos])
      (Probability.eventProb_nonneg _))
  · have hpLarge0 := le_of_not_ge hpSmall
    have hpowadd : (2 : ℝ) ^ (d + 1) *
        (2 : ℝ) ^ (d * d + d) =
        (2 : ℝ) ^ (d * d + 2 * d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpLarge : c / (2 : ℝ) ^ (d * d + 2 * d + 1) ≤
        (k : ℝ) / n := by
      rw [div_div, hpowadd] at hpLarge0
      exact hpLarge0
    have hlarge := uniformSlice_reverseUnion_large H Y hD hdpos hdk hkn
      hc0 hpLarge hY
    have hlarge' : Probability.eventProb
        (fun S : uniformSlice n k => uniformSliceHit H S) ≤
        Clarge * Probability.eventProb Y := by
      simpa [Clarge] using hlarge
    exact hlarge'.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [hCsmallpos])
      (Probability.eventProb_nonneg _))

end
end Slice.LowDegreeTest
