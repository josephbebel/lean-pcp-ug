import Slice.PermAction
import Slice.Fiber.ThresholdCharacterization
import Slice.BlockBump.BlockAverage
import Slice.BlockBump.AvgMinTail

namespace Slice.UniqueTester
open Probability
open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Equivariance of the Ξ functional under simultaneous permutation.

If the fiber threshold is invariant under permutation σ, i.e., `T(σF) = T(F)`,
then `Ξ(F, A) = Ξ(σF, σA)`. This symmetry is essential for establishing that
block averages depend only on fiber-threshold statistics, not on the
specific labeling of coordinates. -/
lemma Xi_equivariant_of_threshold_match
  (U : Finset (Slice n m))
  (σ : Equiv.Perm (Fin n))
  (F : Slice n (m-1)) (A : Finset (Fin n))
  (hT :
    fiberCount hr U (permOnFiber σ F)
    =
    fiberCount hr U F) :
  Xi U hr F A
  =
  Xi U hr (permOnFiber σ F) (permOnBlock σ A) := by
  classical
  dsimp [Xi]
  set T := fiberCount hr U F
  set T' := fiberCount hr U (permOnFiber σ F)
  have hT' : T' = T := hT
  rw [hT']
  set KcapA := (F.1 ∩ A).card
  set AminusK := (A \ F.1).card
  obtain ⟨h1, h2⟩ := card_inter_sdiff_perm σ F A
  simp [permOnBlock, permOnFiber, KcapA, AminusK, h1, h2]

/-- Exact decomposition of the block-averaged Ξ functional.

Expresses the double average of `Ξ` over fibers and blocks as a sum of two terms:
1. A linear term `(m(r-1)/n) · μN` capturing the contribution from elements in F ∩ A
2. The fiber-averaged `avgMinTail` capturing contributions from the complement

This identity follows from `avg_over_blocks_Xi_global` combined with the
mean-threshold relation `avg_F[T(F)] = μN`. -/
lemma avg_over_blocks_Xi_global_at_muN
  {n m : ℕ} (hm : 0 < m) (hmn : m < n)
  (U : Finset (Slice n m))
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (r : ℕ) (hr_pos : 0 < r) (hrn : r ≤ n)
  :
  let N : ℕ := n - m + 1
  let T : Slice n (m - 1) → ℕ := fun F => fiberCount hm U F
  (  (1 / (Fintype.card (Slice n (m - 1)) : ℝ))
   * (∑ F : Slice n (m - 1),
        (∑ A ∈ blocks n r, Xi U hm F A)
        / (Nat.choose n r : ℝ)))
  =
  ( (r : ℝ) * (m - 1 : ℝ) / (n : ℝ) ) * (μ * (N : ℝ))
  +
  avg (fun F : Slice n (m - 1) =>
    avgMinTail (n:=n) (m:=m) (r:=r) (le_of_lt hmn) (T F))
:= by
  intro N T
  have H := avg_over_blocks_Xi_global
              U hm
              r hr_pos hrn (le_of_lt hmn)
  have Havg :
    avg (fun F : Slice n (m - 1) => (T F : ℝ))
      = μ * (N : ℝ) := by
    simpa [T] using
      avg_fiberCount_eq_mean_times_N
        hm hmn U μ hμ N rfl
  rw [← Havg]
  exact H

/-- Concave upper bound on the block-averaged Ξ functional via Jensen's inequality.

Bounds the double average of `Ξ` by replacing the fiber-averaged `avgMinTail(T(F))`
with `avgMinTailR(μN)` evaluated at the mean threshold. The proof chains:
1. `avgMinTail(T) ≤ avgMinTailR(T)` (integer floor dominates real argument)
2. `avg_F[avgMinTailR(T(F))] ≤ avgMinTailR(avg_F[T(F)])` (Jensen for concave `avgMinTailR`)
3. `avg_F[T(F)] = μN` (mean-threshold identity)

This bound is sharp when all fiber thresholds equal the mean `μN`. -/
lemma avg_over_blocks_Xi_global_upper_at_muN
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n)
  :
  let N : ℕ := n - r + 1
  (  (1 / (Fintype.card (Slice n (r - 1)) : ℝ))
   * (∑ F : Slice n (r - 1),
        (∑ A ∈ blocks n m, Xi U hr F A)
        / (Nat.choose n m : ℝ)))
  ≤
  ( (m : ℝ) * (r - 1 : ℝ) / (n : ℝ) ) * (μ * (N : ℝ))
  +
  avgMinTailR (n:=n) (r:=r) (m:=m) (le_of_lt hrn) (μ * (N : ℝ))
:= by
  intro N
  let T : Slice n (r - 1) → ℕ := fun F => fiberCount hr U F
  have Hid := avg_over_blocks_Xi_global_at_muN hr hrn U μ hμ m hm_pos hmn
  -- Step 1: Pointwise bound avgMinTail(T) ≤ avgMinTailR(T) for integer T
  have step1 :
    avg (fun F : Slice n (r - 1) =>
      avgMinTail (n:=n) (m:=r) (r:=m) (le_of_lt hrn) (T F))
    ≤
    avg (fun F : Slice n (r - 1) =>
      avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn) (T F : ℝ)) := by
    have : Nonempty (Slice n (r - 1)) := slice_r_minus_one_nonempty (le_of_lt hrn)
    apply avg_le_of_pointwise
    intro F
    have h_eq : (T F : ℕ) = ⌊(T F : ℝ)⌋₊ := (Nat.floor_natCast (T F)).symm
    have step := avgMinTail_floor_le_real (n:=n) (m:=m) (r:=r) (hr:=le_of_lt hrn)
      (T:= (T F : ℝ)) (hT := by exact_mod_cast (Nat.zero_le (T F)))
    rw [h_eq.symm] at step
    exact step

  -- Step 2: Jensen's inequality for concave avgMinTailR
  have step2 :
    avg (fun F : Slice n (r - 1) =>
      avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn) (T F : ℝ))
    ≤
    avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn)
      (avg (fun F : Slice n (r - 1) => (T F : ℝ))) :=
    avgMinTailR_Jensen (n:=n) (m:=m) (r:=r) (hr:=le_of_lt hrn) (T := fun F => (T F : ℝ))

  -- Step 3: Mean-threshold identity avg_F[T(F)] = μN
  have hTavg :
    avg (fun F : Slice n (r - 1) => (T F : ℝ))
      = μ * (N : ℝ) := by
    simpa [T] using
      avg_fiberCount_eq_mean_times_N
        hr hrn U μ
        hμ N rfl

  -- Chain the three steps together
  have key : avg (fun F : Slice n (r - 1) =>
      avgMinTail (n:=n) (m:=r) (r:=m) (le_of_lt hrn) (T F))
    ≤ avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn) (μ * (N : ℝ)) := by
    calc avg (fun F : Slice n (r - 1) =>
        avgMinTail (n:=n) (m:=r) (r:=m) (le_of_lt hrn) (T F))
      ≤ avg (fun F : Slice n (r - 1) =>
        avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn) (T F : ℝ)) := step1
      _ ≤ avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn)
        (avg (fun F : Slice n (r - 1) => (T F : ℝ))) := step2
      _ = avgMinTailR (n:=n) (m:=m) (r:=r) (le_of_lt hrn) (μ * (N : ℝ)) := by rw [hTavg]
  rw [Hid]
  gcongr

/-- Filtering a set A for accepted elements equals intersection with the global acceptance set.

Rewrites `A.filter(accepted)` as `A ∩ univ.filter(accepted)`, enabling
manipulation via standard intersection lemmas. -/
lemma fiber_accepted_count {n r : ℕ} (hr : 0 < r)
    (U : Finset (Slice n r)) (_hLC : Slice.LeftCompressed U)
    (A : Finset (Fin n)) (F : Slice n (r - 1)) :
  (A.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F)).card =
    (A ∩ (Finset.univ.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F))).card := by
  have h_eq : A.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F) =
              A ∩ (Finset.univ.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ]
    tauto
  rw [h_eq]

/-- Fiber decomposition of the Ξ sum for an arbitrary block.

For any block A (not necessarily an initial segment), decomposes the sum
`∑_{j ∈ A} (contribution from j)` into:
- `|F ∩ A| · T(F)`: contribution from elements inside the fiber
- `|{j ∈ A \ F : rank(j) < T}|`: count of accepted elements outside the fiber

Unlike initial segments where the second term simplifies to `min(T, |A \ F|)`,
for arbitrary blocks it depends on which specific elements of A \ F have
ranks below the threshold. This identity uses the left-compression
characterization that `F ∪ {j} ∈ U` iff `rank(j) < T(F)`. -/
lemma fiber_block_sum_identity_arbitrary
    {n r : ℕ} (hr : 0 < r)
    (U : Finset (Slice n r))
    (hLC : Slice.LeftCompressed U)
    (A : Finset (Fin n))
    (F : Slice n (r - 1)) :
  (∑ j ∈ A,
      ((if j ∈ F.1 then (fiberCount hr U F : ℝ) else 0)
     + (if h : j ∉ F.1
        then (if fiberMember hr F j h ∈ U then (1 : ℝ) else 0)
        else 0)))
  =
  ((F.1 ∩ A).card : ℝ) * (fiberCount hr U F : ℝ)
    + ((A.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F)).card : ℝ) := by
  classical
  have h_split : (∑ j ∈ A,
      ((if j ∈ F.1 then (fiberCount hr U F : ℝ) else 0)
     + (if h : j ∉ F.1
        then (if fiberMember hr F j h ∈ U then (1 : ℝ) else 0)
        else 0))) =
    (∑ j ∈ A, if j ∈ F.1 then (fiberCount hr U F : ℝ) else 0) +
    (∑ j ∈ A, if h : j ∉ F.1 then (if fiberMember hr F j h ∈ U then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
  rw [h_split]
  congr 1
  -- Part 1: Elements inside F contribute T(F) each
  · have : (∑ j ∈ A, if j ∈ F.1 then (fiberCount hr U F : ℝ) else 0) =
        (∑ j ∈ A, if j ∈ F.1 then (1 : ℝ) else 0) * (fiberCount hr U F : ℝ) := by
      trans (∑ j ∈ A, (if j ∈ F.1 then (1 : ℝ) else 0) * (fiberCount hr U F : ℝ))
      · congr 1; ext j; by_cases hj : j ∈ F.1 <;> simp [hj]
      · rw [← Finset.sum_mul]
    rw [this]
    congr 1
    have : (∑ j ∈ A, if j ∈ F.1 then (1 : ℝ) else 0) = ((F.1 ∩ A).card : ℝ) := by
      trans ((A.filter (fun j => j ∈ F.1)).card : ℝ)
      · rw [Finset.sum_boole]
      · have h_eq : A.filter (fun j => j ∈ F.1) = F.1 ∩ A := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [h_eq]
    exact this
  -- Part 2: Elements outside F contribute 1 if accepted, using rank characterization
  · have h_sum_eq_card : (∑ j ∈ A, if h : j ∉ F.1 then (if fiberMember hr F j h ∈ U then (1 : ℝ) else 0) else 0) =
        ((A.filter (fun j => ∃ h : j ∉ F.1, fiberMember hr F j h ∈ U)).card : ℝ) := by
      trans (∑ j ∈ A, if (∃ h : j ∉ F.1, fiberMember hr F j h ∈ U) then (1 : ℝ) else 0)
      · congr 1
        ext j
        by_cases hj : j ∈ F.1
        · have h_noex : ¬∃ h : j ∉ F.1, fiberMember hr F j h ∈ U := fun ⟨h, _⟩ => h hj
          simp [hj]
        · by_cases hex : fiberMember hr F j hj ∈ U
          · have h_ex : ∃ h : j ∉ F.1, fiberMember hr F j h ∈ U := ⟨hj, hex⟩
            simp [hj, hex]
          · have h_noex : ¬∃ h : j ∉ F.1, fiberMember hr F j h ∈ U := by
              intro ⟨h_proof, h_mem⟩
              exact hex h_mem
            simp [hj, hex]
      · rw [Finset.sum_boole]
    rw [h_sum_eq_card]
    -- Apply left-compression characterization: F ∪ {j} ∈ U ↔ rank(j) < T(F)
    have h_threshold_eq : fiberCount hr U F = fiberCount hr U F := by rfl
    have h_rank_char : ∀ (x : Fin n) (hx : x ∉ F.1),
        (fiberMember hr F x hx ∈ U) ↔ fiberRank F x < fiberCount hr U F := by
      intro x hx
      have := leftCompressed_threshold_characterization hr U hLC F x hx
      rw [h_threshold_eq] at this
      exact this

    have h_filter_eq : (A.filter (fun j => ∃ h : j ∉ F.1, fiberMember hr F j h ∈ U)) =
        (A.filter (fun j => j ∉ F.1 ∧ fiberRank F j < fiberCount hr U F)) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hj, ⟨h, h_mem⟩⟩
        refine ⟨hj, h, ?_⟩
        rw [← h_rank_char j h]
        exact h_mem
      · intro ⟨hj, h_notin, h_rank⟩
        refine ⟨hj, ?_⟩
        use h_notin
        rw [h_rank_char j h_notin]
        exact h_rank
    rw [h_filter_eq]

end Slice.UniqueTester
