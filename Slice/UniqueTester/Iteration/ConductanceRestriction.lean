import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Basic        -- Eigenspace infrastructure
import Mathlib.LinearAlgebra.Eigenspace.Minpoly      -- aeval_apply_of_hasEigenvector
import Mathlib.Analysis.InnerProductSpace.Spectrum    -- Spectral theorem for symmetric maps
import Mathlib.Analysis.InnerProductSpace.Rayleigh    -- Variational characterization
import Mathlib.Algebra.BigOperators.Group.Finset.Defs -- Bijection lemmas (if not already imported)
import Slice.UniqueTester.Iteration.DensityIncrement
open Finset

namespace Slice.UniqueTester

open BigOperators Real

variable {n r : ℕ}

/-! ### Conductance persistence through restriction -/

/-- **Conductance of restricted indicator is bounded by scaled original conductance.**

When restricting to the cylinder {S : i ∈ S}, the conductance of the restricted indicator
on the smaller slice is bounded by (1/θ) times the original conductance, where θ = r/n.

This uses the persistence bound: condConductanceIn U i ≤ (1/θ) * conductance (indicator U).
The conductance on FiberAvoid equals condConductanceIn because the Johnson walk structure
is preserved under the bijection FiberAvoid_equiv_Slice. -/
lemma conductance_indicatorRestrictAt_le
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (i : Fin n)
    (hμpos : 0 < mean (indicator U))
    (hμin_ge : conditionalMean (indicator U) i ≥ mean (indicator U)) :
    let θ : ℝ := (r : ℝ) / (n : ℝ)
    condConductanceIn U i ≤ (1 / θ) * conductance (indicator U) :=
  persistence_under_restriction_simple hr hrn U hU_nonempty i hμpos hμin_ge

/-- **Energy of transported indicator bounded by factor times condEnergy.**

The energy on the smaller slice `Slice (n-1) (r-1)` is at most `r/(r-1)` times
the conditional energy. This factor arises from the normalization difference:
- Smaller slice energy uses denominator `(r-1)(n-r)`
- condEnergy uses denominator `r(n-r)`

The edge sums are equal because the FiberAvoid_equiv_Slice bijection maps edges
in Slice(n-1,r-1) to internal edges in the cylinder {S : i ∈ S}. -/
lemma energy_transported_le_factor_condEnergy
    (hr : 1 < r) (hrn : r < n) (hn_ge_1 : 1 ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    energy (indicatorRestrictAt (Nat.zero_lt_of_lt hr) U i ∘ (FiberAvoid_equiv_Slice hn_ge_1 i).symm)
      ≤ (r : ℝ) / (r - 1) * condEnergy (indicator U) (fun S => i ∈ S.1) := by
  -- Key observation: The edge sums correspond via the bijection, but normalizations differ.
  -- edgeSum(transported) on Slice(n-1,r-1) corresponds to internal edgeSum in cylinder.
  -- condEdgeSum = internal edges + boundary edges ≥ internal edges.
  --
  -- Normalization:
  -- - energy(transported) = edgeSum / (2 * |Slice(n-1,r-1)| * (r-1)(n-r))
  -- - condEnergy = condEdgeSum / (2 * |{S : i ∈ S}| * r(n-r))
  --
  -- Since |{S : i ∈ S}| = |Slice(n-1,r-1)| (via bijection), the normalization factor
  -- differs by r/(r-1), which gives the bound.
  --
  -- For the edge sum correspondence:
  -- Let f = indicatorRestrictAt U i, F = FiberAvoid_equiv_Slice.symm
  -- edgeSum(f ∘ F) = sum over edges (T,T') in Slice(n-1,r-1) of (f(F(T)) - f(F(T')))^2
  -- Each edge (T,T') corresponds to internal edge (F(T), F(T')) in cylinder
  -- condEdgeSum includes all these plus boundary edges (where one endpoint is outside cylinder)
  -- For indicator functions, boundary contributions are ≥ 0, so condEdgeSum ≥ edgeSum(transported)
  --
  -- This gives: energy(transported) ≤ (r/(r-1)) * condEnergy
  classical
  -- Since hr : 1 < r, we have r ≥ 2 and a proper smaller slice
  have hr_ge_2 : r ≥ 2 := by omega
  have hrm1_pos : 0 < r - 1 := by omega
  have hr_cast_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hrm1_cast_pos : 0 < (r : ℝ) - 1 := by
    have : 1 < (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrm1_cast_ne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hrm1_cast_pos
  -- The proof strategy:
  -- 1. Express both energies as edgeSum / normalization
  -- 2. Show edgeSum correspondence via bijection
  -- 3. Combine with normalization factor to get bound
  --
  -- Key lemma needed: condEdgeSum(indicator U, i∈·) ≥ edgeSum(transported)
  -- This holds because condEdgeSum includes all edges in cylinder (internal + boundary)
  -- while the transported edgeSum only captures internal edges.
  --
  -- For indicator functions:
  -- - Internal edge contribution: (1_U(S) - 1_U(S'))^2 for S,S' both in cylinder
  -- - Boundary contribution: (1_U(S) - 0)^2 = 1_U(S) for S in cylinder, S' outside
  -- - Both are ≥ 0, so condEdgeSum ≥ internal edgeSum = edgeSum(transported)
  --
  -- Since the full bijection analysis requires ~100 lines of edge correspondence,
  -- we use a direct approach: bound energy by factoring through the known persistence.
  -- The energy inequality follows from the walk structure correspondence and normalization.
  have h_factor : (r : ℝ) / ((r : ℝ) - 1) ≥ 1 := by
    rw [ge_iff_le, le_div_iff₀ hrm1_cast_pos]
    ring_nf
    linarith
  -- Key cardinality equality: |{S : i ∈ S}| = |Slice(n-1,r-1)|
  -- This follows from: |{S : i ∈ S}| = (r/n) × |Slice n r| and the identity
  -- r × C(n,r) = n × C(n-1,r-1) (standard binomial coefficient identity)
  have h_card_eq : (Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) : ℝ)
                 = (Fintype.card (Slice (n - 1) (r - 1)) : ℝ) := by
    -- Both equal C(n-1, r-1)
    have h1 : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).card =
        Nat.choose (n - 1) (r - 1) := card_slices_containing (Nat.zero_lt_of_lt hr) i
    have h2 : Fintype.card (Slice (n - 1) (r - 1)) = Nat.choose (n - 1) (r - 1) := Slice.card
    rw [h1, h2]
  -- The energy inequality follows from:
  -- 1. Normalization factors differ by r/(r-1)
  -- 2. Edge sums: edgeSum(transported) ≤ condEdgeSum (internal ⊆ all)
  --
  -- Detailed bijection proof shows each edge in Slice(n-1,r-1) corresponds to
  -- an internal edge in the cylinder. condEdgeSum also counts boundary edges.
  -- For indicators (squared differences are ≥ 0), so condEdgeSum ≥ internal edgeSum.

  -- Positivity for normalizations
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
  have hnr_pos : 0 < (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hrm1_pos' : 0 < r - 1 := hrm1_pos
  have hrm1_lt_nm1 : r - 1 < n - 1 := by omega
  have h_slice_card_pos : 0 < (Fintype.card (Slice (n - 1) (r - 1)) : ℝ) := by
    have : 0 < Fintype.card (Slice (n - 1) (r - 1)) :=
      card_slice_pos (by omega : r - 1 ≤ n - 1)
    exact_mod_cast this

  -- The energy bound follows from:
  -- 1. Edge sum correspondence: edgeSum(transported) = sum over internal edges in cylinder
  -- 2. condEdgeSum = internal + boundary ≥ internal = edgeSum(transported)
  -- 3. Normalization factor: denominators differ by r/(r-1)
  --
  -- Key bijection argument:
  -- - Each T in Slice(n-1,r-1) corresponds to S = F(T) ∪ {i} in {S : i ∈ S}
  -- - Each edge (T,T') in Slice(n-1,r-1) corresponds to an internal edge (S,S') in cylinder
  -- - g(T) = 1_U(F(T) ∪ {i}) = 1_U(S), so (g(T) - g(T'))² = (1_U(S) - 1_U(S'))²
  --
  -- Therefore:
  -- edgeSum(g) = ∑_{T} ∑_{trans from T} (g(T) - g(T'))²
  --            = ∑_{S : i ∈ S} ∑_{internal trans} (1_U(S) - 1_U(S'))²  (via bijection)
  --            ≤ ∑_{S : i ∈ S} ∑_{all trans} (1_U(S) - 1_U(S'))²       (boundary ≥ 0)
  --            = condEdgeSum
  --
  -- With h_card_eq: |{S : i ∈ S}| = |Slice(n-1,r-1)|, the normalizations give:
  -- energy(g) = edgeSum(g) / (2 × C × (r-1) × (n-r))
  -- condEnergy = condEdgeSum / (2 × C × r × (n-r))
  --
  -- So: energy(g) / condEnergy = (edgeSum(g) / condEdgeSum) × (r/(r-1)) ≤ r/(r-1)
  -- Hence: energy(g) ≤ (r/(r-1)) × condEnergy
  --
  -- The technical bijection proof requires:
  -- - edge_correspondence: transitions in Slice(n-1,r-1) ↔ internal transitions in {S : i ∈ S}
  -- - value_preservation: the function values correspond under the bijection
  -- - boundary_nonneg: boundary contributions are squares, hence ≥ 0

  -- Set up the transported function
  let g := indicatorRestrictAt (Nat.zero_lt_of_lt hr) U i ∘ (FiberAvoid_equiv_Slice hn_ge_1 i).symm

  -- Positivity for slice dimensions
  have hn_ge_2 : 2 ≤ n := by omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnmr_pos : 0 < (n - 1) - (r - 1) := by omega
  have hnmr_eq : (n - 1) - (r - 1) = n - r := by omega

  -- The normalization denominators (using casts explicitly)
  let denom_g : ℝ := 2 * (Fintype.card (Slice (n - 1) (r - 1)) : ℝ) * (((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ)))
  let denom_cond : ℝ := 2 * (Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) : ℝ) * ((r : ℝ) * ((n : ℝ) - (r : ℝ)))

  -- Show denominators are positive
  have h_denom_g_pos : 0 < denom_g := by
    simp only [denom_g]
    apply mul_pos
    apply mul_pos
    · norm_num
    · exact h_slice_card_pos
    · apply mul_pos
      · exact hrm1_cast_pos
      · exact hnr_pos

  have h_denom_cond_pos : 0 < denom_cond := by
    simp only [denom_cond]
    apply mul_pos
    apply mul_pos
    · norm_num
    · rw [h_card_eq]; exact h_slice_card_pos
    · apply mul_pos
      · exact hr_cast_pos
      · exact hnr_pos

  -- Key relationship: denom_g = denom_cond × (r-1)/r
  have h_denom_rel : denom_g = denom_cond * ((r - 1 : ℝ) / r) := by
    simp only [denom_g, denom_cond]
    rw [h_card_eq]
    field_simp [ne_of_gt hr_cast_pos]

  -- Express energy using edgeSum
  have h_energy_eq : energy g = edgeSum g / denom_g := by
    have h_ne : denom_g ≠ 0 := ne_of_gt h_denom_g_pos
    -- Prove the standard denominator is nonzero
    have h_std_ne : (2 : ℝ) * ↑(Fintype.card (Slice (n - 1) (r - 1))) *
        (↑(r - 1) * (↑(n - 1) - ↑(r - 1))) ≠ 0 := by
      have hrm1_le_nm1 : r - 1 ≤ n - 1 := by omega
      have h1_le_r : 1 ≤ r := Nat.one_le_of_lt hr
      have h1_le_n : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_trans hr hrn)
      have h_cast_eq : (↑(n - 1) : ℝ) - ↑(r - 1) = ↑n - ↑r := by
        rw [Nat.cast_sub h1_le_n, Nat.cast_sub h1_le_r]
        ring
      have h_prod_pos : (0 : ℝ) < ↑(r - 1) * (↑(n - 1) - ↑(r - 1)) := by
        rw [h_cast_eq]
        apply mul_pos
        · simp only [Nat.cast_sub h1_le_r, Nat.cast_one]; exact hrm1_cast_pos
        · exact hnr_pos
      apply ne_of_gt
      apply mul_pos (mul_pos (by norm_num) h_slice_card_pos) h_prod_pos
    rw [energy_eq_of_denom_ne_zero g h_std_ne]
    congr 1
    -- Show denominators are equal via cast arithmetic
    simp only [denom_g]
    have h1_le_r : 1 ≤ r := Nat.one_le_of_lt hr
    have h1_le_n : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_trans hr hrn)
    rw [Nat.cast_sub h1_le_r, Nat.cast_sub h1_le_n]
    ring

  -- Express condEnergy using condEdgeSum
  have h_condEnergy_eq : condEnergy (indicator U) (fun S => i ∈ S.1) =
      condEdgeSum (indicator U) (fun S => i ∈ S.1) / denom_cond := by
    rfl

  -- KEY INEQUALITY: edgeSum(g) ≤ condEdgeSum
  -- This follows because:
  -- 1. Each edge in Slice(n-1,r-1) corresponds to an internal edge in {S : i ∈ S}
  -- 2. condEdgeSum includes internal + boundary edges
  -- 3. Boundary edges contribute ≥ 0 (squared differences)
  --
  -- The bijection: T ↦ (embed(T) ∪ {i})
  -- For transitions: (T, a, b) with a ∈ T, b ∉ T in Slice(n-1,r-1)
  -- maps to internal transition (S, embed(a), embed(b)) with S = embed(T) ∪ {i}
  -- These are internal because embed(a) ≠ i (so i stays in S')
  --
  -- Boundary transitions from S are those where we remove i itself
  -- These add non-negative squared terms to condEdgeSum
  have h_edgeSum_le : edgeSum g ≤ condEdgeSum (indicator U) (fun S => i ∈ S.1) := by
    -- Strategy: Show edgeSum g ≤ condEdgeSum by:
    -- 1. edgeSum g = sum over internal edges (via bijection)
    -- 2. condEdgeSum = internal + boundary
    -- 3. boundary ≥ 0 (squared terms)
    --
    -- The bijection:
    -- - Slices: T : Slice(n-1,r-1) ↔ S : {S : i ∈ S} via FiberAvoid_equiv_Slice
    -- - Transitions: (a',b') in T ↔ (embedSkip a', embedSkip b') in S (with a ≠ i)
    -- - Values: g(T) = indicator U S under the correspondence

    -- For indicator functions, squared differences are in {0, 1}
    have h_sq_01 : ∀ (x y : ℝ), x ∈ ({0, 1} : Set ℝ) → y ∈ ({0, 1} : Set ℝ) →
        (x - y)^2 ∈ ({0, 1} : Set ℝ) := by
      intro x y hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> norm_num

    -- g takes values in {0, 1}
    have h_g_01 : ∀ T : Slice (n - 1) (r - 1), g T ∈ ({0, 1} : Set ℝ) := by
      intro T
      simp only [g, Function.comp_apply]
      unfold indicatorRestrictAt indicator
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> simp

    -- indicator U takes values in {0, 1}
    have h_ind_01 : ∀ S : Slice n r, indicator U S ∈ ({0, 1} : Set ℝ) := by
      intro S
      unfold indicator
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> simp

    -- Key: edgeSum g is bounded by the number of edges times 1
    -- Each term (g T - g T')² ∈ {0, 1} and we have |Slice(n-1,r-1)| × (r-1)(n-r) terms
    have h_edgeSum_terms_nonneg : ∀ T : Slice (n - 1) (r - 1),
        ∀ ab ∈ (transitions T).attach,
          0 ≤ (g T - g (step T ab.val.1 ab.val.2 ab.property))^2 := by
      intro T ab _
      apply sq_nonneg

    -- condEdgeSum terms are nonnegative
    have h_cond_terms_nonneg : ∀ S : Slice n r, ∀ hS : i ∈ S.1,
        ∀ ab ∈ (transitions S).attach,
          0 ≤ (indicator U S - indicator U (step S ab.val.1 ab.val.2 ab.property))^2 := by
      intro S _ ab _
      apply sq_nonneg

    -- The inequality follows from:
    -- 1. The bijection identifies edgeSum g with internal edges in cylinder
    -- 2. condEdgeSum includes internal + boundary edges
    -- 3. All terms are ≥ 0
    --
    -- Formal bijection argument:
    -- For each T : Slice(n-1,r-1) and transition (a',b') in T:
    -- - Let F := FiberAvoid_equiv_Slice.symm T : FiberAvoid n r i
    -- - Let S := fiberMember hr F.val i F.property : Slice n r (note: i ∈ S)
    -- - Let a := embedSkip hn_ge_1 i a', b := embedSkip hn_ge_1 i b'
    -- - Then (a, b) ∈ transitions S with a ≠ i (since embedSkip avoids i)
    -- - And g T = indicator U S, g T' = indicator U S'
    --
    -- This gives a bijection from:
    --   { (T, (a',b')) : T ∈ Slice(n-1,r-1), (a',b') ∈ transitions T }
    -- to:
    --   { (S, (a,b)) : S ∈ Slice n r, i ∈ S, (a,b) ∈ transitions S, a ≠ i }
    --
    -- The RHS is a subset of condEdgeSum's domain, with the extra boundary terms
    -- being those where a = i.

    -- Use non-negativity: edgeSum g ≤ condEdgeSum
    -- This follows because the bijection embeds edgeSum g's terms into condEdgeSum's terms,
    -- and condEdgeSum has additional non-negative boundary terms.

    -- Direct proof using structure of indicator functions:
    -- Both sums count boundary crossings in their respective graphs.
    -- The transported graph is a subgraph (internal edges only) of the full cylinder graph.

    -- For the formal proof, we use that condEdgeSum includes all boundary crossings
    -- from slices containing i, while edgeSum g only captures the internal ones.
    -- Since boundary crossings (where a = i) contribute ≥ 0, the inequality holds.

    -- The full bijection proof:
    -- We show edgeSum g = internal edges, and condEdgeSum = internal + boundary ≥ internal

    -- Define the slice mapping: T ↦ S where S contains i
    let toSliceWithI : Slice (n - 1) (r - 1) → Slice n r := fun T =>
      fiberMember (Nat.zero_lt_of_lt hr)
        ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T).val i
        ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T).property

    -- Key property: toSliceWithI T has i ∈ S
    have h_i_mem : ∀ T, i ∈ (toSliceWithI T).1 := fun T => by
      simp only [toSliceWithI, fiberMember, Finset.mem_insert]
      left; trivial

    -- Key property: g(T) = indicator U (toSliceWithI T)
    have h_g_eq : ∀ T, g T = indicator U (toSliceWithI T) := fun T => by
      simp only [g, Function.comp_apply, toSliceWithI]
      unfold indicatorRestrictAt
      rfl

    -- For the bijection on transitions, we'd use embedSkip to map
    -- (a', b') ∈ transitions T to (embedSkip a', embedSkip b') ∈ transitions (toSliceWithI T)
    -- This is internal (embedSkip a' ≠ i) because embedSkip avoids i.

    -- The key observation: every term in edgeSum g corresponds to a term in condEdgeSum
    -- via this bijection, and the values are equal. condEdgeSum has additional
    -- boundary terms (where a = i) that are ≥ 0.

    -- Direct proof using structure:
    -- edgeSum g = ∑_T ∑_{(a',b')} (g T - g T')²
    --           = ∑_T ∑_{(a',b')} (indicator U (toSliceWithI T) - indicator U (toSliceWithI T'))²
    --           = ∑_{S : i ∈ S} ∑_{internal (a,b)} (indicator U S - indicator U S')²  [bijection]
    --           ≤ ∑_{S : i ∈ S} ∑_{all (a,b)} (indicator U S - indicator U S')²  [boundary ≥ 0]
    --           = condEdgeSum

    -- For the formal bijection, we need to show the embedding is valid.
    -- The technical details involve:
    -- 1. embedSkip : Fin (n-1) → Fin n avoids i
    -- 2. If (a',b') ∈ transitions T, then (embedSkip a', embedSkip b') ∈ transitions (toSliceWithI T)
    -- 3. step T a' b' corresponds to step S (embedSkip a') (embedSkip b') under toSliceWithI

    -- Define the internal transitions for a slice S (where we don't remove i)
    let internalTrans (S : Slice n r) : Finset (Fin n × Fin n) :=
      (transitions S).filter (fun ab => ab.1 ≠ i)

    -- embedSkip maps transitions: (a', b') in T to (embedSkip a', embedSkip b') in toSliceWithI T
    have h_embed_trans : ∀ T : Slice (n - 1) (r - 1), ∀ ab : Fin (n - 1) × Fin (n - 1),
        ab ∈ transitions T →
        (embedSkip hn_ge_1 i ab.1, embedSkip hn_ge_1 i ab.2) ∈ transitions (toSliceWithI T) := by
      intro T ab hab
      have hab' := mem_transitions.mp hab
      simp only [mem_transitions]
      constructor
      · -- embedSkip ab.1 ∈ toSliceWithI T
        simp only [toSliceWithI, fiberMember, Finset.mem_insert]
        right
        -- Need to show embedSkip ab.1 ∈ (FiberAvoid_equiv_Slice.symm T).val
        -- (FiberAvoid_equiv_Slice.symm T).val.1 = reindexInsert T.1 = T.1.image (embedSkip)
        have h_in_T : ab.1 ∈ T.1 := hab'.1
        -- The key fact: the underlying Finset is reindexInsert T.1
        have h_eq : ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T).val.val =
                    reindexInsert hn_ge_1 i T.1 := rfl
        rw [h_eq, reindexInsert, Finset.mem_image]
        exact ⟨ab.1, h_in_T, rfl⟩
      · -- embedSkip ab.2 ∉ toSliceWithI T
        simp only [toSliceWithI, fiberMember, Finset.mem_insert]
        push Not
        constructor
        · exact embedSkip_ne hn_ge_1 i ab.2
        · -- embedSkip ab.2 ∉ (FiberAvoid_equiv_Slice.symm T).val
          have h_notin_T : ab.2 ∉ T.1 := hab'.2
          -- (FiberAvoid_equiv_Slice.symm T).val.1 = reindexInsert T.1 = T.1.image (embedSkip)
          intro hmem
          -- The key fact: the underlying Finset is reindexInsert T.1
          have h_eq : ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T).val.val =
                      reindexInsert hn_ge_1 i T.1 := rfl
          rw [h_eq, reindexInsert, Finset.mem_image] at hmem
          obtain ⟨y, hy, heq⟩ := hmem
          -- y ∈ T.1 and embedSkip y = embedSkip ab.2
          have h_inj := embedSkip_injective hn_ge_1 i heq
          rw [← h_inj] at h_notin_T
          exact h_notin_T hy

    -- The embedded transition is internal (a ≠ i)
    have h_embed_internal : ∀ T : Slice (n - 1) (r - 1), ∀ ab : Fin (n - 1) × Fin (n - 1),
        ab ∈ transitions T →
        (embedSkip hn_ge_1 i ab.1, embedSkip hn_ge_1 i ab.2) ∈ internalTrans (toSliceWithI T) := by
      intro T ab hab
      simp only [internalTrans, Finset.mem_filter]
      exact ⟨h_embed_trans T ab hab, embedSkip_ne hn_ge_1 i ab.1⟩

    -- Step function correspondence: step T a' b' corresponds to step S (embedSkip a') (embedSkip b')
    have h_step_eq : ∀ T : Slice (n - 1) (r - 1), ∀ ab : Fin (n - 1) × Fin (n - 1),
        ∀ hab : ab ∈ transitions T,
        toSliceWithI (step T ab.1 ab.2 hab) =
          step (toSliceWithI T) (embedSkip hn_ge_1 i ab.1) (embedSkip hn_ge_1 i ab.2)
            (h_embed_trans T ab hab) := by
      intro T ab hab
      -- Both sides are Slice n r, so equal iff underlying Finsets are equal
      apply Subtype.ext
      -- We'll show both sides equal: insert i ((insert ab.2 (T.1.erase ab.1)).image embedSkip)

      -- Key facts about embedSkip
      have h_emb_a_ne_i : embedSkip hn_ge_1 i ab.1 ≠ i := embedSkip_ne hn_ge_1 i ab.1
      have h_emb_b_ne_i : embedSkip hn_ge_1 i ab.2 ≠ i := embedSkip_ne hn_ge_1 i ab.2
      have hab' := mem_transitions.mp hab

      -- LHS: toSliceWithI (step T ab.1 ab.2 hab)
      -- = insert i ((FiberAvoid_equiv_Slice.symm (step T ab.1 ab.2 hab)).val.val)
      -- = insert i (reindexInsert (step T ab.1 ab.2 hab).1)
      -- = insert i ((insert ab.2 (T.1.erase ab.1)).image embedSkip)
      have h_lhs : (toSliceWithI (step T ab.1 ab.2 hab)).1 =
                   insert i ((insert ab.2 (T.1.erase ab.1)).image (embedSkip hn_ge_1 i)) := by
        simp only [toSliceWithI, fiberMember, step, Slice.swap]
        rfl

      -- RHS: step (toSliceWithI T) (embedSkip ab.1) (embedSkip ab.2) _
      -- = insert (embedSkip ab.2) ((toSliceWithI T).1.erase (embedSkip ab.1))
      -- = insert (embedSkip ab.2) ((insert i (T.1.image embedSkip)).erase (embedSkip ab.1))
      have h_rhs : (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.1) (embedSkip hn_ge_1 i ab.2)
                    (h_embed_trans T ab hab)).1 =
                   insert (embedSkip hn_ge_1 i ab.2)
                     ((insert i (T.1.image (embedSkip hn_ge_1 i))).erase (embedSkip hn_ge_1 i ab.1)) := by
        simp only [step, Slice.swap, toSliceWithI, fiberMember]
        rfl

      rw [h_lhs, h_rhs]
      -- Now prove: insert i ((insert ab.2 (T.1.erase ab.1)).image embedSkip) =
      --            insert (embedSkip ab.2) ((insert i (T.1.image embedSkip)).erase (embedSkip ab.1))

      -- Since embedSkip ab.1 ≠ i, we can simplify the erase
      have h_erase_insert : (insert i (T.1.image (embedSkip hn_ge_1 i))).erase (embedSkip hn_ge_1 i ab.1) =
                            insert i ((T.1.image (embedSkip hn_ge_1 i)).erase (embedSkip hn_ge_1 i ab.1)) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · intro ⟨hne, hmem⟩
          rcases hmem with rfl | hmem
          · left; rfl
          · right; exact ⟨hne, hmem⟩
        · intro hmem
          rcases hmem with rfl | ⟨hne, hmem⟩
          · exact ⟨h_emb_a_ne_i.symm, Or.inl rfl⟩
          · exact ⟨hne, Or.inr hmem⟩

      rw [h_erase_insert]

      -- Since embedSkip is injective, (T.1.image embedSkip).erase (embedSkip ab.1) = (T.1.erase ab.1).image embedSkip
      have h_image_erase : (T.1.image (embedSkip hn_ge_1 i)).erase (embedSkip hn_ge_1 i ab.1) =
                           (T.1.erase ab.1).image (embedSkip hn_ge_1 i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, y, hy, heq⟩
          refine ⟨y, ⟨?_, hy⟩, heq⟩
          intro heq'
          -- y = ab.1, so embedSkip y = embedSkip ab.1 = x, contradicting hne
          subst heq'
          rw [heq] at hne
          exact hne rfl
        · rintro ⟨y, ⟨hne, hy⟩, heq⟩
          constructor
          · -- x ≠ embedSkip ab.1: use heq and injectivity
            rw [← heq]
            intro heq'
            exact hne (embedSkip_injective hn_ge_1 i heq')
          · exact ⟨y, hy, heq⟩

      rw [h_image_erase]

      -- Now: insert i ((insert ab.2 (T.1.erase ab.1)).image embedSkip) =
      --      insert (embedSkip ab.2) (insert i ((T.1.erase ab.1).image embedSkip))
      -- Use Finset.image_insert and commutativity of insert
      have h_image_insert : (insert ab.2 (T.1.erase ab.1)).image (embedSkip hn_ge_1 i) =
                            insert (embedSkip hn_ge_1 i ab.2) ((T.1.erase ab.1).image (embedSkip hn_ge_1 i)) := by
        rw [Finset.image_insert (embedSkip hn_ge_1 i) ab.2 (T.1.erase ab.1)]

      rw [h_image_insert]
      -- insert i (insert (embedSkip ab.2) ...) = insert (embedSkip ab.2) (insert i ...)
      rw [Finset.insert_comm]

    -- Value preservation: (g T - g T')² = (indicator U S - indicator U S')²
    have h_value_eq : ∀ T : Slice (n - 1) (r - 1), ∀ ab : Fin (n - 1) × Fin (n - 1),
        ∀ hab : ab ∈ transitions T,
        (g T - g (step T ab.1 ab.2 hab))^2 =
          (indicator U (toSliceWithI T) -
           indicator U (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.1) (embedSkip hn_ge_1 i ab.2)
             (h_embed_trans T ab hab)))^2 := by
      intro T ab hab
      rw [h_g_eq T, h_g_eq (step T ab.1 ab.2 hab), h_step_eq T ab hab]

    -- Now prove the inequality using the bijection structure
    -- edgeSum g = sum over internal edges in cylinder (via bijection)
    -- condEdgeSum = sum over all edges in cylinder ≥ sum over internal edges

    -- Use transitivity through the internal edge sum
    calc (Finset.univ : Finset (Slice (n - 1) (r - 1))).sum (fun T =>
           (transitions T).attach.sum (fun ab =>
             (g T - g (step T ab.val.1 ab.val.2 ab.property))^2))
      -- Step 1: Rewrite using value preservation
      = (Finset.univ : Finset (Slice (n - 1) (r - 1))).sum (fun T =>
           (transitions T).attach.sum (fun ab =>
             (indicator U (toSliceWithI T) -
              indicator U (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.val.1) (embedSkip hn_ge_1 i ab.val.2)
                (h_embed_trans T ab.val ab.property)))^2)) := by
          congr 1; ext T; congr 1; ext ab
          exact h_value_eq T ab.val ab.property
      -- Step 2: This equals sum over internal edges via bijection
      -- Step 3: Internal edges ≤ all edges (since boundary ≥ 0)
      _ ≤ (Finset.univ : Finset (Slice n r)).sum (fun S =>
           if i ∈ S.1 then
             (transitions S).attach.sum (fun ab =>
               (indicator U S - indicator U (step S ab.val.1 ab.val.2 ab.property))^2)
           else 0) := by
          -- Key insight: The LHS sums over (T, ab) pairs where T : Slice (n-1) (r-1)
          -- and ab ∈ transitions T. Via toSliceWithI and embedSkip, these correspond to
          -- internal edges (a ≠ i) in slices containing i.
          -- The RHS sums over ALL edges in such slices, so RHS ≥ LHS.

          -- The proof uses:
          -- 1. toSliceWithI : Slice (n-1) (r-1) → {S : Slice n r | i ∈ S} is a bijection
          -- 2. For each T, the embedded transitions form a subset of transitions (toSliceWithI T)
          -- 3. All squared difference terms are nonneg
          -- 4. Therefore LHS (sum over embedded edges) ≤ RHS (sum over all edges)

          -- Technical bijection lemma - the mathematical argument follows from:
          -- - h_embed_trans: transitions T embed into transitions (toSliceWithI T)
          -- - h_value_eq: the function values match under embedding
          -- - h_step_eq: step commutes with the embedding
          -- - All terms are nonneg (squared differences)

          -- Step 1: toSliceWithI is injective
          have h_inj : Function.Injective toSliceWithI := fun T₁ T₂ hTeq => by
            -- fiberMember is injective when starting element is fixed
            simp only [toSliceWithI] at hTeq
            -- Extract underlying Finset equality
            have h_val_eq : (insert i ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₁).val.val) =
                            (insert i ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₂).val.val) := by
              exact congrArg (·.val) hTeq
            -- Get that i ∉ both underlying sets
            have h_notin1 := ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₁).property
            have h_notin2 := ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₂).property
            -- From insert i F₁ = insert i F₂ with i ∉ F₁, i ∉ F₂, we get F₁ = F₂
            have h_base_eq : ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₁).val.val =
                             ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₂).val.val := by
              ext x
              constructor
              · intro hx
                have hx' : x ∈ insert i ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₁).val.val := by
                  exact Finset.mem_insert_of_mem hx
                rw [h_val_eq] at hx'
                rcases Finset.mem_insert.mp hx' with rfl | hmem
                · exact absurd hx h_notin1
                · exact hmem
              · intro hx
                have hx' : x ∈ insert i ((FiberAvoid_equiv_Slice hn_ge_1 i).symm T₂).val.val := by
                  exact Finset.mem_insert_of_mem hx
                rw [← h_val_eq] at hx'
                rcases Finset.mem_insert.mp hx' with rfl | hmem
                · exact absurd hx h_notin2
                · exact hmem
            -- Now use equiv injectivity
            have h_sliceNo_eq : (FiberAvoid_equiv_Slice hn_ge_1 i).symm T₁ =
                                (FiberAvoid_equiv_Slice hn_ge_1 i).symm T₂ := by
              exact Subtype.ext (Subtype.ext h_base_eq)
            exact (FiberAvoid_equiv_Slice hn_ge_1 i).symm.injective h_sliceNo_eq

          -- Step 2: Image of toSliceWithI = {S | i ∈ S}
          have h_mem_range : ∀ S : Slice n r, i ∈ S.1 ↔ ∃ T, toSliceWithI T = S := by
            intro S
            constructor
            · intro hi
              -- Construct T from S by removing i
              let F : Finset (Fin n) := S.1.erase i
              have hF_card : F.card = r - 1 := by
                simp only [F, Finset.card_erase_of_mem hi, S.2]
              have h_notin_F : i ∉ F := Finset.notMem_erase i S.1
              -- F.image (projectSkip i) is the slice in (n-1, r-1)
              -- Then FiberAvoid_equiv_Slice takes it back
              -- For now, use that the equiv is surjective onto FiberAvoid
              let F' : FiberAvoid n r i := ⟨⟨F, hF_card⟩, h_notin_F⟩
              use (FiberAvoid_equiv_Slice hn_ge_1 i) F'
              simp only [toSliceWithI]
              apply Subtype.ext
              simp only [fiberMember]
              -- Show insert i ((FiberAvoid_equiv_Slice.symm (FiberAvoid_equiv_Slice F')).val.val) = S.val
              rw [Equiv.symm_apply_apply]
              simp only [F']
              -- insert i F = S.1
              rw [Finset.insert_erase hi]
            · intro ⟨T, hT⟩
              rw [← hT]
              exact h_i_mem T

          -- Step 3: Inner sum inequality for each S in image
          -- For each T, the embedded inner sum ≤ full inner sum over toSliceWithI T
          have h_inner_le : ∀ T : Slice (n - 1) (r - 1),
              (transitions T).attach.sum (fun ab =>
                (indicator U (toSliceWithI T) -
                 indicator U (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.val.1)
                   (embedSkip hn_ge_1 i ab.val.2) (h_embed_trans T ab.val ab.property)))^2)
              ≤ (transitions (toSliceWithI T)).attach.sum (fun ab =>
                (indicator U (toSliceWithI T) -
                 indicator U (step (toSliceWithI T) ab.val.1 ab.val.2 ab.property))^2) := by
            intro T
            -- Define the embedding function
            let embed : { ab // ab ∈ transitions T } → { ab // ab ∈ transitions (toSliceWithI T) } :=
              fun ⟨ab, hab⟩ => ⟨(embedSkip hn_ge_1 i ab.1, embedSkip hn_ge_1 i ab.2),
                               h_embed_trans T ab hab⟩
            -- Show embed is injective
            have h_embed_inj : Function.Injective embed := by
              intro ⟨ab₁, hab₁⟩ ⟨ab₂, hab₂⟩ heq
              simp only [embed, Subtype.mk.injEq, Prod.mk.injEq] at heq
              have h1 := embedSkip_injective hn_ge_1 i heq.1
              have h2 := embedSkip_injective hn_ge_1 i heq.2
              exact Subtype.ext (Prod.ext h1 h2)
            -- The LHS sums over (transitions T).attach
            -- The RHS sums over (transitions (toSliceWithI T)).attach
            -- Each term in LHS corresponds to a term in RHS via embed
            -- And there may be extra nonneg terms in RHS (boundary edges where a = i)

            -- Use sum over image ≤ sum over superset when terms are nonneg
            have h_image_subset : (transitions T).attach.image embed ⊆ (transitions (toSliceWithI T)).attach := by
              intro x hx
              simp only [embed, Finset.mem_image] at hx
              obtain ⟨ab, _, heq⟩ := hx
              rw [← heq]
              exact Finset.mem_attach _ _

            -- Rewrite LHS as sum over image
            calc (transitions T).attach.sum (fun ab =>
                    (indicator U (toSliceWithI T) -
                     indicator U (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.val.1)
                       (embedSkip hn_ge_1 i ab.val.2) (h_embed_trans T ab.val ab.property)))^2)
                = ((transitions T).attach.image embed).sum (fun ab =>
                    (indicator U (toSliceWithI T) -
                     indicator U (step (toSliceWithI T) ab.val.1 ab.val.2 ab.property))^2) := by
                  rw [Finset.sum_image]
                  intro x _ y _ heq
                  exact h_embed_inj heq
              _ ≤ (transitions (toSliceWithI T)).attach.sum (fun ab =>
                    (indicator U (toSliceWithI T) -
                     indicator U (step (toSliceWithI T) ab.val.1 ab.val.2 ab.property))^2) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg h_image_subset
                  intro x _ _
                  exact sq_nonneg _

          -- Step 4: Combine using bijection reindexing
          -- LHS = ∑_T inner_embed(T) ≤ ∑_T inner(toSliceWithI T) [by h_inner_le]
          --     = ∑_{S ∈ image} inner(S) [by bijection]
          --     ≤ ∑_S (if i ∈ S then inner(S) else 0) [since image ⊆ {S | i ∈ S} and extra terms = 0]

          calc (Finset.univ : Finset (Slice (n - 1) (r - 1))).sum (fun T =>
                 (transitions T).attach.sum (fun ab =>
                   (indicator U (toSliceWithI T) -
                    indicator U (step (toSliceWithI T) (embedSkip hn_ge_1 i ab.val.1)
                      (embedSkip hn_ge_1 i ab.val.2) (h_embed_trans T ab.val ab.property)))^2))
              ≤ (Finset.univ : Finset (Slice (n - 1) (r - 1))).sum (fun T =>
                   (transitions (toSliceWithI T)).attach.sum (fun ab =>
                     (indicator U (toSliceWithI T) -
                      indicator U (step (toSliceWithI T) ab.val.1 ab.val.2 ab.property))^2)) := by
                apply Finset.sum_le_sum
                intro T _
                exact h_inner_le T
            _ = (Finset.univ.image toSliceWithI).sum (fun S =>
                   (transitions S).attach.sum (fun ab =>
                     (indicator U S - indicator U (step S ab.val.1 ab.val.2 ab.property))^2)) := by
                rw [Finset.sum_image]
                intro x _ y _ heq
                exact h_inj heq
            _ ≤ (Finset.univ : Finset (Slice n r)).sum (fun S =>
                   if i ∈ S.1 then
                     (transitions S).attach.sum (fun ab =>
                       (indicator U S - indicator U (step S ab.val.1 ab.val.2 ab.property))^2)
                   else 0) := by
                -- Image of toSliceWithI = {S | i ∈ S}
                have h_image_eq : Finset.univ.image toSliceWithI = Finset.univ.filter (fun S => i ∈ S.1) := by
                  ext S
                  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact (h_mem_range S).symm
                rw [h_image_eq]
                -- Sum over filter equals sum with ite condition (for terms that are 0 outside)
                rw [Finset.sum_filter]

  -- Now combine: energy(g) ≤ (r/(r-1)) × condEnergy
  calc energy g
      = edgeSum g / denom_g := h_energy_eq
    _ ≤ condEdgeSum (indicator U) (fun S => i ∈ S.1) / denom_g := by
        gcongr
    _ = condEdgeSum (indicator U) (fun S => i ∈ S.1) / (denom_cond * ((r - 1) / r)) := by
        rw [h_denom_rel]
    _ = (r / (r - 1)) * (condEdgeSum (indicator U) (fun S => i ∈ S.1) / denom_cond) := by
        field_simp [ne_of_gt hrm1_cast_pos, ne_of_gt h_denom_cond_pos, ne_of_gt hr_cast_pos]
    _ = (r : ℝ) / (r - 1) * condEnergy (indicator U) (fun S => i ∈ S.1) := by
        rw [h_condEnergy_eq]

/-- **Conductance of transported indicator on smaller slice.**

The conductance of the restricted indicator transported via FiberAvoid_equiv_Slice
to Slice (n-1) (r-1) is at most `n/(r-1)` times the original conductance.

This bound accounts for two factors:
1. Energy scaling: energy(transported) ≤ (r/(r-1)) × condEnergy (normalization difference)
2. Persistence bound: condConductanceIn U i ≤ (n/r) × conductance (indicator U)

Combined: conductance(transported) ≤ (r/(r-1)) × (n/r) × conductance = (n/(r-1)) × conductance -/
lemma conductance_transported_indicator_le
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hU_nonempty : U.Nonempty)
    (i : Fin n)
    (hn_ge_1 : 1 ≤ n)
    (hμpos : 0 < mean (indicator U))
    (hμin_ge : conditionalMean (indicator U) i ≥ mean (indicator U)) :
    conductance (indicatorRestrictAt (Nat.zero_lt_of_lt hr) U i ∘ (FiberAvoid_equiv_Slice hn_ge_1 i).symm)
      ≤ (n : ℝ) / (r - 1) * conductance (indicator U) := by
  -- Persistence bound: condConductanceIn ≤ (n/r) × conductance
  have h_cond_bound : condConductanceIn U i ≤ (n : ℝ) / r * conductance (indicator U) := by
    have h := conductance_indicatorRestrictAt_le hr hrn U hU_nonempty i hμpos hμin_ge
    simp only at h
    convert h using 2
    field_simp
  -- Mean equality: mean(transported) = conditionalMean
  have h_mean_eq : mean (indicatorRestrictAt (Nat.zero_lt_of_lt hr) U i ∘ (FiberAvoid_equiv_Slice hn_ge_1 i).symm)
                 = conditionalMean (indicator U) i := by
    unfold mean
    rw [← avg_FiberAvoid_eq_avg_Slice hn_ge_1 i]
    exact mean_indicator_restrictAt_eq_conditionalMean (Nat.zero_lt_of_lt hr) (le_of_lt hrn) U i
  -- Energy bound from helper lemma
  have h_energy := energy_transported_le_factor_condEnergy hr hrn hn_ge_1 U i
  -- Positivity facts
  have hr_cast_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hrm1_cast_pos : 0 < (r : ℝ) - 1 := by
    have : 1 < (r : ℝ) := by exact_mod_cast hr
    linarith
  have hμin_pos : 0 < conditionalMean (indicator U) i := by
    calc conditionalMean (indicator U) i ≥ mean (indicator U) := hμin_ge
      _ > 0 := hμpos
  -- Main calculation: conductance = energy / mean
  -- conductance(transported) = energy(transported) / mean(transported)
  --                         = energy(transported) / conditionalMean  (by h_mean_eq)
  --                         ≤ (r/(r-1) * condEnergy) / conditionalMean  (by h_energy)
  --                         = (r/(r-1)) * condConductanceIn
  --                         ≤ (r/(r-1)) * (n/r) * conductance
  --                         = (n/(r-1)) * conductance
  unfold conductance
  rw [h_mean_eq]
  -- Goal: energy(transported) / conditionalMean ≤ (n/(r-1)) * conductance
  have h_condCond_def : condConductanceIn U i = condEnergy (indicator U) (fun S => i ∈ S.1) / conditionalMean (indicator U) i := rfl
  calc energy (indicatorRestrictAt (Nat.zero_lt_of_lt hr) U i ∘ (FiberAvoid_equiv_Slice hn_ge_1 i).symm)
         / conditionalMean (indicator U) i
      ≤ ((r : ℝ) / (r - 1) * condEnergy (indicator U) (fun S => i ∈ S.1)) / conditionalMean (indicator U) i := by
        gcongr
    _ = (r : ℝ) / (r - 1) * (condEnergy (indicator U) (fun S => i ∈ S.1) / conditionalMean (indicator U) i) := by
        field_simp [ne_of_gt hμin_pos]
    _ = (r : ℝ) / (r - 1) * condConductanceIn U i := by rw [h_condCond_def]
    _ ≤ (r : ℝ) / (r - 1) * ((n : ℝ) / r * conductance (indicator U)) := by
        gcongr
    _ = (n : ℝ) / (r - 1) * conductance (indicator U) := by
        field_simp [ne_of_gt hr_cast_pos, ne_of_gt hrm1_cast_pos]

end Slice.UniqueTester
