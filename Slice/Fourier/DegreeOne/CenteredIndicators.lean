import Slice.CoordIndicator
import Slice.Fourier.DegreeSubspaceDim
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Centered coordinate indicators and the degree-one subspace

The centered coordinate indicators `ψ_i(S) = 1_{i ∈ S} - k/m` on `Slice m k`: their squares and
products with monomials, the linear relation `∑_i ψ_i = 0`, the fact that it is the only one up
to scaling (`centeredCoordIndicator_linearComb_eq_zero_iff`), and hence that
`degreeSubspace m k 1 = span {ψ_i}` has dimension `m - 1` when `0 < k < m`
(`finrank_span_centeredCoordIndicator`). The file also records
`finrank (U ⊔ V) = finrank U + finrank V` for finite-dimensional `U`, `V` with `U ⊓ V = ⊥`
(`finrank_sup_of_disjoint`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]
/-! ### Dimension of sums of disjoint subspaces -/

/-- Finite-dimensionality of a real submodule `U`, written with `@FiniteDimensional` and explicit
instance arguments: the plain form `FiniteDimensional ℝ ↥U` can get stuck synthesizing the
implicit `Module` instance. -/
abbrev FiniteDimensionalRealSubmodule {M : Type*} [AddCommGroup M] [Module ℝ M]
    (U : Submodule ℝ M) : Prop :=
  @FiniteDimensional ℝ (↥U)
    (by infer_instance : DivisionRing ℝ)
    (by infer_instance : AddCommGroup (↥U))
    (by infer_instance : Module ℝ (↥U))

/-- If `U ⊓ V = ⊥` and both are finite-dimensional, then
`finrank (U ⊔ V) = finrank U + finrank V`; a special case of
`Submodule.finrank_sup_add_finrank_inf_eq`. -/
lemma finrank_sup_of_disjoint {M : Type*} [AddCommGroup M] [Module ℝ M]
    (U V : Submodule ℝ M)
    (hU : FiniteDimensionalRealSubmodule U) (hV : FiniteDimensionalRealSubmodule V)
    (h : U ⊓ V = ⊥) :
    Module.finrank ℝ ↥(U ⊔ V) = Module.finrank ℝ ↥U + Module.finrank ℝ ↥V := by
  classical
  -- Bring the finite-dimensionality assumptions into typeclass search for the lemma we use below.
  let : FiniteDimensionalRealSubmodule U := hU
  let : FiniteDimensionalRealSubmodule V := hV
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [h, finrank_bot] at this
  omega

/-- The monomial of a singleton {i} equals the centered coordinate indicator ψ_i. -/
lemma monomial_singleton (m k : ℕ) (i : Fin m) :
    monomial ({i} : Finset (Fin m)) = (centeredCoordIndicator i : Slice m k → ℝ) := by
  ext S
  simp only [monomial, Finset.prod_singleton]

/-- The degree-one monomials are exactly the centered coordinate indicators `ψ_i`. -/
lemma monomialSet_one (m k : ℕ) :
    monomialSet m k 1 = Set.range (fun i : Fin m => (centeredCoordIndicator i : Slice m k → ℝ)) := by
  ext f
  simp only [monomialSet, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro ⟨I, hI_card, hf⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_card
    exact ⟨i, by rw [hf, hi, monomial_singleton]⟩
  · intro ⟨i, hf⟩
    exact ⟨{i}, Finset.card_singleton i, by rw [← hf, monomial_singleton]⟩

/-- The centered coordinate indicators ψ_i are linearly dependent: ∑_i ψ_i = 0. -/
lemma centeredCoordIndicator_linearDep (m k : ℕ) :
    ∑ i : Fin m, (centeredCoordIndicator i : Slice m k → ℝ) = 0 := by
  ext S
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact sum_centeredCoordIndicator_eq_zero S

/-- The degree-1 subspace is spanned by the centered coordinate indicators. -/
lemma degreeSubspace_one_eq (m k : ℕ) :
    degreeSubspace m k 1 = Submodule.span ℝ (Set.range (fun i : Fin m =>
        (centeredCoordIndicator i : Slice m k → ℝ))) := by
  unfold degreeSubspace
  congr 1
  exact monomialSet_one m k

/-- The square of a centered coordinate indicator:
`ψ_i² = (1 - 2k/m) ψ_i + (k/m)(1 - k/m) · 1`.

Since `ψ_i = 1_{i∈S} - k/m`,
`ψ_i² = (1 - 2k/m)·1_{i∈S} + (k/m)² = (1 - 2k/m)·(ψ_i + k/m) + (k/m)²
     = (1 - 2k/m)·ψ_i + (k/m)(1 - k/m)`. -/
lemma centeredCoordIndicator_sq (m k : ℕ) (i : Fin m) :
    (fun S : Slice m k => (centeredCoordIndicator i S : ℝ) ^ 2) =
    (1 - 2 * (k : ℝ) / (m : ℝ)) • (centeredCoordIndicator i : Slice m k → ℝ) +
    (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ))) • (fun _ : Slice m k => (1 : ℝ)) := by
  ext S
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold centeredCoordIndicator coordIndicator
  simp only [mul_one]
  by_cases hi : i ∈ (S : Finset (Fin m))
  · simp only [hi, ↓reduceIte]
    ring
  · simp only [hi, ↓reduceIte]
    ring

/-- Multiplying ψ_i by monomial J when i ∉ J gives monomial (J ∪ {i}). -/
lemma centeredCoordIndicator_mul_monomial_disjoint (m k : ℕ) (i : Fin m) (J : Finset (Fin m))
    (hi : i ∉ J) :
    (fun S : Slice m k => centeredCoordIndicator i S * monomial J S) =
    (monomial (J.cons i hi) : Slice m k → ℝ) := by
  ext S
  simp only [monomial, Finset.prod_cons]

/-- Multiplying ψ_i by monomial J when i ∈ J gives ψ_i² · monomial (J \ {i}). -/
lemma centeredCoordIndicator_mul_monomial_mem (m k : ℕ) (i : Fin m) (J : Finset (Fin m))
    (hi : i ∈ J) :
    (fun S : Slice m k => centeredCoordIndicator i S * monomial J S) =
    (fun S : Slice m k => (centeredCoordIndicator i S) ^ 2 * monomial (J.erase i) S) := by
  ext S
  simp only [monomial]
  have h : J = (J.erase i).cons i (Finset.notMem_erase i J) := by
    ext x
    simp only [Finset.mem_cons, Finset.mem_erase, ne_eq]
    constructor
    · intro hx
      by_cases hxi : x = i
      · left; exact hxi
      · right; exact ⟨hxi, hx⟩
    · intro hx
      rcases hx with rfl | ⟨_, hx⟩
      · exact hi
      · exact hx
  conv_lhs => rw [h, Finset.prod_cons]
  ring

/-- For a `d`-subset `J`,
`∑_{i ∉ J} ψ_i · monomial J
  = -d (1 - 2k/m) · monomial J - (k/m)(1 - k/m) · ∑_{j ∈ J} monomial (J \ {j})`.

From `∑_i ψ_i = 0` one gets `∑_{i ∉ J} ψ_i = -∑_{j ∈ J} ψ_j`; multiply by `monomial J` and use
`ψ_j · monomial J = ψ_j² · monomial (J \ {j})` together with `centeredCoordIndicator_sq`.
This expresses a sum of degree-`(d+1)` monomials through degree-`d` and degree-`(d-1)` ones. -/
lemma monomial_extension_relation (m k d : ℕ) (J : Finset (Fin m)) (hJ : J.card = d) :
    ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J),
      (fun S : Slice m k => centeredCoordIndicator i S * monomial J S) =
    -((d : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ))) • (monomial J : Slice m k → ℝ) -
    (((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / (m : ℝ))) •
      ∑ j ∈ J, (monomial (J.erase j) : Slice m k → ℝ) := by
  -- `∑_{i ∉ J} ψ_i = -∑_{j ∈ J} ψ_j`
  have h_sum_zero := centeredCoordIndicator_linearDep m k
  have h_compl : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J),
      (centeredCoordIndicator i : Slice m k → ℝ) =
      -∑ j ∈ J, (centeredCoordIndicator j : Slice m k → ℝ) := by
    have h_split : ∑ i : Fin m, (centeredCoordIndicator i : Slice m k → ℝ) =
        ∑ i ∈ J, (centeredCoordIndicator i : Slice m k → ℝ) +
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J),
          (centeredCoordIndicator i : Slice m k → ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ J))]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    ext S
    simp only [Finset.sum_apply, Pi.neg_apply]
    have hS := congrFun h_sum_zero S
    have hS' := congrFun h_split S
    simp only [Pi.zero_apply, Pi.add_apply, Finset.sum_apply] at hS hS'
    linarith
  ext S
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  -- LHS = ∑_{i ∉ J} ψ_i(S) · monomial(J)(S) = (∑_{i ∉ J} ψ_i(S)) · monomial(J)(S)
  have h_lhs : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J),
      centeredCoordIndicator i S * monomial J S =
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J), centeredCoordIndicator i S) *
        monomial J S := (Finset.sum_mul _ _ _).symm
  -- By h_compl: (∑_{i ∉ J} ψ_i(S)) = -(∑_{j ∈ J} ψ_j(S))
  have h_compl_S : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (· ∉ J),
      centeredCoordIndicator i S = -(∑ j ∈ J, centeredCoordIndicator j S) := by
    have := congrFun h_compl S
    simp only [Finset.sum_apply, Pi.neg_apply] at this
    exact this
  -- For j ∈ J: ψ_j · monomial(J) = ψ_j² · monomial(J \ {j})
  have h_sq : ∀ j ∈ J, centeredCoordIndicator j S * monomial J S =
      (centeredCoordIndicator j S) ^ 2 * monomial (J.erase j) S := by
    intro j hj
    exact congrFun (centeredCoordIndicator_mul_monomial_mem m k j J hj) S
  -- ψ_j² = (1-2k/m)ψ_j + (k/m)(1-k/m)
  have h_sq_formula : ∀ j, (centeredCoordIndicator j S) ^ 2 =
      (1 - 2 * (k : ℝ) / (m : ℝ)) * centeredCoordIndicator j S +
      (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) := by
    intro j
    have := congrFun (centeredCoordIndicator_sq m k j) S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- ψ_j · monomial(J\{j}) = monomial(J) for j ∈ J
  have h_reconstruct : ∀ j ∈ J,
      centeredCoordIndicator j S * monomial (J.erase j) S = monomial J S := by
    intro j hj
    have h_disj := centeredCoordIndicator_mul_monomial_disjoint m k j (J.erase j)
        (Finset.notMem_erase j J)
    have h_eq : (J.erase j).cons j (Finset.notMem_erase j J) = J := by
      ext x
      simp only [Finset.mem_cons, Finset.mem_erase, ne_eq]
      constructor
      · intro hx; rcases hx with rfl | ⟨_, hx⟩ <;> [exact hj; exact hx]
      · intro hx; by_cases hxj : x = j
        · left; exact hxj
        · right; exact ⟨hxj, hx⟩
    rw [congrFun h_disj S, h_eq]
  -- Compute ∑_{j ∈ J} ψ_j(S) · monomial(J)(S)
  have h_expand : ∑ j ∈ J, centeredCoordIndicator j S * monomial J S =
      (d : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) * monomial J S +
      ((k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))) * ∑ j ∈ J, monomial (J.erase j) S := by
    calc ∑ j ∈ J, centeredCoordIndicator j S * monomial J S
        = ∑ j ∈ J, (centeredCoordIndicator j S) ^ 2 * monomial (J.erase j) S := by
          apply Finset.sum_congr rfl; intro j hj; exact h_sq j hj
      _ = ∑ j ∈ J, ((1 - 2 * (k : ℝ) / (m : ℝ)) * centeredCoordIndicator j S +
            (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ))) * monomial (J.erase j) S := by
          apply Finset.sum_congr rfl; intro j _; rw [h_sq_formula j]
      _ = ∑ j ∈ J, ((1 - 2 * (k : ℝ) / (m : ℝ)) * centeredCoordIndicator j S * monomial (J.erase j) S +
            (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * monomial (J.erase j) S) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j ∈ J, (1 - 2 * (k : ℝ) / (m : ℝ)) * centeredCoordIndicator j S * monomial (J.erase j) S +
          ∑ j ∈ J, (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * monomial (J.erase j) S := by
          rw [Finset.sum_add_distrib]
      _ = (1 - 2 * (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, centeredCoordIndicator j S * monomial (J.erase j) S +
          (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, monomial (J.erase j) S := by
          rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      _ = (1 - 2 * (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, monomial J S +
          (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, monomial (J.erase j) S := by
          congr 2; apply Finset.sum_congr rfl; intro j hj; exact h_reconstruct j hj
      _ = (1 - 2 * (k : ℝ) / (m : ℝ)) * (d : ℝ) * monomial J S +
          (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, monomial (J.erase j) S := by
          rw [Finset.sum_const, hJ, nsmul_eq_mul]; ring
      _ = (d : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) * monomial J S +
          (k : ℝ) / (m : ℝ) * (1 - (k : ℝ) / (m : ℝ)) * ∑ j ∈ J, monomial (J.erase j) S := by ring
  rw [h_lhs, h_compl_S, neg_mul]
  have h_sum_mul : (∑ j ∈ J, centeredCoordIndicator j S) * monomial J S =
      ∑ j ∈ J, centeredCoordIndicator j S * monomial J S := Finset.sum_mul _ _ _
  rw [h_sum_mul, h_expand]
  ring

/-- For `0 < k < m`, `∑_i c_i ψ_i = 0` if and only if all the `c_i` are equal.

If `∑_i c_i ψ_i = 0`, then `∑_{i∈S} c_i = (k/m) ∑_i c_i` for every `k`-subset `S`. For
`i ≠ j`, choose a slice `S` containing `j` but not `i`; then `S' = (S \ {j}) ∪ {i}` has the same
sum, which gives `c_i = c_j`. Conversely, equal coefficients give `a ∑_i ψ_i = 0`. -/
lemma centeredCoordIndicator_linearComb_eq_zero_iff (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (c : Fin m → ℝ) :
    (∑ i : Fin m, c i • (centeredCoordIndicator i : Slice m k → ℝ)) = 0 ↔
    ∃ a : ℝ, ∀ i : Fin m, c i = a := by
  constructor
  · intro h_zero
    -- `∑_{ℓ∈S} c_ℓ = (k/m) ∑_ℓ c_ℓ` for every slice `S`
    have h_sum_eq : ∀ S : Slice m k,
        ∑ ℓ ∈ (S : Finset (Fin m)), c ℓ = (k : ℝ) / m * ∑ ℓ : Fin m, c ℓ := by
      intro S
      have h_eval : (∑ i : Fin m, c i • centeredCoordIndicator i) S = (0 : Slice m k → ℝ) S :=
        congrFun h_zero S
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_eval
      unfold centeredCoordIndicator coordIndicator at h_eval
      simp only [mul_sub, mul_ite, mul_one, mul_zero] at h_eval
      have h1 : ∑ ℓ : Fin m, (if ℓ ∈ S.val then c ℓ else 0) = ∑ ℓ ∈ (S : Finset (Fin m)), c ℓ := by
        exact Finset.sum_ite_mem_eq S.val c
      have h2 : ∑ ℓ : Fin m, c ℓ * ((k : ℝ) / m) = (k : ℝ) / m * ∑ ℓ : Fin m, c ℓ := by
        rw [Finset.mul_sum]; congr 1; ext ℓ; ring
      simp only [Finset.sum_sub_distrib] at h_eval
      linarith [h1, h2]
    -- All coefficients are equal, by exchanging coordinates in slices
    by_cases hm : m ≤ 1
    · -- If m ≤ 1, there's at most one coordinate, so trivially all are equal
      interval_cases m
      · exact ⟨0, fun i => Fin.elim0 i⟩
      · exact ⟨c 0, fun i => by fin_cases i; rfl⟩
    · push Not at hm
      -- m ≥ 2, so we can swap coordinates
      have hm_pos : 0 < m := by omega
      suffices h : ∀ i j : Fin m, c i = c j by
        exact ⟨c ⟨0, hm_pos⟩, fun i => h i ⟨0, hm_pos⟩⟩
      intro i j
      by_cases hij : i = j
      · exact congrArg c hij
      · -- A slice `S` with `j ∈ S` and `i ∉ S`
        have h_exists_S : ∃ S : Slice m k, j ∈ (S : Finset (Fin m)) ∧ i ∉ (S : Finset (Fin m)) := by
          -- The set (Fin m \ {i}) has m - 1 elements, and m - 1 ≥ k since k < m
          let univErase := (Finset.univ : Finset (Fin m)).erase i
          have h_card : univErase.card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have h_k_le : k ≤ univErase.card := by omega
          -- j is in this set since i ≠ j
          have hj_mem : j ∈ univErase := by
            simp only [univErase, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
            exact fun h => hij h.symm
          -- Get a k-subset of (univ \ {i})
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h_k_le
          -- If `j ∉ T`, exchange some element of `T` for `j`
          by_cases hj_in_T : j ∈ T
          · exact ⟨⟨T, hT_card⟩, hj_in_T, fun hi => by
              have := hT_sub hi
              simp only [univErase, Finset.mem_erase, Finset.mem_univ, and_true] at this
              exact this rfl⟩
          · -- Since `|T| = k ≥ 1`, `T` is nonempty
            have hT_nonempty : T.Nonempty := Finset.card_pos.mp (hT_card ▸ hk)
            obtain ⟨t, ht_in_T⟩ := hT_nonempty
            -- t ≠ i (since T ⊆ univ \ {i}) and t ≠ j (since j ∉ T)
            have ht_ne_i : t ≠ i := by
              intro h; rw [h] at ht_in_T
              have := hT_sub ht_in_T
              simp only [univErase, Finset.mem_erase, Finset.mem_univ, and_true] at this
              exact this rfl
            have ht_ne_j : t ≠ j := fun h => hj_in_T (h ▸ ht_in_T)
            -- T' = (T \ {t}) ∪ {j} has the same cardinality and j ∈ T', i ∉ T'
            let T' := (T.erase t).cons j (by simp [hj_in_T, Finset.mem_erase])
            have hT'_card : T'.card = k := by
              simp only [T', Finset.card_cons, Finset.card_erase_of_mem ht_in_T, hT_card]
              omega
            refine ⟨⟨T', hT'_card⟩, ?_, ?_⟩
            · simp only [T', Finset.mem_cons, true_or]
            · simp only [T', Finset.mem_cons, Finset.mem_erase]
              push Not
              constructor
              · exact hij
              · intro _ hi_in_T
                have := hT_sub hi_in_T
                simp only [univErase, Finset.mem_erase, Finset.mem_univ, and_true] at this
                exact this rfl
        obtain ⟨S, hj_in_S, hi_not_S⟩ := h_exists_S
        -- Now construct S' = (S \ {j}) ∪ {i}
        let S'_val : Finset (Fin m) := (S.val.erase j).cons i (by
          simp only [Finset.mem_erase]
          intro ⟨_, hi'⟩
          exact hi_not_S hi')
        have hS'_card : S'_val.card = k := by
          simp only [S'_val, Finset.card_cons, Finset.card_erase_of_mem hj_in_S]
          omega
        let S' : Slice m k := ⟨S'_val, hS'_card⟩
        -- Both S and S' have the same sum value (k/m) * ∑ c
        have hS_sum := h_sum_eq S
        have hS'_sum := h_sum_eq S'
        have h_diff : ∑ ℓ ∈ (S' : Finset (Fin m)), c ℓ =
                      ∑ ℓ ∈ (S : Finset (Fin m)), c ℓ - c j + c i := by
          simp only [S', S'_val, Finset.sum_cons]
          have h_erase_sum : ∑ ℓ ∈ S.val.erase j, c ℓ = ∑ ℓ ∈ S.val, c ℓ - c j := by
            rw [← Finset.add_sum_erase S.val c hj_in_S]
            ring
          rw [h_erase_sum]
          ring
        -- From hS_sum and hS'_sum: both equal (k/m) * ∑ c, so they're equal
        have h_eq_sums : ∑ ℓ ∈ (S' : Finset (Fin m)), c ℓ = ∑ ℓ ∈ (S : Finset (Fin m)), c ℓ := by
          rw [hS_sum, hS'_sum]
        -- Combining: ∑ S - c j + c i = ∑ S, so c i = c j
        linarith [h_diff, h_eq_sums]
  · intro ⟨a, ha⟩
    -- If all c_i = a, then ∑ c_i ψ_i = a * ∑ ψ_i = a * 0 = 0
    simp_rw [ha]
    have : ∑ _i : Fin m, a • (centeredCoordIndicator _i : Slice m k → ℝ) =
           a • ∑ i : Fin m, (centeredCoordIndicator i : Slice m k → ℝ) := by
      rw [Finset.smul_sum]
    rw [this, centeredCoordIndicator_linearDep, smul_zero]

/-- For `0 < k < m` (and `1 < m`), the span of `ψ_0, ..., ψ_{m-1}` has dimension `m - 1`.

The map `c ↦ ∑ c_i ψ_i` from `ℝ^m` has image this span and, by
`centeredCoordIndicator_linearComb_eq_zero_iff`, kernel the constant vectors; rank-nullity
gives `m - 1`. -/
lemma finrank_span_centeredCoordIndicator (m k : ℕ) (hk : 0 < k) (hkm : k < m) (hm : 1 < m) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun i : Fin m => (centeredCoordIndicator i : Slice m k → ℝ)))) = m - 1 := by
  -- Define the linear map φ : (Fin m → ℝ) → (Slice m k → ℝ) by φ(c) = ∑ c_i ψ_i
  let φ : (Fin m → ℝ) →ₗ[ℝ] (Slice m k → ℝ) := {
    toFun := fun c => ∑ i : Fin m, c i • (centeredCoordIndicator i : Slice m k → ℝ)
    map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c => by simp [smul_smul, Finset.smul_sum]
  }
  -- The range of φ is exactly span{ψ_i}
  have h_range : LinearMap.range φ = Submodule.span ℝ (Set.range
      (fun i : Fin m => (centeredCoordIndicator i : Slice m k → ℝ))) := by
    ext f
    constructor
    · intro hf
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hf
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, rfl⟩
    · intro hf
      rw [Submodule.mem_span] at hf
      apply hf
      intro g ⟨i, hi⟩
      rw [← hi]
      refine ⟨Pi.single i 1, ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  -- The kernel of φ is span{(1,1,...,1)} (constant functions)
  have h_ker : LinearMap.ker φ = Submodule.span ℝ {(1 : Fin m → ℝ)} := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hc
      have h := (centeredCoordIndicator_linearComb_eq_zero_iff m k hk hkm c).mp hc
      obtain ⟨a, ha⟩ := h
      use a
      ext i
      simp [ha i]
    · intro ⟨a, ha⟩
      rw [← ha]
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one]
      apply (centeredCoordIndicator_linearComb_eq_zero_iff m k hk hkm (fun _ => a)).mpr
      exact ⟨a, fun _ => rfl⟩
  -- finrank of ker is 1 (span of a nonzero element)
  have h_ker_finrank : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
    rw [h_ker]
    apply finrank_span_singleton
    intro h
    have hm' : 0 < m := by omega
    have : (1 : Fin m → ℝ) ⟨0, hm'⟩ = 0 := congrFun h ⟨0, hm'⟩
    simp at this
  -- finrank of domain is m
  have h_domain_finrank : Module.finrank ℝ (Fin m → ℝ) = m := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  -- By rank-nullity: finrank(range) + finrank(ker) = finrank(domain)
  have h_rn := LinearMap.finrank_range_add_finrank_ker φ
  rw [h_range, h_ker_finrank, h_domain_finrank] at h_rn
  omega


end Slice.Fourier
