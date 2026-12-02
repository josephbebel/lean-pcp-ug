import Slice.Fourier.DegreeOne.SymmInvariant

/-!
# Degree one and the standard representation

The linear map `Φ(v)(S) = ∑_{i ∈ S} v_i` from `ℝ^m` to functions on `Slice m k` sends the
zero-sum vectors injectively into `degreeSubspace m k 1`, whose dimension is `m - 1`
(`degreeSubspace_one_isomorphic_to_standard_rep`). These are the linear-algebra ingredients for
identifying the degree-one subspace with the standard representation of `S_m`.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `0 < k < m`, the linear map `Φ(v)(S) = ∑_{i ∈ S} v_i` from `ℝ^m` to functions on
`Slice m k` sends every zero-sum vector into `degreeSubspace m k 1` (there `Φ v = ∑ i, v_i ψ_i`)
and is injective on zero-sum vectors; moreover `finrank (degreeSubspace m k 1) = m - 1`.

The statement asserts the existence of such a `φ`. Since the zero-sum vectors form an
`(m - 1)`-dimensional space, these facts make `Φ` a linear isomorphism from it onto
`degreeSubspace m k 1`; `S_m`-equivariance is not part of the statement. -/
lemma degreeSubspace_one_isomorphic_to_standard_rep (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (h1 : 1 ≤ min k (m - k)) :
  ∃ (φ : (Fin m → ℝ) →ₗ[ℝ] (Slice m k → ℝ)),
    (∀ v : Fin m → ℝ, (∑ i, v i) = 0 → φ v ∈ degreeSubspace m k 1) ∧
    (∀ v : Fin m → ℝ, (∑ i, v i) = 0 → φ v = 0 → v = 0) ∧
    Module.finrank ℝ (degreeSubspace m k 1) = m - 1 := by
  -- Define Φ : ℝ^m → (Slice m k → ℝ) by Φ(v)(S) := ∑_{i ∈ S} v_i
  let φ : (Fin m → ℝ) →ₗ[ℝ] (Slice m k → ℝ) := {
    toFun := fun v S => S.1.sum v
    map_add' := fun v w => by ext S; exact Finset.sum_add_distrib
    map_smul' := fun c v => by
      ext S
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
  }
  use φ
  refine ⟨?_, ?_, finrank_degreeSubspace_one m k hk hkm h1⟩
  · -- `Φ v ∈ degreeSubspace 1` when `∑ i, v_i = 0`
    intro v hv_sum
    -- `φ v = ∑ᵢ v_i • ψ_i` when `∑ v = 0`
    -- Because: φ v S = ∑_{i∈S} v_i = ∑_i v_i · 1_{i∈S}
    --                = ∑_i v_i · (ψ_i(S) + k/m)  [since 1_{i∈S} = ψ_i(S) + k/m]
    --                = ∑_i v_i · ψ_i(S) + (k/m) · ∑_i v_i
    --                = ∑_i v_i · ψ_i(S)  [using hv_sum]
    have h_eq : φ v = ∑ i : Fin m, v i • (centeredCoordIndicator i : Slice m k → ℝ) := by
      ext S
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [centeredCoordIndicator, coordIndicator]
      have h1 : ∑ x : Fin m, v x * ((if x ∈ S.1 then (1:ℝ) else 0) - k / m) =
                ∑ x : Fin m, v x * (if x ∈ S.1 then 1 else 0) - (k / m) * ∑ x : Fin m, v x := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_mul]; ring
      rw [h1, hv_sum, mul_zero, sub_zero]
      symm
      calc ∑ x : Fin m, v x * (if x ∈ S.1 then (1:ℝ) else 0)
          = ∑ x ∈ Finset.univ.filter (· ∈ S.1), v x * 1 := by
              rw [Finset.sum_filter]; congr 1; ext x
              split_ifs <;> simp
        _ = ∑ x ∈ S.1, v x := by simp
    rw [h_eq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨{i}, Finset.card_singleton i, (monomial_singleton m k i).symm⟩
  · -- `Φ` is injective on the zero-sum vectors
    intro v hv_sum hφv_zero
    -- From φ(v)(S) = 0 for all S, we get ∑_{i∈S} v_i = 0 for all k-subsets S
    -- `v` is constant: exchange `i` for `j` in a slice containing `i` but not `j`
    have h_const : ∀ i j : Fin m, v i = v j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · -- Find a k-subset S containing i but not j
        have hk' : k ≤ m := le_of_lt hkm
        have h_exists_S : ∃ S : Slice m k, i ∈ S.1 ∧ j ∉ S.1 := by
          -- `{i} ⊆ {j}ᶜ` with `1 ≤ k ≤ m - 1`
          classical
          have h1 : ({i} : Finset (Fin m)).card ≤ k := by simp; omega
          have h2 : k ≤ ({j}ᶜ : Finset (Fin m)).card := by
            simp only [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            omega
          have hi_in : i ∈ ({j}ᶜ : Finset (Fin m)) := by
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact hij
          have hsub : ({i} : Finset (Fin m)) ⊆ {j}ᶜ := Finset.singleton_subset_iff.mpr hi_in
          obtain ⟨S, hi_sub, hS_sub, hS_card⟩ := Finset.exists_subsuperset_card_eq hsub h1 h2
          refine ⟨⟨S, hS_card⟩, hi_sub (Finset.mem_singleton_self i), ?_⟩
          intro hj_in_S
          have hj_compl : j ∈ ({j}ᶜ : Finset (Fin m)) := hS_sub hj_in_S
          simp only [Finset.mem_compl, Finset.mem_singleton, not_true_eq_false] at hj_compl
        obtain ⟨S, hi_in, hj_not⟩ := h_exists_S
        -- S' = (S \ {i}) ∪ {j} is also a k-subset
        let S' : Slice m k := ⟨(S.1.erase i).cons j (by simp [hj_not]), by
          rw [Finset.card_cons, Finset.card_erase_of_mem hi_in, S.2]; omega⟩
        -- φ(v)(S) = 0 and φ(v)(S') = 0
        have hS_zero : S.1.sum v = 0 := by
          have := congrFun hφv_zero S
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          exact this
        have hS'_zero : S'.1.sum v = 0 := by
          have := congrFun hφv_zero S'
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          exact this
        -- S'.1 = (S.1 \ {i}) ∪ {j}, so sum differs by v j - v i
        have h_diff : S'.1.sum v = S.1.sum v - v i + v j := by
          simp only [S', Finset.sum_cons, Finset.sum_erase_eq_sub hi_in]
          ring
        linarith
    -- A constant zero-sum vector vanishes
    ext j
    simp only [Pi.zero_apply]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
    have h_all_eq : ∑ i : Fin m, v i = (m : ℝ) * v j := by
      conv_lhs => rw [show (∑ i : Fin m, v i) = ∑ _i : Fin m, v j from
        Finset.sum_congr rfl (fun i _ => h_const i j)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h_all_eq] at hv_sum
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    cases mul_eq_zero.mp hv_sum with
    | inl h => exact absurd h hm_ne
    | inr h => exact h

end EigenspaceDimension

end Slice.Fourier
