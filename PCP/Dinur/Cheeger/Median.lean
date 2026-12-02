import PCP.Dinur.Cheeger.SweepEigen

/-!
# Median threshold existence for the Cheeger sweep

The eigenvector sweep `edgeExpansion_sq_le_eigenvector_of_median` is conditional on a
**median threshold** `τ` of the eigenvector: both strict sides `{v < τ}` and
`{τ < v}` have at most half the vertices.  This module proves such a `τ` always
exists for any real function on a finite type, and combines it with the sweep to obtain the
converse Cheeger inequality at an eigenvector and the Cheeger half of Dinur's Corollary 2.4.

The construction: among the (sorted distinct) values of `v`, take the smallest value
`τ` with `2·|{v ≤ τ}| ≥ n`.  Then the upper count `|{τ < v}| = n − |{v ≤ τ}| ≤
n/2`, and by minimality the strict lower count `|{v < τ}| = |{v ≤ (previous value)}|`
is `< n/2`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The strict-less, equal, strict-greater, and ≤ counts partition the vertex set:
`|{v < τ}| + |{v = τ}| + |{τ < v}| = n`. -/
theorem card_lt_add_eq_add_gt (v : V → ℝ) (τ : ℝ) :
    ((Finset.univ : Finset V).filter (fun x => v x < τ)).card +
      ((Finset.univ : Finset V).filter (fun x => v x = τ)).card +
      ((Finset.univ : Finset V).filter (fun x => τ < v x)).card =
      Fintype.card V := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun x => v x < τ)
  -- {¬ v<τ} splits into {v=τ} and {τ<v}
  have hge : ((Finset.univ : Finset V).filter (fun x => ¬ v x < τ)).card =
      ((Finset.univ : Finset V).filter (fun x => v x = τ)).card +
      ((Finset.univ : Finset V).filter (fun x => τ < v x)).card := by
    have hsplit2 := Finset.card_filter_add_card_filter_not
      (s := ((Finset.univ : Finset V).filter (fun x => ¬ v x < τ)))
      (p := fun x => v x = τ)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    rw [← hsplit2]
    congr 1
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨not_lt.mpr (le_of_eq h.symm), h⟩
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      constructor
      · rintro ⟨hle, hne⟩; exact lt_of_le_of_ne hle (Ne.symm hne)
      · intro h; exact ⟨le_of_lt h, Ne.symm (ne_of_lt h)⟩
  rw [Finset.card_univ] at hsplit
  omega

omit [DecidableEq V] in
/-- `|{v ≤ τ}| = |{v < τ}| + |{v = τ}|`. -/
theorem card_le_eq_lt_add_eq (v : V → ℝ) (τ : ℝ) :
    ((Finset.univ : Finset V).filter (fun x => v x ≤ τ)).card =
      ((Finset.univ : Finset V).filter (fun x => v x < τ)).card +
      ((Finset.univ : Finset V).filter (fun x => v x = τ)).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rintro (h | h)
      · exact le_of_lt h
      · exact le_of_eq h
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact absurd hx' (ne_of_lt hx)

omit [DecidableEq V] in
/-- The "≤ count" is monotone: if `σ ≤ τ` then `|{v ≤ σ}| ≤ |{v ≤ τ}|`. -/
theorem card_le_mono (v : V → ℝ) {σ τ : ℝ} (h : σ ≤ τ) :
    ((Finset.univ : Finset V).filter (fun x => v x ≤ σ)).card ≤
      ((Finset.univ : Finset V).filter (fun x => v x ≤ τ)).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact le_trans hx h

omit [DecidableEq V] in
/-- **Median existence.**  For any `v : V → ℝ` on a finite type, there is a threshold
`τ` (a value of `v` when `V` is nonempty) with both strict sides at most half:

  `2·|{v < τ}| ≤ n`  and  `2·|{τ < v}| ≤ n`.

Construction: among the values of `v`, take the smallest `τ` with
`n ≤ 2·|{v ≤ τ}|` (such a value exists — the maximum value gives `|{v ≤ max}| = n`).
The upper count `|{τ < v}| = n − |{v ≤ τ}| ≤ n/2`.  By minimality the strict lower
count `|{v < τ}| ≤ |{v ≤ τ'}|` for the largest value `τ' < τ` satisfies
`2·|{v ≤ τ'}| < n`. -/
theorem exists_median (v : V → ℝ) [Nonempty V] :
    ∃ τ : ℝ,
      2 * ((Finset.univ : Finset V).filter (fun x => v x < τ)).card ≤
        Fintype.card V ∧
      2 * ((Finset.univ : Finset V).filter (fun x => τ < v x)).card ≤
        Fintype.card V := by
  classical
  set n := Fintype.card V with hn
  -- The candidate values with `n ≤ 2·|{v ≤ τ}|`.
  set vals := (Finset.univ : Finset V).image v with hvals
  set S := vals.filter (fun τ => n ≤ 2 *
    ((Finset.univ : Finset V).filter (fun x => v x ≤ τ)).card) with hS
  -- `S` is nonempty: the maximum value `M` has `{v ≤ M} = univ`.
  have hvals_ne : vals.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    exact ⟨v x, Finset.mem_image_of_mem v (Finset.mem_univ x)⟩
  set M := vals.max' hvals_ne with hM
  have hMmem : M ∈ vals := vals.max'_mem hvals_ne
  have hleM : ∀ x : V, v x ≤ M := by
    intro x
    exact vals.le_max' (v x) (Finset.mem_image_of_mem v (Finset.mem_univ x))
  have hMcard : ((Finset.univ : Finset V).filter (fun x => v x ≤ M)).card = n := by
    rw [hn, ← Finset.card_univ]
    congr 1
    apply Finset.filter_true_of_mem
    intro x _; exact hleM x
  have hMS : M ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨hMmem, by rw [hMcard]; omega⟩
  have hS_ne : S.Nonempty := ⟨M, hMS⟩
  -- `τ` = the minimum of `S`.
  set τ := S.min' hS_ne with hτ
  have hτS : τ ∈ S := S.min'_mem hS_ne
  have hτmem : τ ∈ vals := (Finset.mem_filter.mp hτS).1
  have hτcard : n ≤ 2 * ((Finset.univ : Finset V).filter (fun x => v x ≤ τ)).card :=
    (Finset.mem_filter.mp hτS).2
  refine ⟨τ, ?_, ?_⟩
  · -- lower bound `2|{v < τ}| ≤ n`
    by_cases hlt : ((Finset.univ : Finset V).filter (fun x => v x < τ)).Nonempty
    · -- pick the largest value below τ
      obtain ⟨x₀, hx₀⟩ := hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      set belowVals := vals.filter (fun a => a < τ) with hbelow
      have hbelow_ne : belowVals.Nonempty :=
        ⟨v x₀, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem v (Finset.mem_univ x₀), hx₀⟩⟩
      set τ' := belowVals.max' hbelow_ne with hτ'
      have hτ'mem : τ' ∈ belowVals := belowVals.max'_mem hbelow_ne
      have hτ'lt : τ' < τ := (Finset.mem_filter.mp hτ'mem).2
      -- τ' ∉ S (it's a value below the min of S), so `2|{v ≤ τ'}| < n`
      have hτ'_notS : τ' ∉ S := by
        intro hc
        have := S.min'_le τ' hc
        rw [← hτ] at this; linarith
      have hτ'card : 2 * ((Finset.univ : Finset V).filter (fun x => v x ≤ τ')).card < n := by
        by_contra hge
        push Not at hge
        apply hτ'_notS
        rw [hS, Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp hτ'mem).1, hge⟩
      -- `{v < τ} ⊆ {v ≤ τ'}`: any value `< τ` is `≤ τ'` (largest below τ)
      have hsub : ((Finset.univ : Finset V).filter (fun x => v x < τ)) ⊆
          ((Finset.univ : Finset V).filter (fun x => v x ≤ τ')) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact belowVals.le_max' (v x) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem v (Finset.mem_univ x), hx⟩)
      have := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt
      rw [hlt]; simp
  · -- upper bound `2|{τ < v}| ≤ n`
    have hpart := card_lt_add_eq_add_gt v τ
    have hsplit := card_le_eq_lt_add_eq v τ
    -- `|{v ≤ τ}| = |{v < τ}| + |{v = τ}|` and partition: combine to get `|{τ<v}| = n − |{v≤τ}|`
    rw [← hn] at hpart
    omega

open scoped RealInnerProductSpace

/-- **The converse-Cheeger bound at an eigenvector.**  Combining the
median existence (`exists_median`) with the conditional eigenvector sweep
(`edgeExpansion_sq_le_eigenvector_of_median`): for a `D`-regular graph (`0 < D`) on
`≥ 2` vertices with all-ones top index `i₀`, every non-top eigenvector index
`i ≠ i₀` with `λ_i ≤ D` satisfies

  `h(G)² ≤ 2D·(D − λ_i)`. -/
theorem edgeExpansion_sq_le_eigenvalue {S : Type*}
    {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hD : 0 < D) (hV2 : 2 ≤ Fintype.card V)
    (i₀ : V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) (hgap : G.eigenvalues i ≤ (D : ℝ)) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨τ, hmedlo, hmedhi⟩ := exists_median (eigVec G i)
  exact edgeExpansion_sq_le_eigenvector_of_median hreg hD hV2 i₀ htop i hi hgap τ
    hmedhi hmedlo

/-! ### `CheegerSpectralOutput` from connectivity and the Perron sign

With the converse Cheeger inequality `edgeExpansion_sq_le_eigenvalue` at every
non-top eigenvector of the self-looped graph `G2 = addSelfLoopsCount G c`, the signed
Cheeger upper bound `λ_i(G2) ≤ cheegerLam d h` (the hypothesis `hcheeger` of
`spectralGapWitness_addSelfLoopsCount`) follows from `h(G2) = h(G) ≥ h` and the algebraic
identity `secondEigenvalue_le_cheegerLam_of_sq'`.  Combined with the Perron step
(top index, all-ones eigenvector, eigenvalue `2d`), this gives
`CheegerSpectralOutput`, under the two hypotheses `hirr` (connectivity) and
`hsign` (Perron sign). -/

/-- **The per-non-top signed Cheeger bound for the self-looped graph.**  For the
Perron top index `i₀` (all-ones eigenvector `htop`, degree `2d` with `2c = d`), every
non-top eigenvalue of `G2 = addSelfLoopsCount G c` is `≤ cheegerLam d h`.

Chains: `h ≤ h(G) = h(G2)` (`edgeExpansion_addSelfLoopsCount`), the converse Cheeger
`h(G2)² ≤ 2D(D − λ_i)` with `D = 2d` (`edgeExpansion_sq_le_eigenvalue`), and the
algebraic step `secondEigenvalue_le_cheegerLam_of_sq'`. -/
theorem addSelfLoopsCount_eigenvalue_le_cheegerLam {S : Type*}
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d) (hV2 : 2 ≤ Fintype.card V) (h : ℝ)
    (hh : 0 ≤ h) (hexp : h ≤ G.edgeExpansion) (i₀ : V)
    (htop :
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) :
    (addSelfLoopsCount G c).eigenvalues i ≤ cheegerLam d h := by
  have hreg2 : (addSelfLoopsCount G c).IsRegularWithLoops (d + 2 * c) :=
    isRegularWithLoops_addSelfLoopsCount hreg c
  have hdeg : d + 2 * c = 2 * d := by omega
  have hDpos : 0 < d + 2 * c := by omega
  -- converse Cheeger: h(G2)² ≤ 2(d+2c)((d+2c) − λ_i)
  have hgap : (addSelfLoopsCount G c).eigenvalues i ≤ ((d + 2 * c : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul]
    norm_num
    exact eigenvalues_addSelfLoopsCount_le hreg c i
  have hsweep :=
    edgeExpansion_sq_le_eigenvalue hreg2 hDpos hV2 i₀ htop i hi hgap
  -- h ≤ h(G) = h(G2)
  have hexp2 : h ≤ (addSelfLoopsCount G c).edgeExpansion := by
    rw [edgeExpansion_addSelfLoopsCount]; exact hexp
  have hexp2_nn : 0 ≤ (addSelfLoopsCount G c).edgeExpansion := edgeExpansion_nonneg _
  have hh_nn : 0 ≤ h := hh
  -- h² ≤ h(G2)² ≤ 2(d+2c)((d+2c) − λ_i) = 4d(2d − λ_i)
  have hsq : h ^ 2 ≤ 4 * (d : ℝ) * ((2 * d : ℝ) - (addSelfLoopsCount G c).eigenvalues i) := by
    have hmono : h ^ 2 ≤ (addSelfLoopsCount G c).edgeExpansion ^ 2 := by
      nlinarith [hexp2, hexp2_nn, hh_nn]
    have hcast : (2 * ((d + 2 * c : ℕ) : ℝ) *
        (((d + 2 * c : ℕ) : ℝ) - (addSelfLoopsCount G c).eigenvalues i)) =
        4 * (d : ℝ) * ((2 * d : ℝ) - (addSelfLoopsCount G c).eigenvalues i) := by
      push_cast
      rw [show ((d : ℝ) + 2 * c) = 2 * d from by push_cast [← hd2]; ring]
      ring
    rw [hcast] at hsweep
    linarith [hmono, hsweep]
  exact secondEigenvalue_le_cheegerLam_of_sq' hd hsq

/-- **`CheegerSpectralOutput` from connectivity and the Perron sign.**

For a `d`-regular graph `G` on `Fin n` (`n ≥ 2`, `d = 2c`, `d > 0`) with
`0 < h ≤ h(G)`, whose self-looped adjacency matrix is irreducible (`hirr`,
connectivity) and such that every basis eigenvector of the form `a • 𝟙` has `a ≥ 0`
(`hsign`), this constructs `CheegerSpectralOutput n G d h`.

This is the Cheeger half of Dinur Corollary 2.4: the
converse Cheeger inequality (`addSelfLoopsCount_eigenvalue_le_cheegerLam`) gives the
signed gap bound for every non-top eigenvalue at the Perron top index, and
`spectralGapWitness_addSelfLoopsCount` builds the spectral-gap witness.  The
hypotheses `hirr` and `hsign` (Perron–Frobenius simplicity and sign) are not derived
here. -/
noncomputable def cheegerSpectralOutput_of_connected {S : Type*} (n : ℕ)
    [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d)
    (hV2 : 2 ≤ Fintype.card (Fin n)) (hh : 0 < h) (hexp : h ≤ G.edgeExpansion)
    (hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Fin n) (a : ℝ),
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = a • indicatorVec (Finset.univ : Finset (Fin n)) → 0 ≤ a) :
    CheegerSpectralOutput n G d h := by
  have hdeg : d + 2 * c = 2 * d := by omega
  have hc : d ≤ 2 * c := by omega
  -- `h ≤ h(G) ≤ d ≤ 2d`.
  have hh2d : h ≤ (2 * d : ℝ) := by
    have hle := edgeExpansion_le_degree hreg
    have : (d : ℝ) ≤ (2 * d : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [hexp, hle]
  have hlam_pos : 0 < cheegerLam d h := cheegerLam_pos hd hh hh2d
  have hlam_lt : cheegerLam d h < ((d + 2 * c : ℕ) : ℝ) := by
    have : ((d + 2 * c : ℕ) : ℝ) = (2 * d : ℝ) := by
      have : (d + 2 * c : ℕ) = 2 * d := hdeg
      rw [this]; push_cast; ring
    rw [this]; exact cheegerLam_lt hd hh
  refine
    { graph := addSelfLoopsCount G c
      regular := ?_
      witness := ?_ }
  · rw [← hdeg]; exact isRegularWithLoops_addSelfLoopsCount hreg c
  · rw [← hdeg]
    -- Build the witness with the Perron top index.
    set hex :=
      exists_top_index_eigenvectorBasis_eq_normalizedAllOnes
        (isRegularWithLoops_addSelfLoopsCount hreg c) hirr hsign with hhex
    refine spectralGapWitness_addSelfLoopsCount hreg hc (le_of_lt hlam_pos) hlam_lt
      hex.choose hex.choose_spec.2 ?_ ?_
    · rw [hex.choose_spec.1]
    · intro i hi
      exact addSelfLoopsCount_eigenvalue_le_cheegerLam hreg hd2 hd hV2 h (le_of_lt hh)
        hexp hex.choose hex.choose_spec.2 i hi

/-- **The spectral `Expander` from connectivity and the Perron sign.**

Composing `cheegerSpectralOutput_of_connected` with `CheegerSpectralOutput.toExpander`:
for a `d`-regular graph `G` on `Fin n` with `0 < h ≤ h(G)` whose self-looped graph is
irreducible (with the Perron sign), the degree-doubled self-looped graph is a
spectral `Expander (Fin n) S (2d) (cheegerLam d h)`.

This is the Cheeger half of Dinur Corollary 2.4, under the two
hypotheses `hirr` (connectivity) and `hsign` (Perron sign). -/
noncomputable def expander_of_connected {S : Type*} (n : ℕ)
    [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d)
    (hV2 : 2 ≤ Fintype.card (Fin n)) (hh : 0 < h) (hexp : h ≤ G.edgeExpansion)
    (hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Fin n) (a : ℝ),
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = a • indicatorVec (Finset.univ : Finset (Fin n)) → 0 ≤ a) :
    Expander (Fin n) S (2 * d) (cheegerLam d h) :=
  (cheegerSpectralOutput_of_connected n hreg hd2 hd hV2 hh hexp hirr hsign).toExpander

end ConstraintGraph
end
end PCP.Dinur
