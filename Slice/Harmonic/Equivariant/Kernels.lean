import Slice.Harmonic.Gaussian.Measure

/-!
# `S_n`-equivariant kernel operators on the slice

The representation-theoretic input to Corollary 4.4 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (CCC 2016). Exchangeable operators on `Slice n r → ℝ` are
exactly the kernel operators whose kernels depend only on `|S ∩ T|`; this file proves the
permutation and orbit-classification lemmas behind that description, and that the distance-class
operators `op (distKernel r s)`, `s ≤ maxDeg n r`, form a basis of them.
`Slice.Harmonic.Equivariant.Diagonalization` uses this basis to express equivariant operators as
linear combinations of degree projections.
-/

open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace SliceKernel

open scoped BigOperators

variable {n r : ℕ} [DecidableEq (Fin n)]

/-! #### Permutations sending one finite set to another

These are the combinatorial group-action lemmas needed for the orbit classification:
pairs of `r`-subsets are classified by `|S ∩ T|`, and the stabilizer of `T` acts transitively on
the `r`-subsets with a fixed intersection size.

We start with the basic “same cardinality ⇒ there exists a permutation sending one finset to the
other” lemma for a general fintype. -/

section PermuteFinset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two finsets of the same cardinality are related by a permutation of the ambient type.

The permutation `σ : Equiv.Perm α` is built by splitting `α` into the sum of a subtype and its
complement using `Equiv.sumCompl`, transporting each side by a cardinality-preserving equivalence.
-/
lemma exists_perm_image_eq_of_card_eq (s t : Finset α) (hcard : s.card = t.card) :
    ∃ σ : Equiv.Perm α, s.image σ = t := by
  classical
  let p : α → Prop := fun x => x ∈ s
  let q : α → Prop := fun x => x ∈ t
  have hcard' : Fintype.card { x // p x } = Fintype.card { x // q x } := by
    have hs : Fintype.card { x // p x } = s.card := by
      -- Avoid `simp` rewriting `Fintype.card_coe` into `True`.
      change Fintype.card (↥s) = s.card
      exact Fintype.card_coe s
    have ht : Fintype.card { x // q x } = t.card := by
      change Fintype.card (↥t) = t.card
      exact Fintype.card_coe t
    simpa [hs, ht] using hcard
  let e₁ : { x // p x } ≃ { x // q x } := Fintype.equivOfCardEq hcard'
  have hcardc : Fintype.card { x // ¬p x } = Fintype.card { x // ¬q x } := by
    -- complements of subtypes have equal card when the subtypes do
    simpa using (Fintype.card_compl_eq_card_compl p q hcard')
  let e₀ : { x // ¬p x } ≃ { x // ¬q x } := Fintype.equivOfCardEq hcardc
  let σ : Equiv.Perm α :=
    ((Equiv.sumCompl p).symm.trans (Equiv.sumCongr e₁ e₀)).trans (Equiv.sumCompl q)
  refine ⟨σ, ?_⟩
  -- `σ` sends `p`-elements to `q`-elements, and is a bijection, so `s.image σ = t`.
  have hsubset : s.image σ ⊆ t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' : p x := hx
    have : q (σ x) := by
      dsimp [σ]
      simp [p, q, Equiv.sumCompl_symm_apply_of_pos hx', Equiv.sumCompl_apply_inl]
    exact this
  have hsuperset : t ⊆ s.image σ := by
    intro y hy
    refine Finset.mem_image.mpr ?_
    refine ⟨σ⁻¹ y, ?_, by simp⟩
    have hy' : q y := hy
    have : p (σ⁻¹ y) := by
      dsimp [σ]
      simp [p, q, Equiv.sumCompl_symm_apply_of_pos hy', Equiv.sumCompl_apply_inl]
    exact this
  exact Finset.Subset.antisymm hsubset hsuperset

end PermuteFinset

/-! #### Transitivity of `permOnSlice`

Any two `r`-subsets of `[n]` are related by a permutation of coordinates. -/

lemma exists_permOnSlice_eq (S T : Slice n r) :
    ∃ σ : Equiv.Perm (Fin n), _root_.Slice.permOnSlice (n := n) (r := r) σ S = T := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hcard : S.1.card = T.1.card := by simp [S.2, T.2]
  rcases exists_perm_image_eq_of_card_eq (α := Fin n) S.1 T.1 hcard with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  -- `Slice` is a subtype of finsets; it suffices to identify the underlying finset.
  apply Subtype.ext
  simpa [_root_.Slice.permOnSlice] using hσ

/-! #### Stabilizer transitivity by intersection size

If two `r`-subsets have the same intersection size with a fixed `T`, then there is a permutation
fixing `T` and mapping one to the other. This is the group-action input for orbit classification
by `|S ∩ T|`. -/

/-- Stabilizer transitivity: if two slice sets have the same intersection size with `T`,
there is a coordinate permutation fixing `T` and sending one to the other. -/
lemma exists_permOnSlice_fixing_of_card_inter_eq (S₁ S₂ T : Slice n r)
    (hST : (S₁.1 ∩ T.1).card = (S₂.1 ∩ T.1).card) :
    ∃ σ : Equiv.Perm (Fin n),
      _root_.Slice.permOnSlice (n := n) (r := r) σ T = T ∧
      _root_.Slice.permOnSlice (n := n) (r := r) σ S₁ = S₂ := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let p : Fin n → Prop := fun x => x ∈ T.1
  have : DecidablePred p := fun x => (inferInstance : Decidable (x ∈ T.1))
  let q : Fin n → Prop := fun x => x ∉ T.1
  have : DecidablePred q := fun x => (inferInstance : Decidable (x ∉ T.1))
  -- Inside `T`: map `S₁ ∩ T` to `S₂ ∩ T`.
  let u₁ : Finset (Subtype p) := (S₁.1 ∩ T.1).subtype p
  let u₂ : Finset (Subtype p) := (S₂.1 ∩ T.1).subtype p
  have hu : u₁.card = u₂.card := by
    have hu₁ : u₁.card = (S₁.1 ∩ T.1).card := by
      have hfilter : (S₁.1 ∩ T.1).filter p = (S₁.1 ∩ T.1) := by
        ext x; simp [p]
      simp [u₁, hfilter]
    have hu₂ : u₂.card = (S₂.1 ∩ T.1).card := by
      have hfilter : (S₂.1 ∩ T.1).filter p = (S₂.1 ∩ T.1) := by
        ext x; simp [p]
      simp [u₂, hfilter]
    exact hu₁.trans (hST.trans hu₂.symm)
  rcases exists_perm_image_eq_of_card_eq (α := Subtype p) u₁ u₂ hu with ⟨σT, hσT⟩
  -- Outside `T`: map `S₁ \ T` to `S₂ \ T`.
  let v₁ : Finset (Subtype q) := (S₁.1 \ T.1).subtype q
  let v₂ : Finset (Subtype q) := (S₂.1 \ T.1).subtype q
  have hv : v₁.card = v₂.card := by
    have hv₁ : v₁.card = (S₁.1 \ T.1).card := by
      have hfilter : (S₁.1 \ T.1).filter q = (S₁.1 \ T.1) := by
        ext x; simp [q]
      simp [v₁, hfilter]
    have hv₂ : v₂.card = (S₂.1 \ T.1).card := by
      have hfilter : (S₂.1 \ T.1).filter q = (S₂.1 \ T.1) := by
        ext x; simp [q]
      simp [v₂, hfilter]
    have hsdiff :
        (S₁.1 \ T.1).card = (S₂.1 \ T.1).card := by
      -- `|S| = |S ∩ T| + |S \ T|` and `|S₁| = |S₂| = r`
      have hS₁ : (S₁.1 ∩ T.1).card + (S₁.1 \ T.1).card = S₁.1.card := by
        simp
      have hS₂ : (S₂.1 ∩ T.1).card + (S₂.1 \ T.1).card = S₂.1.card := by
        simp
      have h₁' : (S₁.1 \ T.1).card = S₁.1.card - (S₁.1 ∩ T.1).card := by
        calc
          (S₁.1 \ T.1).card
              = ((S₁.1 ∩ T.1).card + (S₁.1 \ T.1).card) - (S₁.1 ∩ T.1).card := by
                  simpa using (Nat.add_sub_cancel_left (S₁.1 ∩ T.1).card (S₁.1 \ T.1).card).symm
          _ = S₁.1.card - (S₁.1 ∩ T.1).card := by
                  simp [hS₁]
      have h₂' : (S₂.1 \ T.1).card = S₂.1.card - (S₂.1 ∩ T.1).card := by
        calc
          (S₂.1 \ T.1).card
              = ((S₂.1 ∩ T.1).card + (S₂.1 \ T.1).card) - (S₂.1 ∩ T.1).card := by
                  simpa using (Nat.add_sub_cancel_left (S₂.1 ∩ T.1).card (S₂.1 \ T.1).card).symm
          _ = S₂.1.card - (S₂.1 ∩ T.1).card := by
                  simp [hS₂]
      simpa [S₁.2, S₂.2, h₁', h₂'] using congrArg (fun k => r - k) hST
    exact hv₁.trans (hsdiff.trans hv₂.symm)
  rcases exists_perm_image_eq_of_card_eq (α := Subtype q) v₁ v₂ hv with ⟨σC, hσC⟩
  -- Lift to a permutation of `Fin n` that permutes inside `T` and inside its complement.
  let σTlift : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype σT
  let σClift : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype σC
  let σ : Equiv.Perm (Fin n) := σTlift * σClift
  refine ⟨σ, ?_, ?_⟩
  · -- `σ` fixes `T`.
    apply Subtype.ext
    show T.1.image σ = T.1
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
      -- If `x ∈ T`, then the complement permutation fixes it, and the `T`-subtype permutation
      -- stays inside `T`.
      have hxT' : p x := hxT
      have hx_not_q : ¬ q x := by simpa [q, p] using hxT'
      have hfixC : σClift x = x := by
        simpa [σClift] using (Equiv.Perm.ofSubtype_apply_of_not_mem (p := q) σC hx_not_q)
      have hpT : p (σTlift x) := by
        have := (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := p) σT x)
        exact (this.2 hxT')
      have : p (σ x) := by
        simp [σ, Equiv.Perm.mul_apply, hfixC, hpT]
      exact this
    · -- both sides have card `r`
      have himage : (T.1.image σ).card = T.1.card := by
        simpa using (Finset.card_image_of_injective T.1 σ.injective)
      simp [himage, T.2]
  · -- `σ` sends `S₁` to `S₂`.
    apply Subtype.ext
    show S₁.1.image σ = S₂.1
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxS₁, rfl⟩
      by_cases hxT : x ∈ T.1
      · -- Inside `T`: use `u₁.image σT = u₂`.
        have hx_not_q : ¬ q x := by simpa [q] using hxT
        have hfixC : σClift x = x := by
          simpa [σClift] using (Equiv.Perm.ofSubtype_apply_of_not_mem (p := q) σC hx_not_q)
        let xT : Subtype p := ⟨x, hxT⟩
        have hx_u₁ : xT ∈ u₁ := by
          simp [u₁, xT, p, hxS₁, hxT]
        have hx_u₂ : σT xT ∈ u₂ := by
          have : σT xT ∈ u₁.image σT := by
            exact Finset.mem_image.mpr ⟨xT, hx_u₁, rfl⟩
          simpa [hσT] using this
        have hx_in_S₂ : (σT xT : Fin n) ∈ S₂.1 := by
          have : (σT xT : Fin n) ∈ (S₂.1 ∩ T.1) := by
            simpa [u₂, p] using (Finset.mem_subtype.mp hx_u₂)
          exact (Finset.mem_inter.mp this).1
        have hσT : σTlift x = (σT xT : Fin n) := by
          simpa [σTlift, xT] using (Equiv.Perm.ofSubtype_apply_of_mem (p := p) σT hxT)
        have hσx : σ x = (σT xT : Fin n) := by
          simp [σ, Equiv.Perm.mul_apply, hfixC, hσT]
        simpa [hσx] using hx_in_S₂
      · -- Outside `T`: use `v₁.image σC = v₂`.
        have hx_q : q x := by simpa [q] using hxT
        let xC : Subtype q := ⟨x, hx_q⟩
        have hx_v₁ : xC ∈ v₁ := by
          have : (xC : Fin n) ∈ S₁.1 \ T.1 := by
            simpa [xC] using (Finset.mem_sdiff.mpr ⟨hxS₁, hxT⟩)
          simpa [v₁] using (Finset.mem_subtype.2 this)
        have hx_v₂ : σC xC ∈ v₂ := by
          have : σC xC ∈ v₁.image σC := by
            exact Finset.mem_image.mpr ⟨xC, hx_v₁, rfl⟩
          simpa [hσC] using this
        have hx_in_S₂ : (σC xC : Fin n) ∈ S₂.1 := by
          have : (σC xC : Fin n) ∈ (S₂.1 \ T.1) := by
            simpa [v₂, q] using (Finset.mem_subtype.mp hx_v₂)
          exact (Finset.mem_sdiff.mp this).1
        have hσx : σ x = (σC xC : Fin n) := by
          have hC : σClift x = (σC xC : Fin n) := by
            simpa [σClift, q, xC] using (Equiv.Perm.ofSubtype_apply_of_mem (p := q) σC hx_q)
          have hfixT' : σTlift (σC xC : Fin n) = (σC xC : Fin n) := by
            have : ¬ p (σC xC : Fin n) := by
              exact (σC xC).2
            simpa [σTlift] using (Equiv.Perm.ofSubtype_apply_of_not_mem (p := p) σT this)
          simp [σ, Equiv.Perm.mul_apply, hC, hfixT']
        simpa [hσx] using hx_in_S₂
    · -- Card comparison: both are `r`.
      have himage : (S₁.1.image σ).card = S₁.1.card := by
        simpa using (Finset.card_image_of_injective S₁.1 σ.injective)
      simp [himage, S₁.2, S₂.2]

/-- A kernel operator on the slice with kernel depending only on `|S ∩ T|`.

No normalization factor is baked in; callers can incorporate it into `k`. -/
noncomputable def op (k : ℕ → ℝ) : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) where
  toFun f := fun S => ∑ T : Slice n r, k ((S.1 ∩ T.1).card) * f T
  map_add' f g := by
    classical
    funext S
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    classical
    funext S
    simp [Finset.mul_sum, mul_assoc, mul_comm]

@[simp] lemma op_apply (k : ℕ → ℝ) (f : Slice n r → ℝ) (S : Slice n r) :
    op (n := n) (r := r) k f S = ∑ T : Slice n r, k ((S.1 ∩ T.1).card) * f T := rfl

/-- Simultaneously permuting both sets preserves the intersection cardinality. -/
lemma card_inter_permOnSlice (σ : Equiv.Perm (Fin n)) (S T : Slice n r) :
    ((_root_.Slice.permOnSlice σ S).1 ∩ (_root_.Slice.permOnSlice σ T).1).card = (S.1 ∩ T.1).card := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- `permOnSlice σ S` is `S.image σ`.
  dsimp [_root_.Slice.permOnSlice]
  have hinter :
      (S.1.image σ) ∩ (T.1.image σ) = (S.1 ∩ T.1).image σ :=
    _root_.Slice.image_perm_inter (n := n) σ S.1 T.1
  have hcard : ((S.1 ∩ T.1).image σ).card = (S.1 ∩ T.1).card := by
    simpa using Finset.card_image_of_injective (S.1 ∩ T.1) σ.injective
  calc
    ((S.1.image σ) ∩ (T.1.image σ)).card = ((S.1 ∩ T.1).image σ).card := by
      simp [hinter]
    _ = (S.1 ∩ T.1).card := hcard

/-- Moving `σ` from the second argument to the first preserves intersection size. -/
lemma card_inter_right_permOnSlice (σ : Equiv.Perm (Fin n)) (S T : Slice n r) :
    (S.1 ∩ (_root_.Slice.permOnSlice σ T).1).card = ((_root_.Slice.permOnSlice σ⁻¹ S).1 ∩ T.1).card := by
  classical
  -- Apply `σ⁻¹` to both sets and use `card_inter_permOnSlice`.
  have h :=
    card_inter_permOnSlice (n := n) (r := r) (σ := σ⁻¹)
      (S := S) (T := _root_.Slice.permOnSlice (n := n) (r := r) σ T)
  simpa [_root_.Slice.permOnSlice_inv (m := n) (k := r)] using h.symm

/-- The permutation action on functions, packaged as a linear equivalence. -/
noncomputable def permActLinear (σ : Equiv.Perm (Fin n)) :
    (Slice n r → ℝ) ≃ₗ[ℝ] (Slice n r → ℝ) where
  toFun := _root_.Slice.permAct (m := n) (k := r) σ
  invFun := _root_.Slice.permAct (m := n) (k := r) σ⁻¹
  left_inv f := by
    classical
    funext S
    simp [_root_.Slice.permAct, _root_.Slice.permOnSlice_inv (m := n) (k := r)]
  right_inv f := by
    classical
    funext S
    simp [_root_.Slice.permAct, _root_.Slice.permOnSlice_inv' (m := n) (k := r)]
  map_add' f g := by
    classical
    funext S
    simp [_root_.Slice.permAct]
  map_smul' a f := by
    classical
    funext S
    simp [_root_.Slice.permAct]

omit [DecidableEq (Fin n)] in
@[simp] lemma permActLinear_apply (σ : Equiv.Perm (Fin n)) (f : Slice n r → ℝ) (S : Slice n r) :
    permActLinear (n := n) (r := r) σ f S = _root_.Slice.permAct (m := n) (k := r) σ f S := rfl

/-- Kernel operators commute with the `S_n` action (equivariance). -/
lemma permAct_op (σ : Equiv.Perm (Fin n)) (k : ℕ → ℝ) (f : Slice n r → ℝ) :
    permActLinear (n := n) (r := r) σ (op (n := n) (r := r) k f)
      =
      op (n := n) (r := r) k (permActLinear (n := n) (r := r) σ f) := by
  classical
  ext S
  simp [permActLinear, op, _root_.Slice.permAct]
  -- Reindex the RHS sum by `T ↦ σ • T` so that `f (σ⁻¹•(σ•T)) = f T`.
  have hreindex :
      (∑ T : Slice n r, k ((S.1 ∩ T.1).card) * f (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ T)) =
        ∑ T : Slice n r, k ((S.1 ∩ (_root_.Slice.permOnSlice (n := n) (r := r) σ T).1).card) * f T := by
    classical
    let e : Slice n r ≃ Slice n r :=
      { toFun := fun T => _root_.Slice.permOnSlice (n := n) (r := r) σ T
        invFun := fun T => _root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ T
        left_inv := by
          intro T
          simpa using (_root_.Slice.permOnSlice_inv (m := n) (k := r) σ T)
        right_inv := by
          intro T
          simpa using (_root_.Slice.permOnSlice_inv' (m := n) (k := r) σ T) }
    have hsum :
        (∑ T : Slice n r, k ((S.1 ∩ (_root_.Slice.permOnSlice (n := n) (r := r) σ T).1).card) * f T) =
          ∑ T : Slice n r, k ((S.1 ∩ T.1).card) *
            f (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ T) := by
      refine (Fintype.sum_equiv e
        (fun T : Slice n r =>
          k ((S.1 ∩ (_root_.Slice.permOnSlice (n := n) (r := r) σ T).1).card) * f T)
        (fun T : Slice n r =>
          k ((S.1 ∩ T.1).card) * f (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ T)) ?_ )
      intro T
      simp [e, _root_.Slice.permOnSlice_inv (m := n) (k := r)]
    simpa using hsum.symm

  rw [hreindex]
  refine Finset.sum_congr rfl ?_
  intro T _
  have hcard :=
    card_inter_right_permOnSlice (n := n) (r := r) (σ := σ) (S := S) (T := T)
  have hk : k ((S.1 ∩ (_root_.Slice.permOnSlice (n := n) (r := r) σ T).1).card) =
      k (((_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S).1 ∩ T.1).card) :=
    congrArg k hcard
  simp [hk]

/-- Delta function on the slice: `δ_T(U) = 1` if `U = T`, else `0`. -/
noncomputable def delta (T : Slice n r) : Slice n r → ℝ :=
  fun U => if U = T then 1 else 0

omit [DecidableEq (Fin n)] in
@[simp] lemma delta_apply (T U : Slice n r) : delta (n := n) (r := r) T U = (if U = T then 1 else 0) :=
  rfl

omit [DecidableEq (Fin n)] in
lemma sum_smul_delta_eq (f : Slice n r → ℝ) :
    (∑ T : Slice n r, f T • delta (n := n) (r := r) T) = f := by
  classical
  ext U
  -- Evaluate at `U`; only the summand `T = U` survives.
  simp [delta]

omit [DecidableEq (Fin n)] in
lemma permOnSlice_inv_eq_iff (σ : Equiv.Perm (Fin n)) (S T : Slice n r) :
    _root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S = T ↔ S = _root_.Slice.permOnSlice (n := n) (r := r) σ T := by
  constructor
  · intro h
    have h' := congrArg (_root_.Slice.permOnSlice (n := n) (r := r) σ) h
    simpa [_root_.Slice.permOnSlice_inv' (m := n) (k := r)] using h'
  · intro h
    have h' := congrArg (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹) h
    simpa [_root_.Slice.permOnSlice_inv (m := n) (k := r)] using h'

omit [DecidableEq (Fin n)] in
lemma permActLinear_delta (σ : Equiv.Perm (Fin n)) (T : Slice n r) :
    permActLinear (n := n) (r := r) σ (delta (n := n) (r := r) T)
      =
      delta (n := n) (r := r) (_root_.Slice.permOnSlice (n := n) (r := r) σ T) := by
  classical
  ext S
  by_cases h : _root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S = T
  · have hST : S = _root_.Slice.permOnSlice (n := n) (r := r) σ T :=
      (permOnSlice_inv_eq_iff (n := n) (r := r) (σ := σ) (S := S) (T := T)).1 h
    simp [permActLinear, _root_.Slice.permAct, delta, hST, _root_.Slice.permOnSlice_inv (m := n) (k := r)]
  · have hST : S ≠ _root_.Slice.permOnSlice (n := n) (r := r) σ T := by
      intro hEq
      exact h ((permOnSlice_inv_eq_iff (n := n) (r := r) (σ := σ) (S := S) (T := T)).2 hEq)
    simp [permActLinear, _root_.Slice.permAct, delta, h, hST]

/-- A linear operator `A` on slice functions is `S_n`-equivariant if it commutes with `permAct`. -/
def IsSnEquivariant (A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ f : Slice n r → ℝ,
    permActLinear (n := n) (r := r) σ (A f) = A (permActLinear (n := n) (r := r) σ f)

/-- Any `S_n`-equivariant linear operator is a kernel operator depending only on `|S ∩ T|`. -/
lemma exists_k_eq_op_of_isSnEquivariant [Nonempty (Slice n r)]
    (A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ))
    (hA : IsSnEquivariant (n := n) (r := r) A) :
    ∃ k : ℕ → ℝ, A = op (n := n) (r := r) k := by
  classical
  -- Fix a base slice-set `T₀`.
  let T₀ : Slice n r := Classical.choice (inferInstance : Nonempty (Slice n r))
  -- Define the kernel values `k t` from the action on `δ_{T₀}`.
  let k : ℕ → ℝ := fun t =>
    if ht : ∃ S : Slice n r, (S.1 ∩ T₀.1).card = t then
      (A (delta (n := n) (r := r) T₀)) (Classical.choose ht)
    else
      0
  have hker_T₀ (S : Slice n r) :
      (A (delta (n := n) (r := r) T₀)) S = k ((S.1 ∩ T₀.1).card) := by
    -- Compare `S` to the chosen representative with the same intersection size.
    have ht : ∃ S' : Slice n r, (S'.1 ∩ T₀.1).card = (S.1 ∩ T₀.1).card := ⟨S, rfl⟩
    have hchoose : ((Classical.choose ht).1 ∩ T₀.1).card = (S.1 ∩ T₀.1).card :=
      Classical.choose_spec ht
    -- Reduce to invariance under a permutation fixing `T₀`.
    have hcard_eq :
        (S.1 ∩ T₀.1).card = ((Classical.choose ht).1 ∩ T₀.1).card := hchoose.symm
    have hperm :=
      exists_permOnSlice_fixing_of_card_inter_eq (n := n) (r := r)
        (S₁ := S) (S₂ := Classical.choose ht) (T := T₀) hcard_eq
    rcases hperm with ⟨σ, hfixT, hmapS⟩
    have hinv :
        permActLinear (n := n) (r := r) σ (A (delta (n := n) (r := r) T₀)) =
          A (delta (n := n) (r := r) T₀) := by
      calc
        permActLinear (n := n) (r := r) σ (A (delta (n := n) (r := r) T₀))
            = A (permActLinear (n := n) (r := r) σ (delta (n := n) (r := r) T₀)) := by
                simpa using hA σ (delta (n := n) (r := r) T₀)
        _ = A (delta (n := n) (r := r) T₀) := by
              -- `σ` fixes `T₀`, so it fixes the delta function.
              simp [permActLinear_delta (n := n) (r := r), hfixT]
    have hpre : _root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ (Classical.choose ht) = S := by
      have := congrArg (_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹) hmapS
      simpa [_root_.Slice.permOnSlice_inv (m := n) (k := r)] using this.symm
    have hval := congrArg (fun g : Slice n r → ℝ => g (Classical.choose ht)) hinv
    have hval' :
        (A (delta (n := n) (r := r) T₀)) S =
          (A (delta (n := n) (r := r) T₀)) (Classical.choose ht) := by
      simpa [permActLinear, _root_.Slice.permAct, hpre] using hval
    have hk : k ((S.1 ∩ T₀.1).card) = (A (delta (n := n) (r := r) T₀)) (Classical.choose ht) := by
      dsimp [k]
      simp
    exact hval'.trans hk.symm
  have hker_all (S T : Slice n r) :
      (A (delta (n := n) (r := r) T)) S = k ((S.1 ∩ T.1).card) := by
    -- Transport from `T₀` to `T` using a permutation.
    rcases exists_permOnSlice_eq (n := n) (r := r) T₀ T with ⟨σ, hσT⟩
    have hdelta :
        permActLinear (n := n) (r := r) σ (delta (n := n) (r := r) T₀) =
          delta (n := n) (r := r) T := by
      simpa [hσT] using (permActLinear_delta (n := n) (r := r) (σ := σ) (T := T₀))
    have hAδ :
        A (delta (n := n) (r := r) T) =
          permActLinear (n := n) (r := r) σ (A (delta (n := n) (r := r) T₀)) := by
      have := hA σ (delta (n := n) (r := r) T₀)
      simpa [hdelta] using this.symm
    -- Evaluate at `S` and reduce to the `T₀`-kernel statement.
    have hcard :
        (((_root_.Slice.permOnSlice (n := n) (r := r) σ⁻¹ S).1 ∩ T₀.1).card) = (S.1 ∩ T.1).card := by
      have h :=
        card_inter_right_permOnSlice (n := n) (r := r) (σ := σ) (S := S) (T := T₀)
      simpa [hσT] using h.symm
    have := congrArg (fun g : Slice n r → ℝ => g S) hAδ
    simpa [permActLinear, _root_.Slice.permAct, hcard, hker_T₀] using this
  -- `A = op k`, by expansion on the delta basis
  refine ⟨k, ?_⟩
  refine LinearMap.ext fun f => ?_
  ext S
  have hf : (∑ T : Slice n r, f T • delta (n := n) (r := r) T) = f :=
    sum_smul_delta_eq (n := n) (r := r) f
  have hf' : f = ∑ T : Slice n r, f T • delta (n := n) (r := r) T := by
    simpa using hf.symm
  have hA_f : A f = A (∑ T : Slice n r, f T • delta (n := n) (r := r) T) :=
    congrArg A hf'
  have hA_fS : (A f) S = (A (∑ T : Slice n r, f T • delta (n := n) (r := r) T)) S :=
    congrArg (fun g : Slice n r → ℝ => g S) hA_f
  have hmap :
      A ((Finset.univ : Finset (Slice n r)).sum fun T => f T • delta (n := n) (r := r) T) =
        (Finset.univ : Finset (Slice n r)).sum fun T => A (f T • delta (n := n) (r := r) T) := by
    simp
  have hmapS := congrArg (fun g : Slice n r → ℝ => g S) hmap
  have :
      (A (∑ T : Slice n r, f T • delta (n := n) (r := r) T)) S =
        (Finset.univ : Finset (Slice n r)).sum fun T => k ((S.1 ∩ T.1).card) * f T := by
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hker_all, mul_comm]
  rw [hA_fS]
  -- `op` is defined by the same kernel sum.
  simpa [op_apply] using this

/-- A bilinear form on slice functions is `S_n`-invariant if it is unchanged by simultaneously
permuting both inputs. -/
def IsSnInvariantBilin
    (B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ f g : Slice n r → ℝ,
    B (permActLinear (n := n) (r := r) σ f) (permActLinear (n := n) (r := r) σ g) = B f g

/-- Turn a bilinear form into a linear operator by currying against delta functions in the first
slot: `A g (S) = B(δ_S, g)`. -/
noncomputable def bilinOp
    (B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ) :
    (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) where
  toFun g := fun S => B (delta (n := n) (r := r) S) g
  map_add' g h := by
    classical
    ext S
    simp
  map_smul' a g := by
    classical
    ext S
    simp

omit [DecidableEq (Fin n)] in
lemma bilinOp_isSnEquivariant
    (B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ)
    (hB : IsSnInvariantBilin (n := n) (r := r) B) :
    IsSnEquivariant (n := n) (r := r) (bilinOp (n := n) (r := r) B) := by
  classical
  intro σ g
  ext S
  -- Expand both sides; the left is `B(δ_{σ⁻¹•S}, g)` and the right is `B(δ_S, σ•g)`.
  simp [bilinOp, permActLinear_apply, _root_.Slice.permAct]
  -- Use invariance with `σ⁻¹` and the group action cancellation `σ⁻¹•(σ•g)=g`.
  have hcancel :
      permActLinear (n := n) (r := r) σ⁻¹ (permActLinear (n := n) (r := r) σ g) = g := by
    ext T
    simp [permActLinear, _root_.Slice.permAct, _root_.Slice.permOnSlice_inv (m := n) (k := r)]
  have h :=
    hB (σ := σ⁻¹) (f := delta (n := n) (r := r) S) (g := permActLinear (n := n) (r := r) σ g)
  simpa [permActLinear_delta (n := n) (r := r), permActLinear_apply, hcancel] using h

/-- Any `S_n`-invariant bilinear form factors through a kernel operator depending only on
`|S ∩ T|` in its second argument. -/
lemma exists_k_eq_op_of_isSnInvariantBilin [Nonempty (Slice n r)]
    (B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ)
    (hB : IsSnInvariantBilin (n := n) (r := r) B) :
    ∃ k : ℕ → ℝ, bilinOp (n := n) (r := r) B = op (n := n) (r := r) k := by
  exact exists_k_eq_op_of_isSnEquivariant (n := n) (r := r)
    (A := bilinOp (n := n) (r := r) B) (bilinOp_isSnEquivariant (n := n) (r := r) B hB)

/-! #### Canonical representatives for intersection/distance classes

For many “kernel depends only on `|S ∩ T|`” arguments (Johnson scheme / FKMW Section 4),
it is convenient to have an explicit base slice set and explicit representatives at each
distance `s ≤ maxDeg n r`.

We work with the *distance* parameter `s = |S \\ T₀|`, which always lies in `[0, maxDeg]`,
so we avoid the “shifted interval” for `|S ∩ T₀|` when `r > n/2`.
-/

section SliceClassReps

open scoped BigOperators

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The initial segment `{0,1,…,m-1}` inside `Fin n`, packaged as a finset of `Fin n`. -/
noncomputable def baseSliceSet (n m : ℕ) (hmn : m ≤ n) : Finset (Fin n) :=
  Finset.image (fun k : Fin m => Fin.castLE hmn k) Finset.univ

lemma baseSliceSet_card (n m : ℕ) (hmn : m ≤ n) :
    (baseSliceSet n m hmn).card = m := by
  classical
  unfold baseSliceSet
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_fin]
  · intro x y hxy
    -- `Fin.castLE` is injective.
    apply Fin.ext
    have : (Fin.castLE hmn x : ℕ) = (Fin.castLE hmn y : ℕ) := Fin.val_eq_of_eq hxy
    simpa [Fin.val_castLE] using this

/-- The “basepoint” slice set `{0,1,…,r-1}` in `Slice n r`. -/
noncomputable def baseSlice (n r : ℕ) (hrn : r ≤ n) : Slice n r :=
  ⟨baseSliceSet n r hrn, baseSliceSet_card n r hrn⟩

/-- A block `{start, …, start+len-1}` inside `Fin n`, as a finset. -/
noncomputable def blockSet (n start len : ℕ) (h : start + len ≤ n) : Finset (Fin n) :=
  Finset.image (fun j : Fin len => ⟨start + j.1, by
    have hj : start + j.1 < start + len := Nat.add_lt_add_left j.2 start
    exact lt_of_lt_of_le hj h⟩) Finset.univ

lemma blockSet_card (n start len : ℕ) (h : start + len ≤ n) :
    (blockSet n start len h).card = len := by
  classical
  unfold blockSet
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_fin]
  · intro x y hxy
    apply Fin.ext
    have : (start + x.1 : ℕ) = start + y.1 := Fin.val_eq_of_eq hxy
    exact Nat.add_left_cancel this

/-- Membership in `baseSliceSet` is exactly the natural “value < m” predicate. -/
lemma mem_baseSliceSet_iff (n m : ℕ) (hmn : m ≤ n) (x : Fin n) :
    x ∈ baseSliceSet n m hmn ↔ x.1 < m := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k, _hk, rfl⟩
    simp [Fin.val_castLE]
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨⟨x.1, hx⟩, by simp, ?_⟩
    apply Fin.ext
    simp
/-- Membership in `blockSet` is exactly the natural “start ≤ val < start+len” predicate. -/
lemma mem_blockSet_iff (n start len : ℕ) (h : start + len ≤ n) (x : Fin n) :
    x ∈ blockSet n start len h ↔ start ≤ x.1 ∧ x.1 < start + len := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨j, _hj, rfl⟩
    constructor
    · exact Nat.le_add_right start j.1
    · have : start + j.1 < start + len := Nat.add_lt_add_left j.2 start
      simp only [add_lt_add_iff_left, Fin.is_lt]
  · rintro ⟨hx₁, hx₂⟩
    -- `j = x - start` lies in `Fin len`
    have hsub : x.1 - start < len := by
      have hx_eq : start + (x.1 - start) = x.1 := Nat.add_sub_of_le hx₁
      have hx' : start + (x.1 - start) < start + len := by simpa [hx_eq] using hx₂
      exact Nat.lt_of_add_lt_add_left hx'
    refine Finset.mem_image.mpr ?_
    refine ⟨⟨x.1 - start, hsub⟩, by simp, ?_⟩
    apply Fin.ext
    have : start + (x.1 - start) = x.1 := Nat.add_sub_of_le hx₁
    simp [this]

/-- The underlying finset of the “distance-`s` slice representative”. -/
noncomputable def distSliceSet (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) : Finset (Fin n) :=
  let hpre : r - s ≤ n := le_trans (Nat.sub_le r s) hrn
  let hs_le_nr : s ≤ n - r := by
    have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
    exact le_trans this (Nat.min_le_right r (n - r))
  let hsum : r + s ≤ n := by
    have h' : r + s ≤ r + (n - r) := Nat.add_le_add_left hs_le_nr r
    have hr' : r + (n - r) = n := by omega
    simpa [hr'] using h'
  baseSliceSet n (r - s) hpre ∪ blockSet n r s hsum

lemma distSliceSet_card (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) :
    (distSliceSet n r s hrn hs).card = r := by
  classical
  have hs_le_r : s ≤ r := by
    have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
    exact le_trans this (Nat.min_le_left r (n - r))
  have hpre : r - s ≤ n := le_trans (Nat.sub_le r s) hrn
  have hs_le_nr : s ≤ n - r := by
    have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
    exact le_trans this (Nat.min_le_right r (n - r))
  have hsum : r + s ≤ n := by
    have h' : r + s ≤ r + (n - r) := Nat.add_le_add_left hs_le_nr r
    have hr' : r + (n - r) = n := by omega
    simpa [hr'] using h'
  have hdisj :
      Disjoint (baseSliceSet n (r - s) hpre) (blockSet n r s hsum) := by
    refine Finset.disjoint_left.2 ?_
    intro x hxpre hxpost
    have hx_lt : x.1 < r := by
      have hx_lt' : x.1 < r - s := (mem_baseSliceSet_iff n (r - s) hpre x).1 hxpre
      exact lt_of_lt_of_le hx_lt' (Nat.sub_le r s)
    have hx_ge : r ≤ x.1 := (mem_blockSet_iff n r s hsum x).1 hxpost |>.1
    exact (Nat.not_lt_of_ge hx_ge) hx_lt
  -- `distSliceSet` is a disjoint union of a prefix block and a block of size `s`
  have hpre_card : (baseSliceSet n (r - s) hpre).card = r - s :=
    baseSliceSet_card n (r - s) hpre
  have hpost_card : (blockSet n r s hsum).card = s :=
    blockSet_card n r s hsum
  simp [distSliceSet, hpre_card, hpost_card, Finset.card_union_of_disjoint hdisj,
    Nat.sub_add_cancel hs_le_r]

/-- A slice representative at distance `s` from the base slice:
`{0,…,r-s-1} ∪ {r,…,r+s-1}`. -/
noncomputable def distSlice (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) : Slice n r := by
  exact ⟨distSliceSet n r s hrn hs, distSliceSet_card n r s hrn hs⟩

/-- The intersection of the distance-`s` representative with the base slice has size `r - s`. -/
lemma distSliceSet_inter_baseSliceSet_eq (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) :
    distSliceSet n r s hrn hs ∩ baseSliceSet n r hrn =
      baseSliceSet n (r - s) (le_trans (Nat.sub_le r s) hrn) := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxDist, hxBase⟩
    have hxDist' : x ∈ baseSliceSet n (r - s) (le_trans (Nat.sub_le r s) hrn) ∨
        x ∈ blockSet n r s (by
          -- `r + s ≤ n` from `hs`.
          have hs_le_nr : s ≤ n - r := by
            have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
            exact le_trans this (Nat.min_le_right r (n - r))
          have h' : r + s ≤ r + (n - r) := Nat.add_le_add_left hs_le_nr r
          have hr' : r + (n - r) = n := by omega
          simpa [hr'] using h') := by
      simpa [distSliceSet] using hxDist
    rcases hxDist' with hxPre | hxPost
    · exact hxPre
    · -- Contradiction: points in the `blockSet` have `val ≥ r`, but `baseSliceSet` has `val < r`.
      have hx_ge : r ≤ x.1 :=
        (mem_blockSet_iff n r s (by
          have hs_le_nr : s ≤ n - r := by
            have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
            exact le_trans this (Nat.min_le_right r (n - r))
          have h' : r + s ≤ r + (n - r) := Nat.add_le_add_left hs_le_nr r
          have hr' : r + (n - r) = n := by omega
          simpa [hr'] using h') x).1 hxPost |>.1
      have hx_lt : x.1 < r :=
        (mem_baseSliceSet_iff n r hrn x).1 hxBase
      exact False.elim ((Nat.not_lt_of_ge hx_ge) hx_lt)
  · intro hx
    -- Membership in the RHS implies `x.val < r - s`, hence also `x.val < r`.
    have hx_lt_pre : x.1 < r - s :=
      (mem_baseSliceSet_iff n (r - s) (le_trans (Nat.sub_le r s) hrn) x).1 hx
    have hx_lt_r : x.1 < r := lt_of_lt_of_le hx_lt_pre (Nat.sub_le r s)
    have hxBase : x ∈ baseSliceSet n r hrn :=
      (mem_baseSliceSet_iff n r hrn x).2 hx_lt_r
    have hxDist : x ∈ distSliceSet n r s hrn hs := by
      -- `x` lies in the “prefix” part of the union defining `distSliceSet`.
      have : x ∈ baseSliceSet n (r - s) (le_trans (Nat.sub_le r s) hrn) := hx
      have : x ∈ baseSliceSet n (r - s) (le_trans (Nat.sub_le r s) hrn) ∪
          blockSet n r s (by
            have hs_le_nr : s ≤ n - r := by
              have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
              exact le_trans this (Nat.min_le_right r (n - r))
            have h' : r + s ≤ r + (n - r) := Nat.add_le_add_left hs_le_nr r
            have hr' : r + (n - r) = n := by omega
            simpa [hr'] using h') := by
        exact Finset.mem_union.2 (Or.inl this)
      simpa [distSliceSet] using this
    exact Finset.mem_inter.2 ⟨hxDist, hxBase⟩

lemma distSlice_inter_baseSlice_card (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) :
    ((distSlice n r s hrn hs).1 ∩ (baseSlice n r hrn).1).card = r - s := by
  have h :=
    congrArg Finset.card (distSliceSet_inter_baseSliceSet_eq (n := n) (r := r) (s := s) hrn hs)
  simpa [distSlice, baseSlice, baseSliceSet_card] using h

lemma distSlice_distance_from_baseSlice (n r s : ℕ) (hrn : r ≤ n) (hs : s ≤ maxDeg n r) :
    r - ((distSlice n r s hrn hs).1 ∩ (baseSlice n r hrn).1).card = s := by
  have hs_le_r : s ≤ r := by
    have : s ≤ min r (n - r) := by simpa [maxDeg] using hs
    exact le_trans this (Nat.min_le_left r (n - r))
  have hcard := distSlice_inter_baseSlice_card (n := n) (r := r) (s := s) hrn hs
  simp [hcard, Nat.sub_sub_self hs_le_r]

/-- Distance-from-intersection identity on the slice: `|S \ T| = r - |S ∩ T|`. -/
lemma card_sdiff_eq_r_sub_card_inter {n r : ℕ} [DecidableEq (Fin n)]
    (S T : Slice n r) :
    (S.1 \ T.1).card = r - (S.1 ∩ T.1).card := by
  classical
  -- `|S ∩ T| + |S \ T| = |S| = r`
  have h :
      (S.1 ∩ T.1).card + (S.1 \ T.1).card = r := by
    simp [S.2]
  set a : ℕ := (S.1 ∩ T.1).card
  set b : ℕ := (S.1 \ T.1).card
  have hab : a + b = r := by simp [a, b]
  calc
    b = (a + b) - a := (Nat.add_sub_cancel_left a b).symm
    _ = r - a := by simp [hab]

/-- The “distance” `r - |S ∩ T|` is always at most `maxDeg n r`. -/
lemma r_sub_card_inter_le_maxDeg {n r : ℕ} [DecidableEq (Fin n)]
    (S T : Slice n r) :
    r - (S.1 ∩ T.1).card ≤ maxDeg n r := by
  classical
  -- `r - |S ∩ T| = |S \ T|`, and `|S \ T|` is at most both `r` and `n - r`
  have hdist : r - (S.1 ∩ T.1).card = (S.1 \ T.1).card := by
    simpa using (card_sdiff_eq_r_sub_card_inter (S := S) (T := T)).symm
  have hle_r : (S.1 \ T.1).card ≤ r := by
    have : (S.1 \ T.1).card ≤ S.1.card := Finset.card_le_card (Finset.sdiff_subset : S.1 \ T.1 ⊆ S.1)
    simpa [S.2] using this
  -- `|S \ T| ≤ n - r`, since `S \ T` lies in the complement of `T`
  have hle_nr : (S.1 \ T.1).card ≤ n - r := by
    have hsub : S.1 \ T.1 ⊆ (Finset.univ : Finset (Fin n)) \ T.1 := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    have hcard_le : (S.1 \ T.1).card ≤ ((Finset.univ : Finset (Fin n)) \ T.1).card :=
      Finset.card_le_card hsub
    have hcard_univ_sdiff :
        ((Finset.univ : Finset (Fin n)) \ T.1).card = n - r := by
      have : ((Finset.univ : Finset (Fin n)) \ T.1).card =
          (Finset.univ : Finset (Fin n)).card - T.1.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ T.1)
      simpa [Finset.card_univ, Fintype.card_fin, T.2] using this
    simpa [hcard_univ_sdiff] using hcard_le
  have : (S.1 \ T.1).card ≤ min r (n - r) := le_min hle_r hle_nr
  simpa [maxDeg, hdist] using this

/-- Kernel basis element selecting a fixed “distance” `s = r - |S ∩ T|`. -/
noncomputable def distKernel (r s : ℕ) : ℕ → ℝ :=
  fun t => if r - t = s then 1 else 0

/-- Evaluate a distance kernel operator on a delta function: it is the indicator of the distance. -/
lemma op_distKernel_delta_apply {n r : ℕ} [DecidableEq (Fin n)]
    (s : ℕ) (T S : Slice n r) :
    op (n := n) (r := r) (distKernel r s) (delta (n := n) (r := r) T) S =
      (if r - (S.1 ∩ T.1).card = s then (1 : ℝ) else 0) := by
  classical
  -- Only the summand `U = T` survives in the `op`-sum.
  simp [SliceKernel.op_apply, distKernel, delta]

/-- The distance-class operators separate distance orbits: evaluating at the base slice and the
distance-`s` representative yields a Kronecker delta. -/
lemma op_distKernel_delta_baseSlice_distSlice {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (s : Fin (maxDeg n r + 1)) (t : ℕ) :
    op (n := n) (r := r) (distKernel r t)
        (delta (n := n) (r := r) (baseSlice n r hrn))
        (distSlice n r s.1 hrn (Nat.le_of_lt_succ s.2)) =
      (if t = s.1 then (1 : ℝ) else 0) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hs :
      r - ((distSlice n r s.1 hrn (Nat.le_of_lt_succ s.2)).1 ∩ (baseSlice n r hrn).1).card = s.1 :=
    distSlice_distance_from_baseSlice (n := n) (r := r) (s := s.1) hrn (Nat.le_of_lt_succ s.2)
  simpa [hs, eq_comm] using
    (op_distKernel_delta_apply (n := n) (r := r) (s := t)
      (T := baseSlice n r hrn) (S := distSlice n r s.1 hrn (Nat.le_of_lt_succ s.2)))

/-- The distance-class operators `op(distKernel r s)` are linearly independent. -/
lemma linearIndependent_op_distKernel {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) :
    LinearIndependent ℝ
      (fun s : Fin (maxDeg n r + 1) =>
        op (n := n) (r := r) (distKernel r s.1)) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance-mismatch in `simp`).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  rw [linearIndependent_iff']
  intro s c hc i hi
  -- Evaluate the relation at the delta function on the base slice and at the distance-`i` slice.
  let T0 : Slice n r := baseSlice n r hrn
  let Si : Slice n r := distSlice n r i.1 hrn (Nat.le_of_lt_succ i.2)
  have h0 := congrArg (fun A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) =>
    A (delta (n := n) (r := r) T0) Si) hc
  -- The Kronecker evaluation makes the coefficient `c i` the only surviving term.
  have h0' :
      (∑ x ∈ s, if (x : ℕ) = (i : ℕ) then c x else 0) = 0 := by
    simpa [T0, Si, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      op_distKernel_delta_baseSlice_distSlice (n := n) (r := r) hrn] using h0
  have hsum :
      (∑ x ∈ s, if (x : ℕ) = (i : ℕ) then c x else 0) = c i := by
    have hsingle :
        (Finset.sum s fun x => if (x : ℕ) = (i : ℕ) then c x else 0) =
          (if (i : ℕ) = (i : ℕ) then c i else 0) := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro x hx hxne
        have hxne' : (x : ℕ) ≠ (i : ℕ) := by
          intro hxi
          apply hxne
          exact Fin.ext hxi
        simp [hxne']
      · intro hi_not
        exact False.elim (hi_not hi)
    change (Finset.sum s fun x => if (x : ℕ) = (i : ℕ) then c x else 0) = c i
    simpa using hsingle
  calc
    c i = (∑ x ∈ s, if (x : ℕ) = (i : ℕ) then c x else 0) := by
      simpa using hsum.symm
    _ = 0 := h0'

/-- Any kernel operator `op k` is a linear combination of the distance-class operators. -/
lemma op_eq_sum_distKernel {n r : ℕ} [DecidableEq (Fin n)]
    (k : ℕ → ℝ) :
    op (n := n) (r := r) k =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        (k (r - s)) • op (n := n) (r := r) (distKernel r s) := by
  classical
  refine LinearMap.ext ?_
  intro f
  funext S
  simp [SliceKernel.op_apply, SliceKernel.distKernel, smul_eq_mul]
  -- Swap the order of summation in the RHS.
  set A : Finset ℕ := Finset.range (maxDeg n r + 1) with hA
  set B : Finset (Slice n r) := Finset.univ with hB
  have hswap :
      (Finset.sum A fun s =>
          (k (r - s)) *
            (B.sum fun T => if r - (S.1 ∩ T.1).card = s then f T else 0))
        =
        B.sum fun T =>
          Finset.sum A fun s =>
            (k (r - s)) * (if r - (S.1 ∩ T.1).card = s then f T else 0) := by
    classical
    calc
      (Finset.sum A fun s =>
          (k (r - s)) *
            (B.sum fun T => if r - (S.1 ∩ T.1).card = s then f T else 0))
          =
          Finset.sum A fun s =>
            B.sum fun T =>
              (k (r - s)) * (if r - (S.1 ∩ T.1).card = s then f T else 0) := by
              simp [Finset.mul_sum, mul_comm]
      _ =
          B.sum fun T =>
            Finset.sum A fun s =>
              (k (r - s)) *
                (if r - (S.1 ∩ T.1).card = s then f T else 0) := by
              simpa [A, B] using
                (Finset.sum_comm (s := A) (t := B)
                  (f := fun s T =>
                    (k (r - s)) * (if r - (S.1 ∩ T.1).card = s then f T else 0)))
  rw [hswap]
  refine Finset.sum_congr rfl ?_
  intro T _hT
  have hinter_le_r : (S.1 ∩ T.1).card ≤ r := by
    have : (S.1 ∩ T.1).card ≤ S.1.card := Finset.card_le_card (Finset.inter_subset_left)
    simpa [S.2] using this
  -- The unique distance value is `s₀ = r - |S ∩ T|`, and it lies in `A`.
  let s₀ : ℕ := r - (S.1 ∩ T.1).card
  have hs₀_le : s₀ ≤ maxDeg n r := r_sub_card_inter_le_maxDeg (n := n) (r := r) S T
  have hs₀_mem : s₀ ∈ A := by
    have : s₀ < maxDeg n r + 1 := Nat.lt_succ_of_le hs₀_le
    simpa [hA] using (Finset.mem_range.2 this)
  -- Reduce the `s`-sum to the single surviving term `s = s₀`.
  have hinner :
      (Finset.sum A fun s =>
          (k (r - s)) * (if r - (S.1 ∩ T.1).card = s then f T else 0)) =
        (k (r - s₀)) * f T := by
    have hsingle :
        (Finset.sum A fun s =>
            (k (r - s)) * (if r - (S.1 ∩ T.1).card = s then f T else 0)) =
          (k (r - s₀)) * (if r - (S.1 ∩ T.1).card = s₀ then f T else 0) := by
      refine Finset.sum_eq_single s₀ ?_ ?_
      · intro s hs hsne
        have : r - (S.1 ∩ T.1).card ≠ s := by
          simpa [s₀] using hsne.symm
        simp [this]
      · intro hsnot
        exact False.elim (hsnot hs₀_mem)
    simpa [s₀] using hsingle
  have hrs₀ : r - s₀ = (S.1 ∩ T.1).card := by
    dsimp [s₀]
    exact Nat.sub_sub_self hinter_le_r
  rw [hinner]
  simp [hrs₀]

end SliceClassReps

end SliceKernel
