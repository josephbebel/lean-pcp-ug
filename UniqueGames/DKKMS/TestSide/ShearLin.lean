import UniqueGames.DKKMS.TestSide.Shear

/-!
# Shears along a subspace

This file generalizes the rank-one shear `shear v ψ = id + ψ(·)·v` of
`UniqueGames.DKKMS.TestSide.Shear` to `shearLin φ = id + φ` for a linear `φ` with range in a
subspace `A` and vanishing on `A` (so `φ ∘ φ = 0`).  The rank-one case is
`φ = toSpanSingleton v ∘ ψ` with `ψ v = 0`.  Such a shear is an involution, fixes every subspace
killed by `φ`, preserves disjointness from `A`, the class `L ⊔ A` and the dimension, and is
determined on a subspace of `W` by its image when `W ⊓ A = ⊥` (`eq_of_map_shearLin_eq`).

Shears of this kind move a member of a window by a whole complement `C` of `W ⊓ H` inside `H` at
once, which is the comparison of `Zoom[Q, W]` with `Zoom[Q, W ⊔ H]` in the second half of the
test-side lemma of Section 3.5 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS).  The proof of that
comparison in `UniqueGames.DKKMS.TestSide.HalfTwo` instead adjoins one vector at a time with
rank-one shears and does not use this file.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-- The shear with displacement `φ`, the linear map `x ↦ x + φ x`. -/
def shearLin (φ : V →ₗ[F2] V) : V →ₗ[F2] V := LinearMap.id + φ

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem shearLin_apply (φ : V →ₗ[F2] V) (x : V) : shearLin φ x = x + φ x := rfl

/-! ## The displacement conditions

`φ` has image in `A` and vanishes on `A`, so the shear `id + φ` fixes `A` pointwise.
The displacement satisfies `φ ∘ φ = 0`, which in characteristic two makes the shear an involution.
-/

variable {A : Submodule F2 V} {φ : V →ₗ[F2] V}

omit [Finite V] [Module.Finite F2 V] in
/-- If `φ` has range in `A` and vanishes on `A`, then `shearLin φ` is an involution. -/
theorem shearLin_shearLin (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0) (x : V) :
    shearLin φ (shearLin φ x) = x := by
  have h2 : φ (φ x) = 0 := hker _ (hrange x)
  rw [shearLin_apply, shearLin_apply, map_add, h2, add_zero, add_assoc,
    add_self_eq_zero_F2, add_zero]

omit [Finite V] [Module.Finite F2 V] in
theorem shearLin_involutive (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0) :
    Function.Involutive (shearLin φ) := shearLin_shearLin hrange hker

omit [Finite V] [Module.Finite F2 V] in
theorem shearLin_injective (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0) :
    Function.Injective (shearLin φ) := (shearLin_involutive hrange hker).injective

/-! ## What it does to subspaces -/

omit [Finite V] [Module.Finite F2 V] in
/-- A subspace killed by the displacement is fixed pointwise. -/
theorem shearLin_eq_self {Q : Submodule F2 V} (hQ : ∀ x ∈ Q, φ x = 0) {x : V} (hx : x ∈ Q) :
    shearLin φ x = x := by
  rw [shearLin_apply, hQ x hx, add_zero]

omit [Finite V] [Module.Finite F2 V] in
theorem le_map_shearLin {Q L : Submodule F2 V} (hQ : ∀ x ∈ Q, φ x = 0) (hQL : Q ≤ L) :
    Q ≤ L.map (shearLin φ) :=
  fun x hx => ⟨x, hQL hx, shearLin_eq_self hQ hx⟩

omit [Finite V] [Module.Finite F2 V] in
/-- Every subspace `Y` containing the range of `φ` is mapped into itself by `shearLin φ`. -/
theorem map_shearLin_le {Y L : Submodule F2 V} (hrange : ∀ x, φ x ∈ Y) (hL : L ≤ Y) :
    L.map (shearLin φ) ≤ Y := by
  rintro _ ⟨x, hx, rfl⟩
  rw [shearLin_apply]
  exact Y.add_mem (hL hx) (hrange x)

omit [Finite V] [Module.Finite F2 V] in
/-- Disjointness from `A` is preserved: if `L ⊓ A = ⊥`, then `L.map (shearLin φ) ⊓ A = ⊥`. -/
theorem map_shearLin_inf_eq_bot (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0)
    {L : Submodule F2 V} (hL : L ⊓ A = ⊥) : L.map (shearLin φ) ⊓ A = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro y ⟨⟨x, hx, rfl⟩, hyA⟩
  have hxA : x ∈ A := by
    have hback : shearLin φ (shearLin φ x) ∈ A.map (shearLin φ) := ⟨_, hyA, rfl⟩
    rw [shearLin_shearLin hrange hker] at hback
    exact map_shearLin_le hrange (le_refl A) hback
  have hx0 : x = 0 := by
    have : x ∈ (L ⊓ A : Submodule F2 V) := Submodule.mem_inf.2 ⟨hx, hxA⟩
    rw [hL] at this
    exact this
  rw [hx0, map_zero]

omit [Finite V] [Module.Finite F2 V] in
/-- The class is unchanged: `L.map (shearLin φ) ⊔ A = L ⊔ A`. -/
theorem map_shearLin_sup_eq (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0)
    (L : Submodule F2 V) : L.map (shearLin φ) ⊔ A = L ⊔ A := by
  have hrange' : ∀ x, φ x ∈ (L ⊔ A : Submodule F2 V) :=
    fun x => (le_sup_right : A ≤ L ⊔ A) (hrange x)
  refine le_antisymm (sup_le (map_shearLin_le hrange' le_sup_left) le_sup_right)
    (sup_le ?_ le_sup_right)
  intro x hx
  have hinv : shearLin φ (shearLin φ x) = x := shearLin_shearLin hrange hker x
  have hmem : shearLin φ x ∈ L.map (shearLin φ) := ⟨x, hx, rfl⟩
  rw [← hinv, shearLin_apply]
  exact Submodule.add_mem _ ((le_sup_left : L.map (shearLin φ) ≤ _) hmem)
    ((le_sup_right : A ≤ _) (hrange _))

omit [Finite V] [Module.Finite F2 V] in
/-- The shear preserves the dimension of every subspace. -/
theorem finrank_map_shearLin (hrange : ∀ x, φ x ∈ A) (hker : ∀ x ∈ A, φ x = 0)
    (L : Submodule F2 V) :
    Module.finrank F2 (L.map (shearLin φ)) = Module.finrank F2 L :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (shearLin φ) (shearLin_injective hrange hker) L)).symm

/-! ## Distinct members shear to distinct images

The rank-one proof uses `⟨v⟩ ⊓ K = ⊥`.  Here the corresponding fact is `W ⊓ A = ⊥`: the
displacement space meets the window trivially, so a shear can never carry one window member onto
another.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- If `φ` and `φ'` have range in `A`, `W ⊓ A = ⊥`, and `L, L' ≤ W` have the same image under
`shearLin φ` and `shearLin φ'`, then `L = L'` and `φ = φ'` on `L`. -/
theorem eq_of_map_shearLin_eq {φ φ' : V →ₗ[F2] V} {W L L' : Submodule F2 V}
    (hrange : ∀ x, φ x ∈ A) (hrange' : ∀ x, φ' x ∈ A) (hWA : W ⊓ A = ⊥)
    (hLW : L ≤ W) (hLW' : L' ≤ W)
    (h : L.map (shearLin φ) = L'.map (shearLin φ')) :
    L = L' ∧ ∀ x ∈ L, φ x = φ' x := by
  have key : ∀ {B B' : Submodule F2 V} {χ χ' : V →ₗ[F2] V}, (∀ x, χ x ∈ A) → (∀ x, χ' x ∈ A) →
      B ≤ W → B' ≤ W → B.map (shearLin χ) ≤ B'.map (shearLin χ') →
      ∀ x ∈ B, x ∈ B' ∧ χ x = χ' x := by
    intro B B' χ χ' hχ hχ' hB hB' hsub x hx
    obtain ⟨x', hx', hxx⟩ := hsub ⟨x, hx, rfl⟩
    rw [shearLin_apply, shearLin_apply] at hxx
    -- `x + x' = χ x + χ' x' ∈ W ⊓ A = ⊥`
    have hzero : (x + x') + (χ x + χ' x') = 0 := by
      have hself : (x' + χ' x') + (x + χ x) = 0 := by
        rw [hxx]; exact add_self_eq_zero_F2 _
      rw [← hself]; abel
    have hdiff : x + x' = χ x + χ' x' := eq_of_add_eq_zero_F2 hzero
    have hmemW : x + x' ∈ W := W.add_mem (hB hx) (hB' hx')
    have hmemA : x + x' ∈ A := by
      rw [hdiff]; exact A.add_mem (hχ x) (hχ' x')
    have hx0 : x + x' = 0 := by
      have : x + x' ∈ (W ⊓ A : Submodule F2 V) := Submodule.mem_inf.2 ⟨hmemW, hmemA⟩
      rw [hWA] at this
      exact this
    have hxx' : x = x' := eq_of_add_eq_zero_F2 hx0
    refine ⟨hxx' ▸ hx', ?_⟩
    have hsum : χ x + χ' x' = 0 := by rw [← hdiff, hxx', add_self_eq_zero_F2]
    rw [hxx'] at hsum ⊢
    exact eq_of_add_eq_zero_F2 hsum
  refine ⟨le_antisymm ?_ ?_, fun x hx => (key hrange hrange' hLW hLW' (le_of_eq h) x hx).2⟩
  · exact fun x hx => (key hrange hrange' hLW hLW' (le_of_eq h) x hx).1
  · exact fun x hx => (key hrange' hrange hLW' hLW (le_of_eq h.symm) x hx).1

end UniqueGames.DKKMS
