import Grassmann.Pseudorandom.AppendixA.GraphNormalForm

/-!
# Graph parametrizations of product submodules over their projections

The proofs of Lemmas A.1 and A.3 in Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), work with projection subspaces such
as `W_P` and `W_Q` (the projections of `W ⊆ P ⊕ Q` onto `P` and `Q`), not only with product
submodules that project onto the whole ambient coordinate.  This file shows that a submodule
`C ≤ A × B` meeting `0 × B` trivially is the graph of a linear map from its first projection to
`B` (`productFstRangeGraphLift`), and symmetrically for the second projection when `C` meets
`A × 0` trivially.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/--
If `C` has no vertical part, first projection gives a linear equivalence from
`C` to its first-coordinate projection range.
-/
def productFstRangeEquiv (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    C ≃ₗ[R] productFstRange C :=
  LinearEquiv.ofBijective (productFstToRange C)
    ⟨by
      intro x y hxy
      apply (productFstOn_injective_iff_disjoint_range_inr C).mpr hdis
      exact congrArg Subtype.val hxy,
    productFstToRange_surjective C⟩

/--
If `C` has no horizontal part, second projection gives a linear equivalence from
`C` to its second-coordinate projection range.
-/
def productSndRangeEquiv (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    C ≃ₗ[R] productSndRange C :=
  LinearEquiv.ofBijective (productSndToRange C)
    ⟨by
      intro x y hxy
      apply (productSndOn_injective_iff_disjoint_range_inl C).mpr hdis
      exact congrArg Subtype.val hxy,
    productSndToRange_surjective C⟩

/-- For `C` meeting `0 × B` trivially, the linear map sending `a` in the first projection of `C` to
the unique `b` with `(a, b) ∈ C`. -/
def productFstRangeGraphMap (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    productFstRange C →ₗ[R] B :=
  (productSndOn C).comp (productFstRangeEquiv C hdis).symm.toLinearMap

/-- The graph lift `a ↦ (a, productFstRangeGraphMap C hdis a)` from the first projection of `C`
into `A × B`; its range is `C`. -/
def productFstRangeGraphLift (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    productFstRange C →ₗ[R] A × B :=
  (productFstRange C).subtype.prod (productFstRangeGraphMap C hdis)

@[simp] theorem productFstRangeGraphLift_apply
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    (a : productFstRange C) :
    productFstRangeGraphLift C hdis a = ((a : A), productFstRangeGraphMap C hdis a) :=
  rfl

/-- The embedded graph lift over the first projection range is injective. -/
theorem productFstRangeGraphLift_injective
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    Function.Injective (productFstRangeGraphLift C hdis) := by
  intro a a' haa'
  apply Subtype.ext
  exact congrArg Prod.fst haa'

/-- The embedded first-range graph lift preserves linear independence. -/
theorem linearIndependent_productFstRangeGraphLift
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    {u : ι → productFstRange C} (hu : LinearIndependent R u) :
    LinearIndependent R (fun i => productFstRangeGraphLift C hdis (u i)) := by
  have hker : LinearMap.ker (productFstRangeGraphLift C hdis) = ⊥ := by
    ext a
    constructor
    · intro ha
      exact Subtype.ext (congrArg Prod.fst ha)
    · intro ha
      rw [Submodule.mem_bot] at ha
      rw [ha]
      simp
  simpa [Function.comp_def] using
    LinearIndependent.map (R := R) (v := u) hu (f := productFstRangeGraphLift C hdis) (by
      rw [hker]
      exact disjoint_bot_right)

/--
When `C` has no vertical part, it is exactly the range of its graph lift over
the first projection subspace.
-/
theorem range_productFstRangeGraphLift
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    LinearMap.range (productFstRangeGraphLift C hdis) = C := by
  let e : C ≃ₗ[R] productFstRange C := productFstRangeEquiv C hdis
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change ((a : A), productFstRangeGraphMap C hdis a) ∈ C
    let y : C := e.symm a
    have hy_fst_sub : productFstToRange C y = a := by
      change e (e.symm a) = a
      exact e.apply_symm_apply a
    have hy_fst : y.1.1 = (a : A) := congrArg Subtype.val hy_fst_sub
    have hpair : ((a : A), productFstRangeGraphMap C hdis a) = y.1 := by
      ext
      · exact hy_fst.symm
      · rfl
    rw [hpair]
    exact y.2
  · intro hx
    let y : C := ⟨x, hx⟩
    let a : productFstRange C := productFstToRange C y
    refine ⟨a, ?_⟩
    change ((a : A), productFstRangeGraphMap C hdis a) = x
    have hsymm : e.symm a = y := by
      change e.symm (e y) = y
      exact e.symm_apply_apply y
    ext
    · rfl
    · change productSndOn C (e.symm a) = x.2
      rw [hsymm]
      rfl

/-- For `C` meeting `A × 0` trivially, the linear map sending `b` in the second projection of `C` to
the unique `a` with `(a, b) ∈ C`. -/
def productSndRangeReverseGraphMap (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    productSndRange C →ₗ[R] A :=
  (productFstOn C).comp (productSndRangeEquiv C hdis).symm.toLinearMap

/-- The reverse graph lift `b ↦ (productSndRangeReverseGraphMap C hdis b, b)` from the second
projection of `C` into `A × B`; its range is `C`. -/
def productSndRangeReverseGraphLift (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    productSndRange C →ₗ[R] A × B :=
  (productSndRangeReverseGraphMap C hdis).prod (productSndRange C).subtype

@[simp] theorem productSndRangeReverseGraphLift_apply
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    (b : productSndRange C) :
    productSndRangeReverseGraphLift C hdis b =
      (productSndRangeReverseGraphMap C hdis b, (b : B)) :=
  rfl

/-- The embedded reverse graph lift over the second projection range is injective. -/
theorem productSndRangeReverseGraphLift_injective
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    Function.Injective (productSndRangeReverseGraphLift C hdis) := by
  intro b b' hbb'
  apply Subtype.ext
  exact congrArg Prod.snd hbb'

/-- The embedded second-range reverse graph lift preserves linear independence. -/
theorem linearIndependent_productSndRangeReverseGraphLift
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    {u : ι → productSndRange C} (hu : LinearIndependent R u) :
    LinearIndependent R (fun i => productSndRangeReverseGraphLift C hdis (u i)) := by
  have hker : LinearMap.ker (productSndRangeReverseGraphLift C hdis) = ⊥ := by
    ext b
    constructor
    · intro hb
      exact Subtype.ext (congrArg Prod.snd hb)
    · intro hb
      rw [Submodule.mem_bot] at hb
      rw [hb]
      simp
  simpa [Function.comp_def] using
    LinearIndependent.map (R := R) (v := u) hu
      (f := productSndRangeReverseGraphLift C hdis) (by
        rw [hker]
        exact disjoint_bot_right)

/--
When `C` has no horizontal part, it is exactly the range of its reverse graph
lift over the second projection subspace.
-/
theorem range_productSndRangeReverseGraphLift
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    LinearMap.range (productSndRangeReverseGraphLift C hdis) = C := by
  let e : C ≃ₗ[R] productSndRange C := productSndRangeEquiv C hdis
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    change (productSndRangeReverseGraphMap C hdis b, (b : B)) ∈ C
    let y : C := e.symm b
    have hy_snd_sub : productSndToRange C y = b := by
      change e (e.symm b) = b
      exact e.apply_symm_apply b
    have hy_snd : y.1.2 = (b : B) := congrArg Subtype.val hy_snd_sub
    have hpair : (productSndRangeReverseGraphMap C hdis b, (b : B)) = y.1 := by
      ext
      · rfl
      · exact hy_snd.symm
    rw [hpair]
    exact y.2
  · intro hx
    let y : C := ⟨x, hx⟩
    let b : productSndRange C := productSndToRange C y
    refine ⟨b, ?_⟩
    change (productSndRangeReverseGraphMap C hdis b, (b : B)) = x
    have hsymm : e.symm b = y := by
      change e.symm (e y) = y
      exact e.symm_apply_apply y
    ext
    · change productFstOn C (e.symm b) = x.1
      rw [hsymm]
      rfl
    · rfl

end Grassmann.Pseudorandom
