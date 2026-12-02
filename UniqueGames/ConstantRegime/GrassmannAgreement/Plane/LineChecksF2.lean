import Boolean.FiniteGroup.Cayley
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairPointsF2

/-!
# Concrete point-pair BLR line checks

This file turns the three point-pair BLR checks into an actual Lean predicate.
For a nondegenerate pair `(x, y)` over `F₂`, the checks are the three good-face
incidence predicates on the lines spanned by `x`, `y`, and `x + y` inside `span{x, y}`.
Degenerate pairs auto-pass, and the three checks imply the BLR equation for the plurality
line function.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PlaneLineChecks

variable (X : Type*) [AddCommGroup X] [Module F2 X]

local instance instFactNatPrimeTwo_planeLineChecks : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLineChecks : NeZero 2 :=
  ⟨by decide⟩

/-- Degenerate point-pair BLR cases over `F₂`. -/
def BLRDegenerate (x y : X) : Prop :=
  x = 0 ∨ y = 0 ∨ x = y

omit [Module F2 X] in
theorem not_BLRDegenerate_left_ne_zero {x y : X}
    (h : ¬ BLRDegenerate X x y) : x ≠ 0 := by
  intro hx
  exact h (Or.inl hx)

omit [Module F2 X] in
theorem not_BLRDegenerate_right_ne_zero {x y : X}
    (h : ¬ BLRDegenerate X x y) : y ≠ 0 := by
  intro hy
  exact h (Or.inr (Or.inl hy))

omit [Module F2 X] in
theorem not_BLRDegenerate_ne {x y : X}
    (h : ¬ BLRDegenerate X x y) : x ≠ y := by
  intro hxy
  exact h (Or.inr (Or.inr hxy))

theorem not_BLRDegenerate_add_ne_zero {x y : X}
    (h : ¬ BLRDegenerate X x y) : x + y ≠ 0 := by
  intro hxy
  exact not_BLRDegenerate_ne X h (eq_of_add_eq_zero_F2 X hxy)

/-- Nonzero distinct points over `F₂` are linearly independent. -/
theorem f2_linearIndependent_pair_of_nonzero_ne {x y : X}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    LinearIndependent F2 ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  intro a
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · intro h0y
    exact hy (by simpa [eq_comm] using h0y)
  · intro h1xy
    exact hxy (by simpa using h1xy)

/-- The binary plane spanned by a nondegenerate pair. -/
noncomputable def grassmannPlaneOfNondegeneratePair (x y : X)
    (h : ¬ BLRDegenerate X x y) : GrassmannSubspace F2 X 2 :=
  let fam : Fin 2 → X := ![x, y]
  { carrier := Submodule.span F2 (Set.range fam)
    finrank_eq := by
      have hli : LinearIndependent F2 fam := by
        have hx : x ≠ 0 := not_BLRDegenerate_left_ne_zero X h
        have hy : y ≠ 0 := not_BLRDegenerate_right_ne_zero X h
        have hxy : x ≠ y := not_BLRDegenerate_ne X h
        simpa [fam] using f2_linearIndependent_pair_of_nonzero_ne X hx hy hxy
      simpa [fam] using finrank_span_eq_card hli }

theorem left_mem_grassmannPlaneOfNondegeneratePair {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    x ∈ (grassmannPlaneOfNondegeneratePair X x y h : Submodule F2 X) := by
  classical
  unfold grassmannPlaneOfNondegeneratePair
  exact Submodule.subset_span ⟨0, by simp⟩

theorem right_mem_grassmannPlaneOfNondegeneratePair {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    y ∈ (grassmannPlaneOfNondegeneratePair X x y h : Submodule F2 X) := by
  classical
  unfold grassmannPlaneOfNondegeneratePair
  exact Submodule.subset_span ⟨1, by simp⟩

theorem add_mem_grassmannPlaneOfNondegeneratePair {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    x + y ∈ (grassmannPlaneOfNondegeneratePair X x y h : Submodule F2 X) :=
  (grassmannPlaneOfNondegeneratePair X x y h : Submodule F2 X).add_mem
    (left_mem_grassmannPlaneOfNondegeneratePair X h)
    (right_mem_grassmannPlaneOfNondegeneratePair X h)

/-- The `x` line inside the plane spanned by a nondegenerate pair. -/
noncomputable def grassmannPlanePairLine₀ {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    GrassmannFaceUnder F2 X (r := 1) (grassmannPlaneOfNondegeneratePair X x y h) :=
  grassmannLineFaceOfNonzeroMem X
    (grassmannPlaneOfNondegeneratePair X x y h) x
    (not_BLRDegenerate_left_ne_zero X h)
    (left_mem_grassmannPlaneOfNondegeneratePair X h)

/-- The `y` line inside the plane spanned by a nondegenerate pair. -/
noncomputable def grassmannPlanePairLine₁ {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    GrassmannFaceUnder F2 X (r := 1) (grassmannPlaneOfNondegeneratePair X x y h) :=
  grassmannLineFaceOfNonzeroMem X
    (grassmannPlaneOfNondegeneratePair X x y h) y
    (not_BLRDegenerate_right_ne_zero X h)
    (right_mem_grassmannPlaneOfNondegeneratePair X h)

/-- The `x + y` line inside the plane spanned by a nondegenerate pair. -/
noncomputable def grassmannPlanePairLine₂ {x y : X}
    (h : ¬ BLRDegenerate X x y) :
    GrassmannFaceUnder F2 X (r := 1) (grassmannPlaneOfNondegeneratePair X x y h) :=
  grassmannLineFaceOfNonzeroMem X
    (grassmannPlaneOfNondegeneratePair X x y h) (x + y)
    (not_BLRDegenerate_add_ne_zero X h)
    (add_mem_grassmannPlaneOfNondegeneratePair X h)

/--
Concrete point-pair BLR line checks.  Degenerate BLR inputs auto-pass; otherwise the three
checks are good-face incidence on the `x`, `y`, and `x + y` lines in `span{x, y}`.
-/
def planeBLRLineCheck
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L) :
    Fin 3 → X → X → Prop := by
  classical
  exact fun i x y =>
    if h : BLRDegenerate X x y then True
    else
      if i = 0 then
        grassmannGoodFace F2 X (r := 1) (k := 2) f g
          (grassmannPlaneOfNondegeneratePair X x y h)
          (grassmannPlanePairLine₀ X h)
      else if i = 1 then
        grassmannGoodFace F2 X (r := 1) (k := 2) f g
          (grassmannPlaneOfNondegeneratePair X x y h)
          (grassmannPlanePairLine₁ X h)
      else
        grassmannGoodFace F2 X (r := 1) (k := 2) f g
          (grassmannPlaneOfNondegeneratePair X x y h)
          (grassmannPlanePairLine₂ X h)

/-- The three concrete point-pair line checks imply BLR additivity. -/
theorem planeBLRLineCheck_all_implies_blr
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L)
    (x y : X)
    (hchecks : ∀ i : Fin 3, planeBLRLineCheck X f g i x y) :
    pluralityLineFunction X g x + pluralityLineFunction X g y =
      pluralityLineFunction X g (x + y) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact pluralityLineFunction_blr_zero_left X g y
  by_cases hy : y = 0
  · subst y
    exact pluralityLineFunction_blr_zero_right X g x
  by_cases hxy : x = y
  · subst y
    exact pluralityLineFunction_blr_equal X g x
  have hnd : ¬ BLRDegenerate X x y := by
    intro hdeg
    rcases hdeg with hx0 | hy0 | hxy'
    · exact hx hx0
    · exact hy hy0
    · exact hxy hxy'
  let P := grassmannPlaneOfNondegeneratePair X x y hnd
  have hgood_x :
      grassmannGoodFace F2 X (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem X P x
          (not_BLRDegenerate_left_ne_zero X hnd)
          (left_mem_grassmannPlaneOfNondegeneratePair X hnd)) := by
    have h0 := hchecks 0
    simp [planeBLRLineCheck, hnd, grassmannPlanePairLine₀] at h0
    exact h0
  have hgood_y :
      grassmannGoodFace F2 X (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem X P y
          (not_BLRDegenerate_right_ne_zero X hnd)
          (right_mem_grassmannPlaneOfNondegeneratePair X hnd)) := by
    have h1 := hchecks 1
    simp [planeBLRLineCheck, hnd, grassmannPlanePairLine₁] at h1
    exact h1
  have hgood_xy :
      grassmannGoodFace F2 X (r := 1) (k := 2) f g P
        (grassmannLineFaceOfNonzeroMem X P (x + y)
          (not_BLRDegenerate_add_ne_zero X hnd)
          (add_mem_grassmannPlaneOfNondegeneratePair X hnd)) := by
    have h2 := hchecks 2
    simp [planeBLRLineCheck, hnd, grassmannPlanePairLine₂] at h2
    exact h2
  exact blr_point_of_three_good_line_faces_concrete X f g P
    (not_BLRDegenerate_left_ne_zero X hnd)
    (not_BLRDegenerate_right_ne_zero X hnd)
    (not_BLRDegenerate_add_ne_zero X hnd)
    (left_mem_grassmannPlaneOfNondegeneratePair X hnd)
    (right_mem_grassmannPlaneOfNondegeneratePair X hnd)
    (add_mem_grassmannPlaneOfNondegeneratePair X hnd)
    hgood_x hgood_y hgood_xy

end PlaneLineChecks

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
