import Grassmann.DegreeOne.Polar.RankThreeIncidence

/-!
# Reconstruction of degree-one functions in rank three

The checked integer relations on point incidence also hold for the affine
combinations in Boolean degree one. The 35 selected plane values therefore
determine all 105 values.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine
open scoped BigOperators Classical

lemma weightedSum_intCast (r : List (Fin 35 × ℤ)) (v : Fin 35 → ℤ) :
    ((weightedSum (R := ℤ) r v : ℤ) : ℝ) = weightedSum r (fun j => (v j : ℝ)) := by
  induction r with
  | nil => simp [weightedSum]
  | cons a r ih =>
    rcases a with ⟨j, c⟩
    change ((c * v j + weightedSum r v : ℤ) : ℝ) =
      (c : ℝ) * (v j : ℝ) + weightedSum r (fun k => (v k : ℝ))
    simp only [Int.cast_add, Int.cast_mul, ih]

lemma weightedSum_zero (r : List (Fin 35 × ℤ)) :
    weightedSum r (fun _ => (0 : ℝ)) = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨j, c⟩
    simp [weightedSum, ih]

lemma weightedSum_add (r : List (Fin 35 × ℤ)) (v w : Fin 35 → ℝ) :
    weightedSum r (fun j => v j + w j) = weightedSum r v + weightedSum r w := by
  induction r with
  | nil => simp [weightedSum]
  | cons a r ih =>
    rcases a with ⟨j, c⟩
    simp only [weightedSum, ih]
    ring

lemma weightedSum_const_mul (r : List (Fin 35 × ℤ)) (a : ℝ) (v : Fin 35 → ℝ) :
    weightedSum r (fun j => a * v j) = a * weightedSum r v := by
  induction r with
  | nil => simp [weightedSum]
  | cons b r ih =>
    rcases b with ⟨j, c⟩
    simp only [weightedSum, ih]
    ring

lemma weightedSum_finsetSum {ι : Type*} (r : List (Fin 35 × ℤ)) (s : Finset ι)
    (f : ι → Fin 35 → ℝ) :
    weightedSum r (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, weightedSum r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedSum_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, weightedSum_add, ih]

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

local notation "PolarDegreeOne" =>
  IsBooleanDegreeOne
    (fun p : LinFlat (ZMod 2) V 1 =>
      GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2))

omit [Fintype V] in
def planeAt (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) (i : Fin 105) :
    IsotropicSpace Q 2 :=
  planeOfKey e he (keyAt i)

omit [Fintype V] in
lemma planeAt_surjective (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) :
    Function.Surjective (planeAt e he) :=
  (planeOfKey_surjective e he).comp planeIndexEquiv.surjective

lemma pointIndicator_relation (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (i : Fin 105) (p : LinFlat (ZMod 2) V 1) :
    weightedSum (relation i) (fun j =>
        GrassmannGraph.pointIndicator p (planeAt e he (selectedIndex j)).1) =
      GrassmannGraph.pointIndicator p (planeAt e he i).1 := by
  obtain ⟨x, _, hx, hspan⟩ := exists_point_generator p
  have hn : e x ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  have h (a : Fin 105) : GrassmannGraph.pointIndicator p (planeAt e he a).1 = (incidence a (e x) : ℝ) := by
    have hle : p.carrier ≤ (planeAt e he a).1.carrier ↔ (keyAt a).contains (e x) := by
      rw [← hspan, Submodule.span_singleton_le_iff_mem]
      exact (mem_planeOfKey e he (keyAt a) x).trans (or_iff_right hn)
    unfold GrassmannGraph.pointIndicator incidence
    by_cases hk : (keyAt a).contains (e x)
    · rw [ite_eq_left (hle.mpr hk), ite_eq_left hk]
      norm_num
    · rw [ite_eq_right (fun h => hk (hle.mp h)), ite_eq_right hk]
      norm_num
  simp only [h, ← weightedSum_intCast, relation_incidence]

/-- The selected plane values determine every Boolean degree-one value. -/
theorem reconstruct_degreeOne (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (f : IsotropicSpace Q 2 → ℝ) (hf : PolarDegreeOne f) (i : Fin 105) :
    f (planeAt e he i) = weightedSum (relation i) (fun j => f (planeAt e he (selectedIndex j))) := by
  obtain ⟨_, c, w, hw⟩ := hf
  have hc : weightedSum (relation i) (fun _ => c) = c := by
    have h1 : weightedSum (relation i) (fun _ => (1 : ℝ)) = 1 := by
      simpa only [weightedSum_intCast, Int.cast_one] using
        congrArg (fun z : ℤ => (z : ℝ)) (relation_constant i)
    calc
      _ = weightedSum (relation i) (fun _ => c * 1) := by simp
      _ = _ := by rw [weightedSum_const_mul, h1, mul_one]
  simp only [hw, Function.comp_apply, toLinFlat]
  rw [weightedSum_add, hc, weightedSum_finsetSum]
  simp_rw [weightedSum_const_mul, pointIndicator_relation e he]

theorem degreeOne_eq_of_selected_eq (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    {f g : IsotropicSpace Q 2 → ℝ} (hf : PolarDegreeOne f) (hg : PolarDegreeOne g)
    (h : ∀ j, f (planeAt e he (selectedIndex j)) = g (planeAt e he (selectedIndex j))) :
    f = g := by
  funext S
  obtain ⟨i, rfl⟩ := planeAt_surjective e he S
  rw [reconstruct_degreeOne e he f hf, reconstruct_degreeOne e he g hg]
  simp only [h]

end Grassmann.DegreeOne.Polar.RankThree
