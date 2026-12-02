import Grassmann.Affine.Flat.Duality
import Grassmann.DegreeOne.GrassmannGraph

/-!
# Boolean degree one under Grassmann duality

The point and hyperplane coordinates exchange under the annihilator.
The hyperplane indicator is itself affine in the point indicators, using
the counts of points in a flat and in a hyperplane section of that flat.
-/

namespace Grassmann.DegreeOne.GrassmannGraph

open Grassmann.Affine
open scoped BigOperators Classical

noncomputable section

section Hyperplane

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype W]

/-- The projective point count for a subspace of dimension `k`. -/
theorem card_points_of_finrank {k : ℕ} (hW : Module.finrank K W = k) :
    Fintype.card (LinFlat K W 1) = ∑ i ∈ Finset.range k, Fintype.card K ^ i := by
  let : Fintype (Projectivization K W) := Fintype.ofFinite _
  rw [Fintype.card_congr (linFlatOneEquivProjective (K := K) (U := W)), Fintype.card_eq_nat_card,
    Projectivization.card_of_finrank K W hW, ← Fintype.card_eq_nat_card (α := K)]

omit [Fintype K] in
/-- A hyperplane section of a flat has one dimension
less unless the whole flat is contained. -/
theorem finrank_flat_inf_hyperplane {n k : ℕ} (hW : Module.finrank K W = n)
    (hn : 0 < n) (π : LinFlat K W (n - 1)) (T : LinFlat K W k) :
    Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) =
      if T.carrier ≤ π.carrier then k else k - 1 := by
  split
  · rename_i h
    rw [inf_eq_left.mpr h, T.finrank_eq]
  · rename_i h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T.carrier π.carrier
    rw [T.finrank_eq, π.finrank_eq] at hsum
    have hsup_le : Module.finrank K (T.carrier ⊔ π.carrier : Submodule K W) ≤ n := by
      simpa [finrank_top, hW] using
        Submodule.finrank_mono (show T.carrier ⊔ π.carrier ≤ (⊤ : Submodule K W) from le_top)
    have hinf_le : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) ≤ k := by
      simpa [T.finrank_eq] using
        Submodule.finrank_mono (show T.carrier ⊓ π.carrier ≤ T.carrier from inf_le_left)
    have hinf_ne : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) ≠ k := by
      intro heq
      have hcarrier : T.carrier ⊓ π.carrier = T.carrier :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans T.finrank_eq.symm)
      exact h (hcarrier ▸ inf_le_right)
    omega

/-- Incidence counts in the flat give an affine expression for the
hyperplane indicator in the point coordinates. -/
theorem hyperplaneIndicator_eq_point_sum {n k : ℕ} (hW : Module.finrank K W = n)
    (hn : 0 < n) (hk : 0 < k) (π : LinFlat K W (n - 1)) (T : LinFlat K W k) :
    hyperplaneIndicator π T =
      ((∑ p : LinFlat K W 1,
          (if p.carrier ≤ π.carrier then (1 : ℝ) else 0) * pointIndicator p T) -
        ∑ i ∈ Finset.range (k - 1), (Fintype.card K : ℝ) ^ i) /
      (Fintype.card K : ℝ) ^ (k - 1) := by
  let I : LinFlat K W (Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W)) :=
    ⟨T.carrier ⊓ π.carrier, rfl⟩
  let e : {p : LinFlat K W 1 // p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} ≃
      I.Below 1 :=
    { toFun := fun p => ⟨p.1, le_inf p.2.2 p.2.1⟩
      invFun := fun p => ⟨p.1, p.2.trans inf_le_right, p.2.trans inf_le_left⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum :
      (∑ p : LinFlat K W 1,
          (if p.carrier ≤ π.carrier then (1 : ℝ) else 0) * pointIndicator p T) =
      ∑ i ∈ Finset.range (Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W)),
        (Fintype.card K : ℝ) ^ i := by
    calc
      _ = ∑ p : LinFlat K W 1,
          if p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hpπ : p.carrier ≤ π.carrier <;>
          by_cases hpT : p.carrier ≤ T.carrier <;>
          simp [pointIndicator, hpπ, hpT]
      _ = (Fintype.card {p : LinFlat K W 1 //
          p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} : ℝ) :=
        sum_ite_one_eq_card_subtype _
      _ = _ := by
        rw [Fintype.card_congr e, Fintype.card_congr (LinFlat.belowEquivSubspace I),
          card_points_of_finrank I.finrank_eq]
        push_cast
        rfl
  rw [hsum, finrank_flat_inf_hyperplane hW hn π T, hyperplaneIndicator]
  by_cases h : T.carrier ≤ π.carrier
  · have hsucc :
        (∑ i ∈ Finset.range k, (Fintype.card K : ℝ) ^ i) =
          (∑ i ∈ Finset.range (k - 1), (Fintype.card K : ℝ) ^ i) +
            (Fintype.card K : ℝ) ^ (k - 1) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
    rw [ite_eq_left h, ite_eq_left h, hsucc]
    have hq : (Fintype.card K : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
    rw [add_sub_cancel_left, div_self (pow_ne_zero _ hq)]
  · simp [h]

end Hyperplane

section Transport

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype (Module.Dual K V)] {n k l : ℕ}

/-- Pulling back along an affine expression for each coordinate preserves
Boolean degree one. -/
lemma isBooleanDegreeOne_comp_of_coord {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
    {u : ι → X → ℝ} {v : κ → Y → ℝ} {f : X → ℝ}
    (g : Y → X) (a : ι → ℝ) (b : ι → κ → ℝ)
    (hcoord : ∀ i y, u i (g y) = a i + ∑ j, b i j * v j y)
    (hf : IsBooleanDegreeOne u f) : IsBooleanDegreeOne v (f ∘ g) := by
  obtain ⟨hbool, c, w, hw⟩ := hf
  refine ⟨fun y => hbool (g y), c + ∑ i, w i * a i, fun j => ∑ i, w i * b i j, ?_⟩
  intro y
  change f (g y) = _
  rw [hw]
  simp_rw [hcoord, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc, Finset.sum_comm (f := fun i j => w i * (b i j * v j y))]
  simp only [Finset.sum_mul, mul_assoc]

/-- Hyperplane coordinates give Boolean degree one in point coordinates. -/
lemma isBooleanDegreeOne_of_hyperplane_coord {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module K W] [Fintype W] {s : ℕ} (hW : Module.finrank K W = n)
    (hn : 0 < n) (hs : 0 < s) (π : ι → LinFlat K W (n - 1))
    {f : LinFlat K W s → ℝ} (hf : IsBooleanDegreeOne (fun i => hyperplaneIndicator (π i)) f) :
    IsBooleanDegreeOne pointIndicator f := by
  let q : ℝ := Fintype.card K
  let scale := q ^ (s - 1)
  let offset := ∑ i ∈ Finset.range (s - 1), q ^ i
  change IsBooleanDegreeOne pointIndicator (f ∘ id)
  apply isBooleanDegreeOne_comp_of_coord id (fun _ => -(offset / scale))
    (fun i p => (if p.carrier ≤ (π i).carrier then 1 else 0) / scale) ?_ hf
  intro i T
  change hyperplaneIndicator (π i) T = _
  rw [hyperplaneIndicator_eq_point_sum hW hn hs]
  change ((_ - offset) / scale) = _
  rw [sub_div, sub_eq_neg_add]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Annihilator duality preserves Boolean degree one on flats of positive
complementary dimension. -/
theorem isBooleanDegreeOne_dualPullback (hV : Module.finrank K V = n)
    (hkl : k + l = n) (hl : 0 < l) {f : LinFlat K V k → ℝ}
    (hf : IsBooleanDegreeOne pointIndicator f) :
    IsBooleanDegreeOne pointIndicator (f ∘ (LinFlat.dualEquiv (hkl.trans hV.symm)).symm) := by
  let E := LinFlat.dualEquiv (hkl.trans hV.symm)
  have hdual : Module.finrank K (Module.Dual K V) = n := by
    rw [Subspace.dual_finrank_eq, hV]
  have hcoord :
      ∀ p T, pointIndicator p (E.symm T) = hyperplaneIndicator (dualHyperplaneOfPoint' hV p) T := by
    intro p T
    have hinc : p.carrier ≤ (E.symm T).carrier ↔
        T.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier := by
      simpa [E, dualHyperplaneOfPoint'] using
        (LinFlat.carrier_le_dualEquiv_iff (show 1 + (n - 1) = Module.finrank K V by omega) T p).symm
    simp only [pointIndicator, hyperplaneIndicator, hinc]
  obtain ⟨hbool, c, w, hw⟩ := hf
  apply isBooleanDegreeOne_of_hyperplane_coord hdual (by omega) hl (dualHyperplaneOfPoint' hV)
  refine ⟨fun T => hbool (E.symm T), c, w, fun T => ?_⟩
  simpa only [Function.comp_apply, hcoord] using hw (E.symm T)

/-- Boolean degree one is invariant under duality for positive ranks on
both sides. -/
theorem isBooleanDegreeOne_dualPullback_iff (hV : Module.finrank K V = n)
    (hkl : k + l = n) (hk : 0 < k) (hl : 0 < l) (f : LinFlat K V k → ℝ) :
    IsBooleanDegreeOne pointIndicator (f ∘ (LinFlat.dualEquiv (hkl.trans hV.symm)).symm) ↔
      IsBooleanDegreeOne pointIndicator f := by
  refine ⟨?_, isBooleanDegreeOne_dualPullback hV hkl hl⟩
  let E := LinFlat.dualEquiv (hkl.trans hV.symm)
  have hcoord : ∀ r S, pointIndicator r (E S) = hyperplaneIndicator (hyperplaneOfDualPoint' hV r) S := by
    intro r S
    have hinc : r.carrier ≤ (E S).carrier ↔ S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier :=
      LinFlat.carrier_le_dualEquiv_iff (hkl.trans hV.symm) r S
    simp only [pointIndicator, hyperplaneIndicator, hinc]
  rintro ⟨hbool, c, w, hw⟩
  apply isBooleanDegreeOne_of_hyperplane_coord hV (by omega) hk (hyperplaneOfDualPoint' hV)
  refine ⟨fun S => ?_, c, w, fun S => ?_⟩
  · simpa only [E, Function.comp_apply, Equiv.symm_apply_apply] using hbool (E S)
  · have h := hw (E S)
    simp only [Function.comp_apply, hcoord] at h
    simpa only [E, Equiv.symm_apply_apply] using h

omit [Fintype (Module.Dual K V)] in
/-- All trivial forms on complementary dual flats transport back to the
original space. Points and hyperplanes exchange, including in the
nonincident point–hyperplane form. -/
theorem isTrivial_of_dualEquiv_pullback (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (hkl : k + l = n) {f : LinFlat K V k → ℝ}
    (ht : IsTrivial (show Module.finrank K (Module.Dual K V) = n by
      rw [Subspace.dual_finrank_eq, hV]) (f ∘ (LinFlat.dualEquiv (hkl.trans hV.symm)).symm)) :
    IsTrivial hV f := by
  let E := LinFlat.dualEquiv (hkl.trans hV.symm)
  let g := f ∘ E.symm
  have pull (a : LinFlat K (Module.Dual K V) l → ℝ) (h : g = a) :
      f = a ∘ E := by
    funext S
    simpa [g, Function.comp_def] using congrFun h (E S)
  have pullForm (a : LinFlat K (Module.Dual K V) l → ℝ) (b : LinFlat K V k → ℝ)
      (hab : a ∘ E = b) (h : g = a ∨ g = fun T => 1 - a T) :
      f = b ∨ f = fun S => 1 - b S := by
    rcases h with h | h
    · exact Or.inl ((pull a h).trans hab)
    · right
      rw [pull _ h, ← hab]
      rfl
  have pointInc (r : LinFlat K (Module.Dual K V) 1) (S : LinFlat K V k) :
      r.carrier ≤ (E S).carrier ↔ S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier :=
    LinFlat.carrier_le_dualEquiv_iff (hkl.trans hV.symm) r S
  have hyperplaneInc (π : LinFlat K (Module.Dual K V) (n - 1)) (S : LinFlat K V k) :
      (E S).carrier ≤ π.carrier ↔ (pointOfDualHyperplane' hV hn π).carrier ≤ S.carrier := by
    let E₁ : LinFlat K V 1 ≃ LinFlat K (Module.Dual K V) (n - 1) :=
      LinFlat.dualEquiv (by omega)
    have hπ : E₁ (pointOfDualHyperplane' hV hn π) = π :=
      E₁.apply_symm_apply π
    have hi := LinFlat.dualEquiv_carrier_le_dualEquiv_iff
      (i := 1) (j := n - 1) (by omega) (hkl.trans hV.symm)
      (pointOfDualHyperplane' hV hn π) S
    change (E S).carrier ≤ (E₁ (pointOfDualHyperplane' hV hn π)).carrier ↔ _ at hi
    simpa only [hπ] using hi
  rcases ht with h | h | ⟨r, h⟩ | ⟨π, h⟩ | ⟨r, π, hnoninc, h⟩
  · exact Or.inl (pull _ h)
  · exact Or.inr (Or.inl (pull _ h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hyperplaneOfDualPoint' hV r, ?_⟩)))
    apply pullForm (pointIndicator r) _ _ h
    funext S
    simp only [Function.comp_apply, pointIndicator, hyperplaneIndicator, pointInc]
  · refine Or.inr (Or.inr (Or.inl ⟨pointOfDualHyperplane' hV hn π, ?_⟩))
    apply pullForm (hyperplaneIndicator π) _ _ h
    funext S
    simp only [Function.comp_apply, pointIndicator, hyperplaneIndicator, hyperplaneInc]
  · refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨pointOfDualHyperplane' hV hn π, hyperplaneOfDualPoint' hV r,
        (dual_nonincidence hV hn r π).mp hnoninc, ?_⟩)))
    apply pullForm (pointOrHyperplaneIndicator r π) _ _ h
    funext S
    simp only [Function.comp_apply, pointOrHyperplaneIndicator, pointInc, hyperplaneInc, or_comm]

end Transport

end

end Grassmann.DegreeOne.GrassmannGraph
