import Grassmann.DegreeOne.RankTwoReduction
import GrassmannDegreeOne.ScalarFreeMarkerGluing
import GrassmannDegreeOne.HyperplaneCoordinateCount

/-!
# Binary Grassmann classification

The two Grassmannian models use the same incidence relation. The affine
constant in UGC's degree-one expression can be distributed over the points
of each positive-dimensional flat. This gives a common classification
statement, so the upstream restriction theorem can extend UGC's
rank-four base case to higher dimensions.
-/

namespace Grassmann.DegreeOne.GrassmannGraph

open Grassmann.Affine
open scoped BigOperators

noncomputable section

namespace GrassmannDegreeOneBridge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

/-- The two Grassmannian types package the same subspace and dimension. -/
def flatEquiv : LinFlat K V k ≃ GrassmannDegreeOne.Grassmannian K V k where
  toFun S := ⟨S.carrier, S.finrank_eq⟩
  invFun T := ⟨T.1, T.2⟩
  left_inv := fun _ => LinFlat.ext rfl
  right_inv := fun _ => Subtype.ext rfl

theorem pointIndicator_flatEquiv (p : GrassmannDegreeOne.Point K V) (S : LinFlat K V k) :
    GrassmannDegreeOne.pointIndicator K V p (flatEquiv S) =
      pointIndicator (linFlatOneEquivProjective.symm p) S := by
  classical
  change (if p.submodule ≤ S.carrier then (1 : ℝ) else 0) =
    (if p.submodule ≤ S.carrier then (1 : ℝ) else 0)
  rfl

/-- For a nonincident point and hyperplane, their two indicator events
are disjoint on the Grassmannian. -/
theorem indicator_add_eq_union {n : ℕ} (p : LinFlat K V 1) (π : LinFlat K V n)
    (hnon : ¬p.carrier ≤ π.carrier) (S : LinFlat K V k) :
    pointIndicator p S + hyperplaneIndicator π S = pointOrHyperplaneIndicator p π S := by
  classical
  by_cases hp : p.carrier ≤ S.carrier
  · have hπ : ¬S.carrier ≤ π.carrier := fun h => hnon (hp.trans h)
    simp [pointIndicator, hyperplaneIndicator, pointOrHyperplaneIndicator, hp, hπ]
  · simp [pointIndicator, hyperplaneIndicator, pointOrHyperplaneIndicator, hp]

variable [Fintype K] [Fintype V]

omit [Fintype K] in
/-- The upstream linear combination is a local degree-one expression
with zero constant term. -/
theorem isBooleanDegreeOne_of_upstream [Fintype (GrassmannDegreeOne.Point K V)]
    {f : GrassmannDegreeOne.Grassmannian K V k → ℝ}
    (hb : GrassmannDegreeOne.IsBoolean K V f) (hd : GrassmannDegreeOne.HasDegreeOne K V f) :
    IsBooleanDegreeOne pointIndicator (f ∘ flatEquiv) := by
  obtain ⟨w, hw⟩ := hd
  let P : LinFlat K V 1 ≃ GrassmannDegreeOne.Point K V := linFlatOneEquivProjective
  refine ⟨fun S => hb (flatEquiv S), 0, fun p => w (P p), fun S => ?_⟩
  change f (flatEquiv S) = _
  rw [zero_add, hw, ← P.sum_comp (fun p => w p * GrassmannDegreeOne.pointIndicator K V p (flatEquiv S))]
  simp only [pointIndicator_flatEquiv, P, Equiv.symm_apply_apply]

/-- Absorb the affine constant into the point coefficients. -/
theorem hasDegreeOne_of_isBooleanDegreeOne [Fintype (GrassmannDegreeOne.Point K V)]
    (hk : 0 < k) {f : LinFlat K V k → ℝ} (hf : IsBooleanDegreeOne pointIndicator f) :
    GrassmannDegreeOne.HasDegreeOne K V (f ∘ (flatEquiv (K := K) (V := V) (k := k)).symm) := by
  obtain ⟨_, c, coeff, hf⟩ := hf
  let M : ℝ := GrassmannDegreeOne.projectivePointNumber K k
  have hM : M ≠ 0 := by
    have hcard : 0 < GrassmannDegreeOne.projectivePointNumber K k := by
      unfold GrassmannDegreeOne.projectivePointNumber
      have h₀ : (Nat.card K) ^ 0 ≤ ∑ i ∈ Finset.range k, (Nat.card K) ^ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
      exact Nat.zero_lt_one.trans_le (by simpa only [pow_zero] using h₀)
    dsimp [M]
    exact_mod_cast (Nat.ne_of_gt hcard)
  let P : LinFlat K V 1 ≃ GrassmannDegreeOne.Point K V := linFlatOneEquivProjective
  refine ⟨fun p => c / M + coeff (P.symm p), ?_⟩
  intro T
  let S : LinFlat K V k := flatEquiv.symm T
  have hcoord (p : GrassmannDegreeOne.Point K V) :
      GrassmannDegreeOne.pointIndicator K V p T = pointIndicator (P.symm p) S := by
    have h := pointIndicator_flatEquiv p S
    rwa [show flatEquiv S = T from Equiv.apply_symm_apply flatEquiv T] at h
  have hreindex :
      (∑ p, coeff p * pointIndicator p S) =
        ∑ p : GrassmannDegreeOne.Point K V, coeff (P.symm p) *
          GrassmannDegreeOne.pointIndicator K V p T := by
    rw [← P.sum_comp (fun p => coeff (P.symm p) * GrassmannDegreeOne.pointIndicator K V p T)]
    simp only [hcoord, Equiv.symm_apply_apply]
  change f S = _
  rw [hf, hreindex]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, GrassmannDegreeOne.sum_pointIndicator]
  change c + _ = (c / M) * M + _
  rw [div_mul_cancel₀ _ hM]

omit [Fintype K] in
/-- Match each of the upstream library's trivial forms with the local
point, hyperplane or nonincident point–hyperplane form. -/
theorem isTrivial_of_upstream {n : ℕ} (hV : Module.finrank K V = n)
    {f : LinFlat K V k → ℝ}
    (hf : GrassmannDegreeOne.IsTrivial K V (f ∘ (flatEquiv (K := K) (V := V) (k := k)).symm)) :
    IsTrivial hV f := by
  classical
  let point (p : GrassmannDegreeOne.Point K V) : LinFlat K V 1 :=
    linFlatOneEquivProjective.symm p
  let hyperplane (r : GrassmannDegreeOne.Covector K V) : LinFlat K V (n - 1) :=
    hyperplaneOfDualPoint' hV (linFlatOneEquivProjective.symm r)
  have hp (p : GrassmannDegreeOne.Point K V) (S : LinFlat K V k) :
      GrassmannDegreeOne.pointIndicator K V p (flatEquiv S) = pointIndicator (point p) S :=
    pointIndicator_flatEquiv p S
  have hh (r : GrassmannDegreeOne.Covector K V) (S : LinFlat K V k) :
      GrassmannDegreeOne.hyperplaneIndicator K V r (flatEquiv S) =
        hyperplaneIndicator (hyperplane r) S := by
    change (if S.carrier ≤ r.submodule.dualCoannihilator then (1 : ℝ) else 0) =
      (if S.carrier ≤ r.submodule.dualCoannihilator then (1 : ℝ) else 0)
    rfl
  have hmix (p : GrassmannDegreeOne.Point K V) (r : GrassmannDegreeOne.Covector K V)
      (hnon : ¬ GrassmannDegreeOne.Incident K V p r) (S : LinFlat K V k) :
      pointIndicator (point p) S + hyperplaneIndicator (hyperplane r) S =
        pointOrHyperplaneIndicator (point p) (hyperplane r) S :=
    indicator_add_eq_union (point p) (hyperplane r) hnon S
  obtain ⟨t, ht⟩ := hf
  have heq (S : LinFlat K V k) :
      f S = GrassmannDegreeOne.TrivialForm.eval (𝔽 := K) (V := V) t (flatEquiv S) := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun ht (flatEquiv S)
  cases t with
  | zero => exact Or.inr (Or.inl (funext heq))
  | one => exact Or.inl (funext heq)
  | point p =>
    exact Or.inr (Or.inr (Or.inl ⟨point p, Or.inl
      (funext fun S => (heq S).trans (hp p S))⟩))
  | pointComplement p =>
    refine Or.inr (Or.inr (Or.inl ⟨point p, Or.inr (funext fun S => ?_)⟩))
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp] using heq S
  | hyperplane r =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyperplane r, Or.inl
      (funext fun S => (heq S).trans (hh r S))⟩)))
  | hyperplaneComplement r =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hyperplane r, Or.inr (funext fun S => ?_)⟩)))
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hh] using heq S
  | pointHyperplane p r hnon =>
    refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨point p, hyperplane r, hnon, Or.inl (funext fun S => ?_)⟩)))
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp, hh, hmix p r hnon] using heq S
  | pointHyperplaneComplement p r hnon =>
    refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨point p, hyperplane r, hnon, Or.inr (funext fun S => ?_)⟩)))
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp, hh, sub_sub, hmix p r hnon] using heq S

omit [Fintype K] in
/-- Send the local trivial forms to upstream point and covector forms. -/
theorem isTrivial_to_upstream {n : ℕ} (hV : Module.finrank K V = n) (hn : 0 < n)
    {f : LinFlat K V k → ℝ} (hf : IsTrivial hV f) :
    GrassmannDegreeOne.IsTrivial K V (f ∘ (flatEquiv (K := K) (V := V) (k := k)).symm) := by
  classical
  let E : LinFlat K V k ≃ GrassmannDegreeOne.Grassmannian K V k := flatEquiv
  let P : LinFlat K V 1 ≃ GrassmannDegreeOne.Point K V := linFlatOneEquivProjective
  let R : LinFlat K V (n - 1) ≃ LinFlat K (Module.Dual K V) 1 :=
    LinFlat.dualEquiv (by omega)
  let covector (π : LinFlat K V (n - 1)) : GrassmannDegreeOne.Covector K V :=
    linFlatOneEquivProjective (R π)
  have hp (p : LinFlat K V 1) (T : GrassmannDegreeOne.Grassmannian K V k) :
      GrassmannDegreeOne.pointIndicator K V (P p) T = pointIndicator p (E.symm T) := by
    have h := pointIndicator_flatEquiv (P p) (E.symm T)
    simpa only [P, E, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h
  have hr (π : LinFlat K V (n - 1)) : (covector π).submodule.dualCoannihilator = π.carrier := by
    change (Projectivization.mk'' (R π).carrier (R π).finrank_eq).submodule.dualCoannihilator = _
    rw [Projectivization.submodule_mk'']
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  have hh (π : LinFlat K V (n - 1)) (T : GrassmannDegreeOne.Grassmannian K V k) :
      GrassmannDegreeOne.hyperplaneIndicator K V (covector π) T =
        hyperplaneIndicator π (E.symm T) := by
    change (if T.1 ≤ (covector π).submodule.dualCoannihilator then (1 : ℝ) else 0) =
      (if T.1 ≤ π.carrier then (1 : ℝ) else 0)
    rw [hr]
  have hnon (p : LinFlat K V 1) (π : LinFlat K V (n - 1)) (h : ¬p.carrier ≤ π.carrier) :
      ¬GrassmannDegreeOne.Incident K V (P p) (covector π) := by
    unfold GrassmannDegreeOne.Incident
    change ¬(Projectivization.mk'' p.carrier p.finrank_eq).submodule ≤ _
    rwa [Projectivization.submodule_mk'', hr]
  rcases hf with h | h | ⟨p, h | h⟩ | ⟨π, h | h⟩ | ⟨p, π, hs, h | h⟩
  · exact ⟨.one, funext fun T => congrFun h (E.symm T)⟩
  · exact ⟨.zero, funext fun T => congrFun h (E.symm T)⟩
  · exact ⟨.point (P p), funext fun T => (congrFun h (E.symm T)).trans (hp p T).symm⟩
  · refine ⟨.pointComplement (P p), funext fun T => ?_⟩
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp, Function.comp_apply, E] using
      congrFun h (E.symm T)
  · exact ⟨.hyperplane (covector π), funext fun T => (congrFun h (E.symm T)).trans (hh π T).symm⟩
  · refine ⟨.hyperplaneComplement (covector π), funext fun T => ?_⟩
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hh, Function.comp_apply, E] using
      congrFun h (E.symm T)
  · refine ⟨.pointHyperplane (P p) (covector π) (hnon p π hs), funext fun T => ?_⟩
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp, hh,
      indicator_add_eq_union p π hs, Function.comp_apply, E] using congrFun h (E.symm T)
  · refine ⟨.pointHyperplaneComplement (P p) (covector π) (hnon p π hs), funext fun T => ?_⟩
    simpa only [GrassmannDegreeOne.TrivialForm.eval, hp, hh, sub_sub, indicator_add_eq_union p π hs,
      Function.comp_apply, E]
      using congrFun h (E.symm T)

end GrassmannDegreeOneBridge

/-- Coordinate classification stated in either of the two libraries. -/
theorem coordinateGrassmannClassification_iff_upstream {K : Type*} [Field K] [Fintype K]
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    CoordinateGrassmannClassification K n k ↔ GrassmannDegreeOne.CoordinateDOT K n k := by
  let : Fintype (GrassmannDegreeOne.Point K (Fin n → K)) := Fintype.ofFinite _
  let E := GrassmannDegreeOneBridge.flatEquiv (K := K) (V := Fin n → K) (k := k)
  change CoordinateGrassmannClassification K n k ↔ GrassmannDegreeOne.IsDOT K (Fin n → K) k
  have hV : Module.finrank K (Fin n → K) = n := by simp
  constructor
  · intro hc g hb hd
    have h := hc (g ∘ E) (GrassmannDegreeOneBridge.isBooleanDegreeOne_of_upstream hb hd)
    have ht := GrassmannDegreeOneBridge.isTrivial_to_upstream hV hn h
    have heq : (g ∘ E) ∘ E.symm = g := by
      funext T
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    change GrassmannDegreeOne.IsTrivial K (Fin n → K) ((g ∘ E) ∘ E.symm) at ht
    rwa [heq] at ht
  · intro hc f hf
    apply GrassmannDegreeOneBridge.isTrivial_of_upstream hV
    exact hc (f ∘ E.symm) (fun T => hf.1 (E.symm T))
      (GrassmannDegreeOneBridge.hasDegreeOne_of_isBooleanDegreeOne hk hf)

/-- A rank-two classification propagates to any larger ambient dimension. -/
theorem coordinateGrassmannClassification_rankTwo_mono {K : Type*} [Field K] [Fintype K]
    {a a' : ℕ} (ha : 2 ≤ a) (haa' : a ≤ a')
    (hbase : CoordinateGrassmannClassification K (a + 2) 2) :
    CoordinateGrassmannClassification K (a' + 2) 2 := by
  apply (coordinateGrassmannClassification_iff_upstream (by omega) (by decide)).mpr
  apply GrassmannDegreeOne.coordinateRestrictionStep3_scalarFree K ha (by decide) haa'
  exact (coordinateGrassmannClassification_iff_upstream (by omega) (by decide)).mp hbase

/-- Classification over the binary coordinate field in the range where
both rank and codimension are at least two. -/
theorem coordinateGrassmannClassification_zmod_two {n k : ℕ}
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k) : CoordinateGrassmannClassification (ZMod 2) n k := by
  intro f hf
  have hV : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hn : 5 ≤ n ∨ (n = 4 ∧ Fintype.card (ZMod 2) = 2) := by omega
  apply isTrivial_of_rankTwo_coordinate_classification_from_five hV hk hnk hn ?_ f hf
  intro d hd
  have heq : d - 2 + 2 = d := by omega
  rw [← heq]
  exact coordinateGrassmannClassification_rankTwo_mono (a := 2) (by decide) (by omega)
    (coordinateGrassmannClassification_four_two_of_card_eq_two hq)

/-- Binary Grassmann classification on an arbitrary ambient space. -/
theorem isTrivial_of_isBooleanDegreeOne_binary
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n k : ℕ} (hV : Module.finrank K V = n) (hq : Fintype.card K = 2)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k) {f : LinFlat K V k → ℝ}
    (hf : IsBooleanDegreeOne pointIndicator f) :
    IsTrivial hV f := by
  apply (coordinateGrassmannClassification_iff hV).mp _ f hf
  have hcard : Fintype.card K = Fintype.card (ZMod 2) := by simpa using hq
  exact (coordinateGrassmannClassification_iff_of_card_eq hcard n k).mpr
    (coordinateGrassmannClassification_zmod_two hk hnk)

end

end Grassmann.DegreeOne.GrassmannGraph
