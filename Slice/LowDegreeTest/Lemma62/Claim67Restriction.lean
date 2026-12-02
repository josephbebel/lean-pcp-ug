import Slice.LowDegreeTest.Lemma62.Claim67Canonical
import Slice.LowDegreeTest.Lemma62.Claim65PolynomialTransport
import Slice.LowDegreeTest.ARS02Restriction

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-!
# Fixed-assignment restriction for Claim 6.7

This is the multilinear restriction operation in TR26-152, Claim 6.7.  Tail
coordinates in `pset` are fixed to true and removed from monomial supports;
coordinates in `qset` are fixed to false, so terms containing them vanish.
All remaining tail variables are reindexed through the residual set in
increasing order, as required by the order-sensitive ballot basis.
-/

/-- The variable map of the Claim 6.7 restriction: a head variable `Sum.inl a` is kept, a tail
variable `k` in the residual `fixedEndpointResidual pset qset` is sent to its rank in that set
(an index in `Fin M`), and a tail variable in `pset` or `qset` is sent to `none`. -/
noncomputable def claim67_fixedEndpointSourceVariableMap
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (_hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    SourceVariable n₁ n₀ → Option (MixedSliceVariable n₁ M)
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr k =>
      if h : k ∈ fixedEndpointResidual pset qset then
        some (Sum.inr (((fixedEndpointResidual pset qset).orderIsoOfFin
          hcard).symm ⟨k, h⟩))
      else none

lemma claim67_fixedEndpointSourceVariableMap_injective
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    ∀ (v v' : SourceVariable n₁ n₀) (w : MixedSliceVariable n₁ M),
      w ∈ claim67_fixedEndpointSourceVariableMap
        pset qset hdisjoint hcard v →
      w ∈ claim67_fixedEndpointSourceVariableMap
        pset qset hdisjoint hcard v' →
      v = v' := by
  intro v v' w hv hv'
  cases v with
  | inl a =>
      cases v' with
      | inl a' =>
          have ha : w = Sum.inl a := by
            simpa [claim67_fixedEndpointSourceVariableMap, eq_comm] using hv
          have ha' : w = Sum.inl a' := by
            simpa [claim67_fixedEndpointSourceVariableMap, eq_comm] using hv'
          have haa : a = a' := Sum.inl.inj (ha.symm.trans ha')
          exact congrArg (fun i =>
            (Sum.inl i : SourceVariable n₁ n₀)) haa
      | inr k' =>
          by_cases hk' : k' ∈ fixedEndpointResidual pset qset
          · cases w with
            | inl b =>
                simp [claim67_fixedEndpointSourceVariableMap, hk'] at hv'
            | inr b =>
                simp [claim67_fixedEndpointSourceVariableMap] at hv
          · simp [claim67_fixedEndpointSourceVariableMap, hk'] at hv'
  | inr k =>
      cases v' with
      | inl a' =>
          by_cases hk : k ∈ fixedEndpointResidual pset qset
          · cases w with
            | inl b =>
                simp [claim67_fixedEndpointSourceVariableMap, hk] at hv
            | inr b =>
                simp [claim67_fixedEndpointSourceVariableMap] at hv'
          · simp [claim67_fixedEndpointSourceVariableMap, hk] at hv
      | inr k' =>
          by_cases hk : k ∈ fixedEndpointResidual pset qset
          · by_cases hk' : k' ∈ fixedEndpointResidual pset qset
            · have hkm :
                  (Sum.inr (((fixedEndpointResidual pset qset).orderIsoOfFin
                    hcard).symm ⟨k, hk⟩) : MixedSliceVariable n₁ M) = w := by
                simpa [claim67_fixedEndpointSourceVariableMap, hk] using hv
              have hk'm :
                  (Sum.inr (((fixedEndpointResidual pset qset).orderIsoOfFin
                    hcard).symm ⟨k', hk'⟩) : MixedSliceVariable n₁ M) = w := by
                simpa [claim67_fixedEndpointSourceVariableMap, hk'] using hv'
              have hidx :
                  ((fixedEndpointResidual pset qset).orderIsoOfFin
                      hcard).symm ⟨k, hk⟩ =
                    ((fixedEndpointResidual pset qset).orderIsoOfFin
                      hcard).symm ⟨k', hk'⟩ :=
                Sum.inr.inj (hkm.trans hk'm.symm)
              have hsub :
                  (⟨k, hk⟩ : fixedEndpointResidual pset qset) =
                    ⟨k', hk'⟩ :=
                ((fixedEndpointResidual pset qset).orderIsoOfFin
                  hcard).symm.injective hidx
              exact congrArg Sum.inr (congrArg Subtype.val hsub)
            · simp [claim67_fixedEndpointSourceVariableMap, hk'] at hv'
          · simp [claim67_fixedEndpointSourceVariableMap, hk] at hv

/-- The source variables fixed to `false` by the restriction: exactly the tail variables in
`qset`. -/
def claim67_fixedEndpointSourceVariableFalse
    {n₁ n₀ : ℕ} (qset : Finset (Fin (2 * n₀))) :
    SourceVariable n₁ n₀ → Prop
  | Sum.inl _ => False
  | Sum.inr k => k ∈ qset

/-- The restriction of one monomial `(c, T)`: the empty list if `T` contains a variable fixed to
`false`, and otherwise the single monomial `(c, T')`, where `T'` is the image of `T` under
`claim67_fixedEndpointSourceVariableMap` (variables fixed to `true` are dropped). -/
noncomputable def claim67_fixedEndpointSourceSubstituteTerm
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (t : G × Finset (SourceVariable n₁ n₀)) :
    List (G × Finset (MixedSliceVariable n₁ M)) := by
  let f := claim67_fixedEndpointSourceVariableMap
    (n₁ := n₁) pset qset hdisjoint hcard
  let hf : ∀ a a' w, w ∈ f a → w ∈ f a' → a = a' := by
    intro a a' w ha ha'
    exact claim67_fixedEndpointSourceVariableMap_injective
      pset qset hdisjoint hcard a a' w ha ha'
  exact if ∃ v ∈ t.2, claim67_fixedEndpointSourceVariableFalse qset v then
    []
  else [(t.1, t.2.filterMap f hf)]

/-- The restriction of a group-valued multilinear polynomial in the source variables, obtained by
restricting each monomial with `claim67_fixedEndpointSourceSubstituteTerm`. -/
noncomputable def claim67_fixedEndpointSourceSubstitutePolynomial
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    GroupPolynomial (MixedSliceVariable n₁ M) G :=
  ⟨p.terms.flatMap (claim67_fixedEndpointSourceSubstituteTerm
    pset qset hdisjoint hcard)⟩

/-- The source assignment determined by a point `z` of `BooleanCube n₁ × BooleanCube M`: head
variables read `z.1`, tail variables in `pset` are `true`, those in `qset` are `false`, and a
residual tail variable reads the coordinate of `z.2` at its rank in the residual set. -/
noncomputable def claim67_fixedEndpointSourceCoordinate
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (_hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (z : BooleanCube n₁ × BooleanCube M) : SourceVariable n₁ n₀ → Bool
  | Sum.inl a => z.1 a
  | Sum.inr k =>
      if k ∈ pset then true
      else if k ∈ qset then false
      else if h : k ∈ fixedEndpointResidual pset qset then
        z.2 (((fixedEndpointResidual pset qset).orderIsoOfFin
          hcard).symm ⟨k, h⟩)
      else false

lemma claim67_fixedEndpointSourceCoordinate_false_of
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (z : BooleanCube n₁ × BooleanCube M)
    (v : SourceVariable n₁ n₀)
    (hv : claim67_fixedEndpointSourceVariableFalse qset v) :
    claim67_fixedEndpointSourceCoordinate pset qset hdisjoint hcard z v =
      false := by
  cases v with
  | inl a => exact hv.elim
  | inr k =>
      change k ∈ qset at hv
      have hkp : k ∉ pset := by
        intro h
        exact (Finset.disjoint_left.mp hdisjoint) h hv
      simp [claim67_fixedEndpointSourceCoordinate, hkp, hv]

lemma claim67_fixedEndpointSourceCoordinate_cases
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (z : BooleanCube n₁ × BooleanCube M)
    (v : SourceVariable n₁ n₀)
    (hv : ¬claim67_fixedEndpointSourceVariableFalse qset v) :
    (∃ w, claim67_fixedEndpointSourceVariableMap
        pset qset hdisjoint hcard v = some w ∧
      claim67_fixedEndpointSourceCoordinate pset qset hdisjoint hcard z v =
        Sum.elim z.1 z.2 w) ∨
      (claim67_fixedEndpointSourceVariableMap
          pset qset hdisjoint hcard v = none ∧
        claim67_fixedEndpointSourceCoordinate pset qset hdisjoint hcard z v =
          true) := by
  cases v with
  | inl a =>
      left
      exact ⟨Sum.inl a, rfl, rfl⟩
  | inr k =>
      have hkq : k ∉ qset := hv
      by_cases hkp : k ∈ pset
      · right
        have hkres : k ∉ fixedEndpointResidual pset qset := by
          simp [fixedEndpointResidual, hkp]
        simp [claim67_fixedEndpointSourceVariableMap,
          claim67_fixedEndpointSourceCoordinate, hkp, hkres]
      · left
        have hkres : k ∈ fixedEndpointResidual pset qset := by
          simp [fixedEndpointResidual, hkp, hkq]
        let m := ((fixedEndpointResidual pset qset).orderIsoOfFin
          hcard).symm ⟨k, hkres⟩
        refine ⟨Sum.inr m, ?_, ?_⟩
        · simp [claim67_fixedEndpointSourceVariableMap, hkres, m]
        · simp [claim67_fixedEndpointSourceCoordinate, hkp, hkq, hkres, m]

lemma eval_claim67_fixedEndpointSourceSubstituteTerm
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (z : BooleanCube n₁ × BooleanCube M)
    (c : G) (T : Finset (SourceVariable n₁ n₀)) :
    ((claim67_fixedEndpointSourceSubstituteTerm
      pset qset hdisjoint hcard (c, T)).map
      (fun t : G × Finset (MixedSliceVariable n₁ M) =>
        GroupPolynomial.monomialEval (fun z => Sum.elim z.1 z.2)
          t.1 t.2 z)).sum =
      GroupPolynomial.monomialEval
        (claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard) c T z := by
  classical
  let f := claim67_fixedEndpointSourceVariableMap
    (n₁ := n₁) pset qset hdisjoint hcard
  let hf : ∀ a a' w, w ∈ f a → w ∈ f a' → a = a' := by
    intro a a' w ha ha'
    exact claim67_fixedEndpointSourceVariableMap_injective
      pset qset hdisjoint hcard a a' w ha ha'
  by_cases hfalse : ∃ v ∈ T, claim67_fixedEndpointSourceVariableFalse qset v
  · simp only [claim67_fixedEndpointSourceSubstituteTerm, hfalse,
      ↓reduceIte, List.map_nil, List.sum_nil]
    rcases hfalse with ⟨v, hvT, hv⟩
    have hvfalse := claim67_fixedEndpointSourceCoordinate_false_of
      pset qset hdisjoint hcard z v hv
    have hnot : ¬∀ u ∈ T,
        claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard z u = true := by
      intro hall
      have h := hall v hvT
      rw [hvfalse] at h
      contradiction
    unfold GroupPolynomial.monomialEval
    rw [ite_eq_right hnot]
  · simp only [claim67_fixedEndpointSourceSubstituteTerm, hfalse,
      ↓reduceIte, List.map_singleton, List.sum_cons, List.sum_nil]
    have hmono := monomialEval_filterMap_of_coord_cases
      (coordinate₁ := claim67_fixedEndpointSourceCoordinate
        pset qset hdisjoint hcard)
      (coordinate₂ := fun z : BooleanCube n₁ × BooleanCube M =>
        Sum.elim z.1 z.2) f hf c T z z
      (fun v hv => claim67_fixedEndpointSourceCoordinate_cases
        pset qset hdisjoint hcard z v
        (fun h => hfalse ⟨v, hv, h⟩))
    simpa [f, hf] using hmono

/-- Evaluating the restricted polynomial at `z` equals evaluating the original polynomial at the
source assignment `claim67_fixedEndpointSourceCoordinate … z`. -/
lemma eval_claim67_fixedEndpointSourceSubstitutePolynomial
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (z : BooleanCube n₁ × BooleanCube M) :
    GroupPolynomial.eval
        (claim67_fixedEndpointSourceSubstitutePolynomial
          pset qset hdisjoint hcard p)
        (fun z => Sum.elim z.1 z.2) z =
      GroupPolynomial.eval p
        (claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard) z := by
  classical
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [claim67_fixedEndpointSourceSubstitutePolynomial,
          GroupPolynomial.eval]
      | cons t ts ih =>
          rcases t with ⟨c, T⟩
          have ih' := congrArg
            (fun u => GroupPolynomial.monomialEval
              (claim67_fixedEndpointSourceCoordinate
                pset qset hdisjoint hcard) c T z + u) ih
          simp only [claim67_fixedEndpointSourceSubstitutePolynomial,
            GroupPolynomial.eval] at ih'
          simp only [claim67_fixedEndpointSourceSubstitutePolynomial,
            GroupPolynomial.eval, List.flatMap_cons, List.map_append,
            List.sum_append, List.map_cons, List.sum_cons]
          rw [eval_claim67_fixedEndpointSourceSubstituteTerm
            pset qset hdisjoint hcard z c T]
          exact ih'

end

end Slice.LowDegreeTest
