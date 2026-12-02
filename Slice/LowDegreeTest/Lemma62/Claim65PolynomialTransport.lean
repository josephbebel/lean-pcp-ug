import Slice.LowDegreeTest.Lemma62.Claim65EndpointTransport
import Slice.LowDegreeTest.Polynomial
import Slice.LowDegreeTest.MixedSliceDistance
import Slice.LowDegreeTest.ARS02Graded

/-!
# TR26-152 Claim 6.5: transporting edge polynomials to overlap fibers

An edge polynomial, restricted to a fixed-endpoint overlap fiber, is pulled back to a polynomial
of the same degree on the residual mixed cube/slice domain, with the same disagreement count
(`claim65_fixedEndpointEdgeDisagreement_card_eq_mixedSlice`). Combined with the mixed-slice
distance bound, this gives the disagreement probability lower bounds used in Claim 6.5
(`claim65_fixedEndpoint_disagreement_prob_ge`, `claim65_fixedEndpoint_upper_disagreement_prob_ge`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-! ### Coordinate transport on a fixed-endpoint residual slice -/

lemma claim65_sourceCoordinate_fixedEndpointSliceMap_residual
    {n₁ n₀ M r s : ℕ} (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r)
    (x : BooleanCube n₁) (S : Slice M s) (k : Fin M) :
    sourceCoordinate
        (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S)
        (Sum.inr (fixedEndpointEmbed pset qset hdisjoint hcard k)) =
      if k ∈ S.1 then true else false := by
  change
    (if fixedEndpointEmbed pset qset hdisjoint hcard k ∈
        (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1
      then true else false) =
      if k ∈ S.1 then true else false
  rw [fixedEndpointSliceMap_val]
  simp only [fixedEndpointSliceMapVal, Finset.mem_union]
  by_cases hk : k ∈ S.1
  · have himage :
        fixedEndpointEmbed pset qset hdisjoint hcard k ∈
          Finset.image (fixedEndpointEmbed pset qset hdisjoint hcard) S.1 :=
      Finset.mem_image.mpr ⟨k, hk, rfl⟩
    simp [himage, hk]
  · have hnotimage :
        fixedEndpointEmbed pset qset hdisjoint hcard k ∉
          Finset.image (fixedEndpointEmbed pset qset hdisjoint hcard) S.1 := by
      intro h
      rcases Finset.mem_image.mp h with ⟨j, hj, hjk⟩
      have hjk' : j = k :=
        fixedEndpointEmbed_injective pset qset hdisjoint hcard hjk
      exact hk (hjk' ▸ hj)
    have hpnot :
        fixedEndpointEmbed pset qset hdisjoint hcard k ∉ pset := by
      intro h
      exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
        (Finset.mem_union_left _ h)
    simp [hnotimage, hpnot, hk]

lemma claim65_sourceCoordinate_fixedEndpointSliceMap_included
    {n₁ n₀ M r s : ℕ} (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r)
    (x : BooleanCube n₁) (S : Slice M s) {i : Fin (2 * n₀)}
    (hi : i ∈ pset) :
    sourceCoordinate
        (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S)
        (Sum.inr i) = true := by
  change if i ∈ (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1
    then true else false = true
  rw [fixedEndpointSliceMap_val]
  simp [fixedEndpointSliceMapVal, hi]

lemma claim65_sourceCoordinate_fixedEndpointSliceMap_excluded
    {n₁ n₀ M r s : ℕ} (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r)
    (x : BooleanCube n₁) (S : Slice M s) {i : Fin (2 * n₀)}
    (hi : i ∈ qset) :
    sourceCoordinate
        (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S)
        (Sum.inr i) = false := by
  change (if i ∈ (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1
    then true else false) = false
  rw [fixedEndpointSliceMap_val]
  simp only [fixedEndpointSliceMapVal, Finset.mem_union]
  have hnot : i ∉ pset := by
    intro hip
    exact (Finset.disjoint_left.mp hdisjoint) hip hi
  have himage : i ∉ Finset.image
      (fixedEndpointEmbed pset qset hdisjoint hcard) S.1 := by
    intro him
    rcases Finset.mem_image.mp him with ⟨k, hk, hki⟩
    have hqembed :
        fixedEndpointEmbed pset qset hdisjoint hcard k ∉ qset := by
      intro hkq
      exact fixedEndpointEmbed_mem_not_union pset qset hdisjoint hcard k
        (Finset.mem_union_right _ hkq)
    exact hqembed (by simpa [hki] using hi)
  simp [hnot, himage]

/-! ### Pulling an edge polynomial back to the residual slice -/

/-- The renaming of edge variables into variables of the residual mixed cube/slice domain: cube
variables are kept, residual slice coordinates go to their index in the residual slice, and the
edge bit, the endpoints `i`, `j` and the fixed coordinates in `pset ∪ qset` go to `none`. -/
noncomputable def claim65_fixedEndpointEdgeVariableMap
    {n₁ n₀ M : ℕ} (i j : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    EdgeVariable n₁ n₀ → Option (MixedSliceVariable n₁ M) :=
  fun v => match v with
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr k) =>
      if k = i ∨ k = j then none
      else if h : k ∈ fixedEndpointResidual pset qset then
        some (Sum.inr ((fixedEndpointResidualEquivFin pset qset
          hdisjoint hcard) ⟨k, h⟩))
      else none

lemma claim65_fixedEndpointEdgeVariableMap_injective
    {n₁ n₀ M : ℕ} (i j : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) :
    ∀ (v v' : EdgeVariable n₁ n₀) (w : MixedSliceVariable n₁ M),
      w ∈ claim65_fixedEndpointEdgeVariableMap i j pset qset hdisjoint hcard v →
      w ∈ claim65_fixedEndpointEdgeVariableMap i j pset qset hdisjoint hcard v' →
      v = v' := by
  intro v v' w hv hv'
  cases v with
  | inl a =>
      cases v' with
      | inl a' =>
          have ha : w = Sum.inl a := by
            simpa [claim65_fixedEndpointEdgeVariableMap, eq_comm] using hv
          have ha' : w = Sum.inl a' := by
            simpa [claim65_fixedEndpointEdgeVariableMap, eq_comm] using hv'
          cases ha
          cases ha'
          rfl
      | inr v' =>
          cases v' with
          | inl _ => simp [claim65_fixedEndpointEdgeVariableMap] at hv'
          | inr k' =>
              cases w with
              | inl a' => simp [claim65_fixedEndpointEdgeVariableMap] at hv'
              | inr k' => simp [claim65_fixedEndpointEdgeVariableMap] at hv
  | inr v =>
      cases v with
      | inl _ => simp [claim65_fixedEndpointEdgeVariableMap] at hv
      | inr k =>
          cases v' with
          | inl a' =>
              cases w with
              | inl a' => simp [claim65_fixedEndpointEdgeVariableMap] at hv
              | inr k' => simp [claim65_fixedEndpointEdgeVariableMap] at hv'
          | inr v' =>
              cases v' with
              | inl _ => simp [claim65_fixedEndpointEdgeVariableMap] at hv'
              | inr k' =>
                  cases w with
              | inl a' => simp [claim65_fixedEndpointEdgeVariableMap] at hv
              | inr m =>
                      by_cases hik : k = i ∨ k = j
                      · simp [claim65_fixedEndpointEdgeVariableMap, hik] at hv
                      · by_cases hik' : k' = i ∨ k' = j
                        · simp [claim65_fixedEndpointEdgeVariableMap, hik'] at hv'
                        · by_cases hk : k ∈ fixedEndpointResidual pset qset
                          · by_cases hk' : k' ∈ fixedEndpointResidual pset qset
                            · have hkm :
                                  (Sum.inr ((fixedEndpointResidualEquivFin
                                    pset qset hdisjoint hcard) ⟨k, hk⟩) :
                                    MixedSliceVariable n₁ M) = Sum.inr m := by
                                simpa [claim65_fixedEndpointEdgeVariableMap,
                                  hik, hk] using hv
                              have hk'm :
                                  (Sum.inr ((fixedEndpointResidualEquivFin
                                    pset qset hdisjoint hcard) ⟨k', hk'⟩) :
                                    MixedSliceVariable n₁ M) = Sum.inr m := by
                                simpa [claim65_fixedEndpointEdgeVariableMap,
                                  hik', hk'] using hv'
                              have hidx :
                                  (fixedEndpointResidualEquivFin pset qset
                                    hdisjoint hcard) ⟨k, hk⟩ =
                                    (fixedEndpointResidualEquivFin pset qset
                                      hdisjoint hcard) ⟨k', hk'⟩ := by
                                exact Sum.inr.inj (hkm.trans hk'm.symm)
                              have hsub :
                                  (⟨k, hk⟩ : fixedEndpointResidual pset qset) =
                                    ⟨k', hk'⟩ :=
                                (fixedEndpointResidualEquivFin pset qset
                                  hdisjoint hcard).injective hidx
                              exact congrArg (fun z =>
                                (Sum.inr (Sum.inr z) : EdgeVariable n₁ n₀))
                                (congrArg Subtype.val hsub)
                            · simp [claim65_fixedEndpointEdgeVariableMap,
                                hik', hk'] at hv'
                          · simp [claim65_fixedEndpointEdgeVariableMap,
                              hik, hk] at hv

/-- The edge variables that are constantly false on the fixed-endpoint fiber with edge bit `b`:
the edge bit when `b = false`, and the slice coordinates `i`, `j` and those in `qset`. -/
def claim65_fixedEndpointEdgeVariableFalse
    {n₁ n₀ : ℕ} (i j : Fin (2 * n₀))
    (qset : Finset (Fin (2 * n₀))) (b : Bool) :
    EdgeVariable n₁ n₀ → Prop := by
  intro v
  cases v with
  | inl _ => exact False
  | inr v =>
      cases v with
      | inl _ => exact b = false
      | inr k => exact k = i ∨ k = j ∨ k ∈ qset

/-- Pullback of one term `c x_S` of an edge polynomial to the residual mixed domain: the term is
dropped if `S` contains a constantly false variable, and otherwise its support is renamed by
`claim65_fixedEndpointEdgeVariableMap`, the constantly true variables being deleted. -/
noncomputable def claim65_fixedEndpointEdgeSubstituteTerm
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) (b : Bool)
    (t : G × Finset (EdgeVariable n₁ n₀)) :
    List (G × Finset (MixedSliceVariable n₁ M)) := by
  let S := t.2
  let f : EdgeVariable n₁ n₀ → Option (MixedSliceVariable n₁ M) :=
    claim65_fixedEndpointEdgeVariableMap i j pset qset hdisjoint hcard
  let hf : ∀ a a' w, w ∈ f a → w ∈ f a' → a = a' := by
    intro a a' w ha ha'
    exact claim65_fixedEndpointEdgeVariableMap_injective
      i j pset qset hdisjoint hcard a a' w ha ha'
  exact if ∃ v ∈ S, claim65_fixedEndpointEdgeVariableFalse i j qset b v then
    []
  else
    [(t.1, S.filterMap f hf)]

/-- Pullback of an edge polynomial to the residual mixed cube/slice domain of a fixed-endpoint
fiber, term by term (`claim65_fixedEndpointEdgeSubstituteTerm`). -/
noncomputable def claim65_fixedEndpointEdgeSubstitutePolynomial
    {n₁ n₀ M : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) (b : Bool)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    GroupPolynomial (MixedSliceVariable n₁ M) G :=
  ⟨p.terms.flatMap (claim65_fixedEndpointEdgeSubstituteTerm
    i j pset qset hdisjoint hcard b)⟩

/-- The edge-variable point corresponding to `(x, S)` in the fixed-endpoint fiber with edge bit
`b`: cube coordinates from `x`, edge bit `b`, slice coordinates `i` and `j` false, and every other
slice coordinate true iff it lies in the image of `S` under `fixedEndpointSliceMap`. -/
noncomputable def claim65_fixedEndpointEdgeCoordinate
    {n₁ n₀ M r s : ℕ} (i j : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (x : BooleanCube n₁) (S : Slice M s) :
    EdgeVariable n₁ n₀ → Bool :=
  fun v => match v with
  | Sum.inl a => x a
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr k) =>
      if k = i ∨ k = j then false
      else if k ∈ (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1
        then true else false

lemma monomialEval_filterMap_of_coord_cases
    {X Y α β G : Type*} [AddCommGroup G]
    [DecidableEq α] [DecidableEq β]
    (coordinate₁ : X → α → Bool) (coordinate₂ : Y → β → Bool)
    (f : α → Option β)
    (f_inj : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a')
    (c : G) (S : Finset α) (x : X) (y : Y)
    (hcoord : ∀ v ∈ S,
      (∃ w, f v = some w ∧ coordinate₁ x v = coordinate₂ y w) ∨
        (f v = none ∧ coordinate₁ x v = true)) :
    GroupPolynomial.monomialEval coordinate₂ c (S.filterMap f f_inj) y =
      GroupPolynomial.monomialEval coordinate₁ c S x := by
  unfold GroupPolynomial.monomialEval
  by_cases hS : ∀ v ∈ S, coordinate₁ x v = true
  · have hT : ∀ w ∈ S.filterMap f f_inj, coordinate₂ y w = true := by
      intro w hw
      rcases (@Finset.mem_filterMap _ _ f S f_inj w).mp hw with
        ⟨v, hv, hfv⟩
      rcases hcoord v hv with ⟨w', hw'f, hval⟩ | ⟨hnone, hval⟩
      · have hww' : w = w' := by simpa using hfv.symm.trans hw'f
        rw [hww']
        rw [← hval]
        exact hS v hv
      · simp [hnone] at hfv
    rw [ite_eq_left hT, ite_eq_left hS]
  · have hT : ¬∀ w ∈ S.filterMap f f_inj, coordinate₂ y w = true := by
      intro hall
      apply hS
      intro v hv
      rcases hcoord v hv with ⟨w, hfw, hval⟩ | ⟨hnone, hval⟩
      · rw [hval]
        exact hall w ((@Finset.mem_filterMap _ _ f S f_inj w).mpr
          ⟨v, hv, hfw⟩)
      · exact hval
    rw [ite_eq_right hT, ite_eq_right hS]

lemma claim65_fixedEndpointEdgeCoordinate_false_of
    {n₁ n₀ M r s : ℕ} (i j : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (x : BooleanCube n₁) (S : Slice M s)
    (v : EdgeVariable n₁ n₀)
    (hv : claim65_fixedEndpointEdgeVariableFalse i j qset b v) :
    claim65_fixedEndpointEdgeCoordinate i j pset qset hdisjoint hcard hpr b x S v =
      false := by
  cases v with
  | inl a => exact (hv.elim)
  | inr v =>
      cases v with
      | inl _ => simpa [claim65_fixedEndpointEdgeVariableFalse,
          claim65_fixedEndpointEdgeCoordinate] using hv
      | inr k =>
          rcases hv with hki | hkj | hkq
          · simp [claim65_fixedEndpointEdgeCoordinate, hki]
          · simp [claim65_fixedEndpointEdgeCoordinate, hkj]
          · by_cases hki : k = i
            · simp [claim65_fixedEndpointEdgeCoordinate, hki]
            by_cases hkj : k = j
            · simp [claim65_fixedEndpointEdgeCoordinate, hkj]
            have hkp : k ∉ pset := by
              intro hkp
              exact (Finset.disjoint_left.mp hdisjoint) hkp hkq
            have himage : k ∉ Finset.image
                (fixedEndpointEmbed pset qset hdisjoint hcard) S.1 := by
              intro him
              rcases Finset.mem_image.mp him with ⟨m, hm, hmk⟩
              have hunion : fixedEndpointEmbed pset qset
                  hdisjoint hcard m ∈ pset ∪ qset := by
                rw [hmk]
                exact Finset.mem_union_right _ hkq
              exact fixedEndpointEmbed_mem_not_union pset qset
                hdisjoint hcard m hunion
            simp [claim65_fixedEndpointEdgeCoordinate, hki, hkj,
              fixedEndpointSliceMap_val, fixedEndpointSliceMapVal, hkp, himage]

lemma claim65_fixedEndpointEdgeCoordinate_cases
    {n₁ n₀ M r s : ℕ} (i j : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (x : BooleanCube n₁) (S : Slice M s)
    (v : EdgeVariable n₁ n₀)
    (hv : ¬claim65_fixedEndpointEdgeVariableFalse i j qset b v) :
    (∃ w, claim65_fixedEndpointEdgeVariableMap i j pset qset
        hdisjoint hcard v = some w ∧
      claim65_fixedEndpointEdgeCoordinate i j pset qset hdisjoint hcard hpr b x S v =
        mixedSliceCoordinate (x, S) w) ∨
      (claim65_fixedEndpointEdgeVariableMap i j pset qset
        hdisjoint hcard v = none ∧
      claim65_fixedEndpointEdgeCoordinate i j pset qset hdisjoint hcard hpr b x S v =
        true) := by
  cases v with
  | inl a =>
      left
      exact ⟨Sum.inl a, rfl, rfl⟩
  | inr v =>
      cases v with
      | inl _ =>
          cases b with
          | false => exact False.elim (hv (by
              simp [claim65_fixedEndpointEdgeVariableFalse]))
          | true =>
              right
              simp [claim65_fixedEndpointEdgeVariableMap,
                claim65_fixedEndpointEdgeCoordinate]
      | inr k =>
          by_cases hik : k = i
          · exact False.elim (hv (by
              simp [claim65_fixedEndpointEdgeVariableFalse, hik]))
          by_cases hjk : k = j
          · exact False.elim (hv (by
              simp [claim65_fixedEndpointEdgeVariableFalse, hjk]))
          by_cases hkq : k ∈ qset
          · exact False.elim (hv (by
              simp [claim65_fixedEndpointEdgeVariableFalse, hkq]))
          by_cases hkp : k ∈ pset
          · right
            have hcoord :
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                    hdisjoint hcard hpr b x S (Sum.inr (Sum.inr k)) = true := by
              simp [claim65_fixedEndpointEdgeCoordinate, hik, hjk,
                fixedEndpointSliceMap_val, fixedEndpointSliceMapVal, hkp]
            exact ⟨by
              simp [claim65_fixedEndpointEdgeVariableMap, hik, hjk,
                fixedEndpointResidual, hkp, hkq], hcoord⟩
          · have hkres : k ∈ fixedEndpointResidual pset qset := by
              simp [fixedEndpointResidual, hkp, hkq]
            left
            let m := (fixedEndpointResidualEquivFin pset qset
              hdisjoint hcard) ⟨k, hkres⟩
            have hmap :
                claim65_fixedEndpointEdgeVariableMap (n₁ := n₁) i j pset qset
                    hdisjoint hcard (Sum.inr (Sum.inr k) : EdgeVariable n₁ n₀) =
                  (some (Sum.inr m) : Option (MixedSliceVariable n₁ M)) := by
              simp [claim65_fixedEndpointEdgeVariableMap, hik, hjk, hkres, m]
            have hembed : fixedEndpointEmbed pset qset hdisjoint hcard m = k := by
              change ((fixedEndpointResidualEquivFin pset qset
                hdisjoint hcard).symm m).val = k
              dsimp [m]
              exact congrArg Subtype.val
                ((fixedEndpointResidualEquivFin pset qset
                  hdisjoint hcard).symm_apply_apply ⟨k, hkres⟩)
            have hcoord :
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                    hdisjoint hcard hpr b x S (Sum.inr (Sum.inr k)) =
                  mixedSliceCoordinate (x, S) (Sum.inr m) := by
              simp only [claim65_fixedEndpointEdgeCoordinate]
              rw [ite_eq_right (by simp [hik, hjk])]
              change (if k ∈
                (fixedEndpointSliceMap pset qset hdisjoint hcard hpr S).1
                then true else false) =
                (if m ∈ S.1 then true else false)
              rw [← hembed]
              change sourceCoordinate
                  (x, fixedEndpointSliceMap pset qset hdisjoint hcard hpr S)
                  (Sum.inr (fixedEndpointEmbed pset qset hdisjoint hcard m)) =
                if m ∈ S.1 then true else false
              exact claim65_sourceCoordinate_fixedEndpointSliceMap_residual
                pset qset hdisjoint hcard hpr x S m
            exact ⟨Sum.inr m, hmap, hcoord⟩

lemma eval_claim65_fixedEndpointEdgeSubstituteTerm
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (x : BooleanCube n₁) (S : Slice M s)
    (c : G) (T : Finset (EdgeVariable n₁ n₀)) :
    ((claim65_fixedEndpointEdgeSubstituteTerm i j pset qset
      hdisjoint hcard b (c, T)).map
      (fun t : G × Finset (MixedSliceVariable n₁ M) =>
        GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 (x, S))).sum =
      if ∀ v ∈ T,
        claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr b x S v = true then c else 0 := by
  classical
  let f : EdgeVariable n₁ n₀ → Option (MixedSliceVariable n₁ M) :=
    claim65_fixedEndpointEdgeVariableMap i j pset qset hdisjoint hcard
  let hf : ∀ a a' w, w ∈ f a → w ∈ f a' → a = a' := by
    intro a a' w ha ha'
    exact claim65_fixedEndpointEdgeVariableMap_injective
      i j pset qset hdisjoint hcard a a' w ha ha'
  by_cases hfalse : ∃ v ∈ T,
      claim65_fixedEndpointEdgeVariableFalse i j qset b v
  · simp only [claim65_fixedEndpointEdgeSubstituteTerm, hfalse,
      ↓reduceIte, List.map_nil, List.sum_nil]
    have hcoord : ¬∀ v ∈ T,
        claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr b x S v = true := by
      intro hall
      rcases hfalse with ⟨v, hv, hfv⟩
      have hvfalse := claim65_fixedEndpointEdgeCoordinate_false_of
        i j pset qset hdisjoint hcard hpr b x S v hfv
      simpa [hvfalse] using hall v hv
    rw [ite_eq_right hcoord]
  · simp only [claim65_fixedEndpointEdgeSubstituteTerm, hfalse, ↓reduceIte,
      List.map_singleton, List.sum_cons, List.sum_nil]
    have hmono := monomialEval_filterMap_of_coord_cases
      (coordinate₁ := fun _ v =>
        claim65_fixedEndpointEdgeCoordinate i j pset qset
          hdisjoint hcard hpr b x S v)
      (coordinate₂ := mixedSliceCoordinate) f hf c T () (x, S)
      (fun v hv => claim65_fixedEndpointEdgeCoordinate_cases
        i j pset qset hdisjoint hcard hpr b x S v
        (fun h => hfalse ⟨v, hv, h⟩))
    simpa [GroupPolynomial.monomialEval] using hmono

lemma eval_claim65_fixedEndpointEdgeSubstitutePolynomial
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (x : BooleanCube n₁) (S : Slice M s)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    GroupPolynomial.eval
        (claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
          hdisjoint hcard b p)
        mixedSliceCoordinate (x, S) =
      GroupPolynomial.eval p
        (fun z : BooleanCube n₁ × Slice M s =>
          claim65_fixedEndpointEdgeCoordinate i j pset qset
            hdisjoint hcard hpr b z.1 z.2)
        (x, S) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.flatMap (claim65_fixedEndpointEdgeSubstituteTerm i j pset qset
            hdisjoint hcard b)).map
          (fun t : G × Finset (MixedSliceVariable n₁ M) =>
            GroupPolynomial.monomialEval mixedSliceCoordinate
              t.1 t.2 (x, S))).sum =
          (terms.map (fun t : G × Finset (EdgeVariable n₁ n₀) =>
            GroupPolynomial.monomialEval
              (fun z : BooleanCube n₁ × Slice M s =>
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                  hdisjoint hcard hpr b z.1 z.2)
              t.1 t.2 (x, S))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          rcases t with ⟨c, T⟩
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [eval_claim65_fixedEndpointEdgeSubstituteTerm
            i j pset qset hdisjoint hcard hpr b x S c T]
          rw [ih]
          simp [GroupPolynomial.monomialEval]

/-- The number of fiber points where `p` and `q` disagree equals the number of points of the
residual mixed domain where their pullbacks
(`claim65_fixedEndpointEdgeSubstitutePolynomial`) disagree. -/

lemma claim65_fixedEndpointEdgeDisagreement_card_eq_mixedSlice
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + s = r) (b : Bool)
    (p q : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    ((Finset.univ : Finset (BooleanCube n₁ × Slice M s)).filter
      (fun z =>
        GroupPolynomial.eval p
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr b w.1 w.2)
            z ≠
          GroupPolynomial.eval q
            (fun w : BooleanCube n₁ × Slice M s =>
              claim65_fixedEndpointEdgeCoordinate i j pset qset
                hdisjoint hcard hpr b w.1 w.2)
            z)).card =
      (mixedSliceDisagreement (r := s)
        (claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
          hdisjoint hcard b p)
        (claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
          hdisjoint hcard b q)).card := by
  apply congrArg Finset.card
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mixedSliceDisagreement]
  rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
      i j pset qset hdisjoint hcard hpr b z.1 z.2 p,
    eval_claim65_fixedEndpointEdgeSubstitutePolynomial
      i j pset qset hdisjoint hcard hpr b z.1 z.2 q]

lemma hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
    {n₁ n₀ M d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M) (b : Bool)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
      hdisjoint hcard b p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.flatMap (claim65_fixedEndpointEdgeSubstituteTerm
    i j pset qset hdisjoint hcard b) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, T⟩
  dsimp [claim65_fixedEndpointEdgeSubstituteTerm] at htu
  by_cases hfalse : ∃ v ∈ T,
      claim65_fixedEndpointEdgeVariableFalse i j qset b v
  · simp only [hfalse, ↓reduceIte] at htu
    simp at htu
  · simp only [hfalse, ↓reduceIte] at htu
    rcases List.mem_singleton.mp htu with rfl
    let f : EdgeVariable n₁ n₀ → Option (MixedSliceVariable n₁ M) :=
      claim65_fixedEndpointEdgeVariableMap i j pset qset hdisjoint hcard
    let hf : ∀ a a' w, w ∈ f a → w ∈ f a' → a = a' := by
      intro a a' w ha ha'
      exact claim65_fixedEndpointEdgeVariableMap_injective
        i j pset qset hdisjoint hcard a a' w ha ha'
    change (T.filterMap f hf).card ≤ d
    have hfilter : (T.filterMap f hf).card ≤ T.card := by
      let g : (T.filterMap f hf) → T := fun w =>
        ⟨Classical.choose ((Finset.mem_filterMap f).mp w.property),
          (Classical.choose_spec ((Finset.mem_filterMap f).mp w.property)).1⟩
      refine Finset.card_le_card_of_injective (f := g) ?_
      intro w w' hww'
      have hw := (Finset.mem_filterMap f).mp w.property
      have hw' := (Finset.mem_filterMap f).mp w'.property
      have hsrc : Classical.choose hw = Classical.choose hw' := by
        exact congrArg Subtype.val hww'
      have hopt : some w.1 = some w'.1 := by
        calc
          some w.1 = f (Classical.choose hw) :=
            (Classical.choose_spec hw).2.symm
          _ = f (Classical.choose hw') := by rw [hsrc]
          _ = some w'.1 := (Classical.choose_spec hw').2
      apply Subtype.ext
      exact Option.some.inj hopt
    exact hfilter.trans hu_deg

/-- Distance bound on a balanced fixed-endpoint fiber: if two edge polynomials of degree at most
`d`, with `2 * d ≤ M`, disagree somewhere on `BooleanCube n₁ × Slice M (M / 2)`, then they
disagree on at least a `2^{-2d}` fraction of it. -/
lemma claim65_fixedEndpoint_disagreement_prob_ge
    {n₁ n₀ M r d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + M / 2 = r) (hN : 2 * d ≤ M) (b : Bool)
    (p q : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne : ∃ z : BooleanCube n₁ × Slice M (M / 2),
      GroupPolynomial.eval p
          (fun w : BooleanCube n₁ × Slice M (M / 2) =>
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr b w.1 w.2)
          z ≠
        GroupPolynomial.eval q
          (fun w : BooleanCube n₁ × Slice M (M / 2) =>
            claim65_fixedEndpointEdgeCoordinate i j pset qset
              hdisjoint hcard hpr b w.1 w.2)
          z) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((Finset.univ : Finset (BooleanCube n₁ × Slice M (M / 2))).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                  hdisjoint hcard hpr b w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                  hdisjoint hcard hpr b w.1 w.2)
              z)).card : ℚ) /
        (Fintype.card (BooleanCube n₁ × Slice M (M / 2)) : ℚ) := by
  let p' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
      hdisjoint hcard b p
  let q' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
      hdisjoint hcard b q
  have hp' : p'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i j pset qset hdisjoint hcard b p hp
  have hq' : q'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i j pset qset hdisjoint hcard b q hq
  have hne' : ∃ z : BooleanCube n₁ × Slice M (M / 2),
      GroupPolynomial.eval p' mixedSliceCoordinate z ≠
        GroupPolynomial.eval q' mixedSliceCoordinate z := by
    rcases hne with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [show p' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
            hdisjoint hcard b p by rfl,
      show q' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i j pset qset
            hdisjoint hcard b q by rfl]
    rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i j pset qset hdisjoint hcard hpr b z.1 z.2 p,
      eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i j pset qset hdisjoint hcard hpr b z.1 z.2 q]
    exact hz
  have hdist := mixedSlice_disagreement_prob_ge
    (hN := hN) p' q' hp' hq' hne'
  have hcard' :
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M / 2))).filter
        (fun z =>
          GroupPolynomial.eval p
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                  hdisjoint hcard hpr b w.1 w.2)
              z ≠
            GroupPolynomial.eval q
              (fun w : BooleanCube n₁ × Slice M (M / 2) =>
                claim65_fixedEndpointEdgeCoordinate i j pset qset
                  hdisjoint hcard hpr b w.1 w.2)
              z)).card =
        (mixedSliceDisagreement (r := M / 2) p' q').card := by
    simpa [p', q'] using
      (claim65_fixedEndpointEdgeDisagreement_card_eq_mixedSlice
        i j pset qset hdisjoint hcard hpr b p q)
  rw [← hcard'] at hdist
  exact hdist

/-- Complementing the residual slice: disagreements on `BooleanCube n₁ × Slice M (M - s)` are in
bijection with disagreements on `BooleanCube n₁ × Slice M s` at the complemented point. -/
lemma claim65_fixedEndpoint_upperDisagreement_card_eq_lower
    {n₁ n₀ M r s : ℕ} {G : Type*} [AddCommGroup G]
    (i₁ j₁ i₂ j₂ : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hsm : s ≤ M)
    (hpr : pset.card + (M - s) = r) (b : Bool)
    (p q : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    let c₁ : (BooleanCube n₁ × Slice M (M - s)) → EdgeVariable n₁ n₀ → Bool :=
      fun z => claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
        hdisjoint hcard hpr b z.1 z.2
    let c₂ : (BooleanCube n₁ × Slice M (M - s)) → EdgeVariable n₁ n₀ → Bool :=
      fun z => claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
        hdisjoint hcard hpr b z.1 z.2
    ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M - s))).filter
      (fun z => GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z)).card =
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M s)).filter
        (fun z =>
          GroupPolynomial.eval p c₁ (z.1, _root_.Slice.compl z.2) ≠
            GroupPolynomial.eval q c₂ (z.1, _root_.Slice.compl z.2))).card := by
  dsimp
  let c₁ : (BooleanCube n₁ × Slice M (M - s)) → EdgeVariable n₁ n₀ → Bool :=
    fun z => claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
      hdisjoint hcard hpr b z.1 z.2
  let c₂ : (BooleanCube n₁ × Slice M (M - s)) → EdgeVariable n₁ n₀ → Bool :=
    fun z => claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
      hdisjoint hcard hpr b z.1 z.2
  change
    ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M - s))).filter
      (fun z => GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z)).card =
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M s)).filter
        (fun z =>
          GroupPolynomial.eval p c₁ (z.1, _root_.Slice.compl z.2) ≠
            GroupPolynomial.eval q c₂ (z.1, _root_.Slice.compl z.2))).card
  let e : (BooleanCube n₁ × Slice M s) ≃
      (BooleanCube n₁ × Slice M (M - s)) :=
    Equiv.prodCongr (Equiv.refl _) (_root_.Slice.complEquiv hsm)
  let S := (Finset.univ : Finset (BooleanCube n₁ × Slice M (M - s))).filter
    (fun z => GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z)
  let T := (Finset.univ : Finset (BooleanCube n₁ × Slice M s)).filter
    (fun z =>
      GroupPolynomial.eval p c₁ (z.1, _root_.Slice.compl z.2) ≠
        GroupPolynomial.eval q c₂ (z.1, _root_.Slice.compl z.2))
  have hST : S = T.image e := by
    ext z
    constructor
    · intro hz
      let y := e.symm z
      have hz' : GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z := by
        simpa [S] using hz
      have hpair : (y.1, _root_.Slice.compl y.2) = z := by
        change (z.1, _root_.Slice.compl ((_root_.Slice.complEquiv hsm).symm z.2)) = z
        exact Prod.ext rfl ((_root_.Slice.complEquiv hsm).apply_symm_apply z.2)
      have hy' :
          GroupPolynomial.eval p c₁ (y.1, _root_.Slice.compl y.2) ≠
            GroupPolynomial.eval q c₂ (y.1, _root_.Slice.compl y.2) := by
        rw [← hpair] at hz'
        exact hz'
      exact Finset.mem_image.mpr ⟨y, by simpa [T] using hy', by
        simp [y]⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hy' :
          GroupPolynomial.eval p c₁ (y.1, _root_.Slice.compl y.2) ≠
            GroupPolynomial.eval q c₂ (y.1, _root_.Slice.compl y.2) := by
        simpa [T] using hy
      have hpair : e y = (y.1, _root_.Slice.compl y.2) := by
        rfl
      simpa [S, hpair] using hy'
  change S.card = T.card
  rw [hST, Finset.card_image_of_injective _ e.injective]

/-! ### Partial complement transport on mixed cube/slice coordinates -/
lemma claim65_mixedTailMap_injective
    {n₁ M : ℕ} :
    ∀ (v v' : MixedSliceVariable n₁ M) (w : Fin M),
      w ∈ (match v with
        | Sum.inl _ => none
        | Sum.inr k => some k) →
      w ∈ (match v' with
        | Sum.inl _ => none
        | Sum.inr k => some k) →
      v = v' := by
  intro v v' w hv hv'
  cases v with
  | inl a => simp at hv
  | inr k =>
      cases v' with
      | inl a' => simp at hv'
      | inr k' =>
          simp only [Option.mem_def, Option.some.injEq] at hv hv'
          exact congrArg Sum.inr (hv.trans hv'.symm)

/-- The slice coordinates (as elements of `Fin M`) in a support `T` of mixed variables. -/
noncomputable def claim65_mixedTailSupport
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) : Finset (Fin M) :=
  T.filterMap
    (fun v => match v with
      | Sum.inl _ => none
      | Sum.inr k => some k)
    (claim65_mixedTailMap_injective (n₁ := n₁) (M := M))

/-- The cube variables in a support `T` of mixed variables. -/
noncomputable def claim65_mixedCubeSupport
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) :
    Finset (MixedSliceVariable n₁ M) :=
  T.filter (fun v => match v with
    | Sum.inl _ => True
    | Sum.inr _ => False)

lemma claim65_mem_mixedCubeSupport_inl
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) (a : Fin n₁) :
    Sum.inl a ∈ claim65_mixedCubeSupport T ↔ Sum.inl a ∈ T := by
  simp [claim65_mixedCubeSupport]

lemma claim65_mem_mixedCubeSupport_inr
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) (k : Fin M) :
    Sum.inr k ∉ claim65_mixedCubeSupport T := by
  simp [claim65_mixedCubeSupport]

lemma claim65_mem_mixedTailSupport
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) (k : Fin M) :
    k ∈ claim65_mixedTailSupport T ↔ Sum.inr k ∈ T := by
  classical
  simp [claim65_mixedTailSupport]

/-- One term `c x_C y_R` (cube part `C`, slice part `R`) with every slice variable complemented:
`c x_C ∏_{k ∈ R} (1 - y_k) = ∑_{U ⊆ R} (-1)^{|U|} c x_C y_U`. -/
noncomputable def claim65_mixedComplementSubstituteTerm
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    (t : G × Finset (MixedSliceVariable n₁ M)) :
    List (G × Finset (MixedSliceVariable n₁ M)) := by
  let C := claim65_mixedCubeSupport t.2
  let R := claim65_mixedTailSupport t.2
  exact R.powerset.toList.map (fun U =>
    (if Even U.card then t.1 else -t.1,
      C ∪ U.image Sum.inr))

lemma claim65_tail_disjoint_iff
    {n₁ M s : ℕ} (T : Finset (MixedSliceVariable n₁ M))
    (x : BooleanCube n₁) (S : Slice M s) :
    (∀ v ∈ T, mixedSliceCoordinate (x, _root_.Slice.compl S) v = true) ↔
      ((∀ a, Sum.inl a ∈ T → x a = true) ∧
        Disjoint (claim65_mixedTailSupport T) S.1) := by
  classical
  constructor
  · intro h
    constructor
    · intro a ha
      simpa [mixedSliceCoordinate] using h (Sum.inl a) ha
    · rw [Finset.disjoint_left]
      intro k hkR hkS
      have hkT : Sum.inr k ∈ T :=
        (claim65_mem_mixedTailSupport T k).mp hkR
      have hcoord := h (Sum.inr k) hkT
      have hknot : k ∉ S.1 := by
        simpa [mixedSliceCoordinate, _root_.Slice.compl] using hcoord
      exact hknot hkS
  · rintro ⟨hC, hdis⟩ v hv
    cases v with
    | inl a => simpa [mixedSliceCoordinate] using hC a hv
    | inr k =>
        have hkR : k ∈ claim65_mixedTailSupport T :=
          (claim65_mem_mixedTailSupport T k).mpr hv
        have hknot : k ∉ S.1 := by
          intro hkS
          exact (Finset.disjoint_left.mp hdis) hkR hkS
        simp [mixedSliceCoordinate, _root_.Slice.compl, hknot]

lemma claim65_monomialEval_complementSupport
    {n₁ M s : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (T : Finset (MixedSliceVariable n₁ M))
    (U : Finset (Fin M)) (x : BooleanCube n₁) (S : Slice M s) :
    GroupPolynomial.monomialEval mixedSliceCoordinate c
        (claim65_mixedCubeSupport T ∪ U.image Sum.inr) (x, S) =
      if (∀ a, Sum.inl a ∈ T → x a = true) ∧ U ⊆ S.1 then c else 0 := by
  classical
  unfold GroupPolynomial.monomialEval
  have hiff :
      (∀ v ∈ claim65_mixedCubeSupport T ∪ U.image Sum.inr,
        mixedSliceCoordinate (x, S) v = true) ↔
        ((∀ a, Sum.inl a ∈ T → x a = true) ∧ U ⊆ S.1) := by
    constructor
    · intro h
      constructor
      · intro a ha
        have ha' := h (Sum.inl a)
          (Finset.mem_union_left _ ((claim65_mem_mixedCubeSupport_inl T a).mpr ha))
        simpa [mixedSliceCoordinate] using ha'
      · intro k hk
        have hk' := h (Sum.inr k)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
        simpa [mixedSliceCoordinate] using hk'
    · rintro ⟨hC, hU⟩ v hv
      rcases Finset.mem_union.mp hv with hvC | hvU
      · cases v with
        | inl a =>
            simpa [mixedSliceCoordinate] using
              hC a ((claim65_mem_mixedCubeSupport_inl T a).mp hvC)
        | inr k => exact (claim65_mem_mixedCubeSupport_inr T k hvC).elim
      · rcases Finset.mem_image.mp hvU with ⟨k, hk, rfl⟩
        simpa [mixedSliceCoordinate] using hU hk
  by_cases h :
      ∀ v ∈ claim65_mixedCubeSupport T ∪ U.image Sum.inr,
        mixedSliceCoordinate (x, S) v = true
  · have h' := hiff.mp h
    simp only [ite_eq_left h, ite_eq_left h']
  · have h' : ¬((∀ a, Sum.inl a ∈ T → x a = true) ∧ U ⊆ S.1) := by
      intro h'
      exact h (hiff.mpr h')
    simp only [ite_eq_right h, ite_eq_right h']

lemma claim65_eval_mixedComplementSubstituteTerm
    {n₁ M s : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (T : Finset (MixedSliceVariable n₁ M))
    (x : BooleanCube n₁) (S : Slice M s) :
    ((claim65_mixedComplementSubstituteTerm (c, T)).map
      (fun t : G × Finset (MixedSliceVariable n₁ M) =>
        GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 (x, S))).sum =
      if ∀ v ∈ T,
        mixedSliceCoordinate (x, _root_.Slice.compl S) v = true then c else 0 := by
  classical
  let C := claim65_mixedCubeSupport T
  let R := claim65_mixedTailSupport T
  change
    ((R.powerset.toList.map (fun U =>
      (if Even U.card then c else -c, C ∪ U.image Sum.inr))).map
      (fun t : G × Finset (MixedSliceVariable n₁ M) =>
        GroupPolynomial.monomialEval mixedSliceCoordinate t.1 t.2 (x, S))).sum =
      if ∀ v ∈ T,
        mixedSliceCoordinate (x, _root_.Slice.compl S) v = true then c else 0
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_toFinset
    (f := fun U : Finset (Fin M) =>
      GroupPolynomial.monomialEval mixedSliceCoordinate
        (if Even U.card then c else -c) (C ∪ U.image Sum.inr) (x, S))
    (Finset.nodup_toList R.powerset)]
  calc
    (∑ U ∈ R.powerset.toList.toFinset,
        GroupPolynomial.monomialEval mixedSliceCoordinate
          (if Even U.card then c else -c) (C ∪ U.image Sum.inr) (x, S)) =
        ∑ U ∈ R.powerset,
          if (∀ a, Sum.inl a ∈ T → x a = true) ∧ U ⊆ S.1 then
            (if Even U.card then c else -c) else 0 := by
      simp only [Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro U hU
      rw [claim65_monomialEval_complementSupport]
    _ = if (∀ a, Sum.inl a ∈ T → x a = true) then
          ∑ U ∈ R.powerset,
            if U ⊆ S.1 then (if Even U.card then c else -c) else 0
        else 0 := by
      by_cases hC : ∀ a, Sum.inl a ∈ T → x a = true
      · rw [ite_eq_left hC]
        apply Finset.sum_congr rfl
        intro U hU
        by_cases hU' : U ⊆ S.1
        · rw [ite_eq_left ⟨hC, hU'⟩, ite_eq_left hU']
        · rw [ite_eq_right (fun h => hU' h.2), ite_eq_right hU']
      · rw [ite_eq_right hC]
        apply Finset.sum_eq_zero
        intro U hU
        rw [ite_eq_right (fun h => hC h.1)]
    _ = if (∀ a, Sum.inl a ∈ T → x a = true) then
          if Disjoint R S.1 then c else 0
        else 0 := by
      by_cases hC : ∀ a, Sum.inl a ∈ T → x a = true
      · simp only [ite_eq_left hC]
        rw [signed_powerset_disjoint]
      · simp only [ite_eq_right hC]
    _ = if ∀ v ∈ T,
        mixedSliceCoordinate (x, _root_.Slice.compl S) v = true then c else 0 := by
      have hiff := claim65_tail_disjoint_iff T x S
      by_cases hC : ∀ a, Sum.inl a ∈ T → x a = true
      · by_cases hD : Disjoint R S.1
        · simp only [ite_eq_left hC, ite_eq_left hD, ite_eq_left (hiff.mpr ⟨hC, hD⟩)]
        · have hnot := fun h => hD (hiff.mp h).2
          simp only [ite_eq_left hC, ite_eq_right hD, ite_eq_right hnot]
      · have hnot := fun h => hC (hiff.mp h).1
        simp only [ite_eq_right hC, ite_eq_right hnot]


/-- The polynomial `p` with every slice variable complemented; it evaluates at `(x, S)` to `p` at
`(x, Sᶜ)` (`claim65_eval_mixedComplementPolynomial`). -/
noncomputable def claim65_mixedComplementPolynomial
    {n₁ M : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G) :
    GroupPolynomial (MixedSliceVariable n₁ M) G :=
  ⟨p.terms.flatMap claim65_mixedComplementSubstituteTerm⟩

lemma claim65_eval_mixedComplementPolynomial
    {n₁ M s : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (x : BooleanCube n₁) (S : Slice M s) :
    GroupPolynomial.eval (claim65_mixedComplementPolynomial p)
        mixedSliceCoordinate (x, S) =
      GroupPolynomial.eval p mixedSliceCoordinate
        (x, _root_.Slice.compl S) := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.flatMap claim65_mixedComplementSubstituteTerm).map
          (fun t : G × Finset (MixedSliceVariable n₁ M) =>
            GroupPolynomial.monomialEval mixedSliceCoordinate
              t.1 t.2 (x, S))).sum =
          (terms.map (fun t : G × Finset (MixedSliceVariable n₁ M) =>
            GroupPolynomial.monomialEval mixedSliceCoordinate
              t.1 t.2 (x, _root_.Slice.compl S))).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          rcases t with ⟨c, T⟩
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [claim65_eval_mixedComplementSubstituteTerm]
          rw [ih]
          simp [GroupPolynomial.monomialEval]


lemma claim65_mixedSupport_partition
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M)) :
    T = claim65_mixedCubeSupport T ∪
      (claim65_mixedTailSupport T).image Sum.inr := by
  ext v
  cases v with
  | inl a => simp [claim65_mixedCubeSupport]
  | inr k =>
      simp [claim65_mixedCubeSupport, claim65_mixedTailSupport]

lemma claim65_mixedCubeSupport_disjoint_image
    {n₁ M : ℕ} (T : Finset (MixedSliceVariable n₁ M))
    (U : Finset (Fin M)) :
    Disjoint (claim65_mixedCubeSupport T) (U.image Sum.inr) := by
  rw [Finset.disjoint_left]
  intro v hvC hvU
  rcases Finset.mem_image.mp hvU with ⟨k, hk, rfl⟩
  exact (claim65_mem_mixedCubeSupport_inr T k hvC).elim

lemma claim65_mixedComplementSubstituteTerm_card_le
    {n₁ M d : ℕ} {G : Type*} [AddCommGroup G]
    (t : G × Finset (MixedSliceVariable n₁ M))
    (ht : t.2.card ≤ d) :
    ∀ u ∈ claim65_mixedComplementSubstituteTerm t, u.2.card ≤ d := by
  classical
  intro u hu
  dsimp [claim65_mixedComplementSubstituteTerm] at hu
  rcases List.mem_map.mp hu with ⟨U, hU, rfl⟩
  let C := claim65_mixedCubeSupport t.2
  let R := claim65_mixedTailSupport t.2
  have hUcard : U.card ≤ R.card :=
    Finset.card_le_card
      (Finset.mem_powerset.mp (Finset.mem_toList.mp hU))
  have himage :
      (U.image (Sum.inr : Fin M → MixedSliceVariable n₁ M)).card = U.card :=
    Finset.card_image_of_injective _ (by
      intro k k' h
      exact Sum.inr.inj h)
  have hpart : t.2.card = C.card + R.card := by
    rw [claim65_mixedSupport_partition t.2]
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (by
        intro k k' h
        exact Sum.inr.inj h)]
    · exact claim65_mixedCubeSupport_disjoint_image t.2 R
  calc
    (C ∪ U.image (Sum.inr : Fin M → MixedSliceVariable n₁ M)).card ≤
        C.card + (U.image (Sum.inr : Fin M → MixedSliceVariable n₁ M)).card :=
      Finset.card_union_le _ _
    _ = C.card + U.card := by rw [himage]
    _ ≤ C.card + R.card := Nat.add_le_add_left hUcard _
    _ = t.2.card := hpart.symm
    _ ≤ d := ht

lemma claim65_hasDegreeAtMost_mixedComplementPolynomial
    {n₁ M d : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MixedSliceVariable n₁ M) G)
    (hp : p.HasDegreeAtMost d) :
    (claim65_mixedComplementPolynomial p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.flatMap claim65_mixedComplementSubstituteTerm at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  exact (claim65_mixedComplementSubstituteTerm_card_le u (hp u hu)) t htu

/-- Distance bound on the upper fixed-endpoint fiber `BooleanCube n₁ × Slice M (M - M / 2)`: if two
edge polynomials of degree at most `d`, with `2 * d ≤ M`, read in the coordinates of the edges
`{i₁, j₁}` and `{i₂, j₂}`, disagree somewhere, they disagree on at least a `2^{-2d}` fraction of
the fiber. -/
lemma claim65_fixedEndpoint_upper_disagreement_prob_ge
    {n₁ n₀ M r s u d : ℕ} {G : Type*} [AddCommGroup G]
    (i₁ j₁ i₂ j₂ : Fin (2 * n₀))
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hsm : s ≤ M)
    (hpr : pset.card + u = r) (hu : u = M - s) (hs : s = M / 2)
    (hN : 2 * d ≤ M) (b : Bool)
    (p q : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d) :
    let c₁ : (BooleanCube n₁ × Slice M u) → EdgeVariable n₁ n₀ → Bool :=
      fun z => claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
        hdisjoint hcard hpr b z.1 z.2
    let c₂ : (BooleanCube n₁ × Slice M u) → EdgeVariable n₁ n₀ → Bool :=
      fun z => claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
        hdisjoint hcard hpr b z.1 z.2
    (∃ z : BooleanCube n₁ × Slice M u,
      GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z) →
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((Finset.univ : Finset (BooleanCube n₁ × Slice M u)).filter
        (fun z => GroupPolynomial.eval p c₁ z ≠
          GroupPolynomial.eval q c₂ z)).card : ℚ) /
        (Fintype.card (BooleanCube n₁ × Slice M u) : ℚ) := by
  dsimp
  subst u
  subst s
  let c₁ : (BooleanCube n₁ × Slice M (M - M / 2)) → EdgeVariable n₁ n₀ → Bool :=
    fun z => claim65_fixedEndpointEdgeCoordinate i₁ j₁ pset qset
      hdisjoint hcard hpr b z.1 z.2
  let c₂ : (BooleanCube n₁ × Slice M (M - M / 2)) → EdgeVariable n₁ n₀ → Bool :=
    fun z => claim65_fixedEndpointEdgeCoordinate i₂ j₂ pset qset
      hdisjoint hcard hpr b z.1 z.2
  change
    (∃ z : BooleanCube n₁ × Slice M (M - M / 2),
      GroupPolynomial.eval p c₁ z ≠ GroupPolynomial.eval q c₂ z) →
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((Finset.univ : Finset (BooleanCube n₁ × Slice M (M - M / 2))).filter
        (fun z => GroupPolynomial.eval p c₁ z ≠
          GroupPolynomial.eval q c₂ z)).card : ℚ) /
        (Fintype.card (BooleanCube n₁ × Slice M (M - M / 2)) : ℚ)
  intro hne
  let p' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
      hdisjoint hcard b p
  let q' :=
    claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
      hdisjoint hcard b q
  let pbar := claim65_mixedComplementPolynomial p'
  let qbar := claim65_mixedComplementPolynomial q'
  have hp' : p'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i₁ j₁ pset qset hdisjoint hcard b p hp
  have hq' : q'.HasDegreeAtMost d := by
    exact hasDegreeAtMost_claim65_fixedEndpointEdgeSubstitutePolynomial
      i₂ j₂ pset qset hdisjoint hcard b q hq
  have hpbar : pbar.HasDegreeAtMost d := by
    exact claim65_hasDegreeAtMost_mixedComplementPolynomial p' hp'
  have hqbar : qbar.HasDegreeAtMost d := by
    exact claim65_hasDegreeAtMost_mixedComplementPolynomial q' hq'
  have hneLower :
      ∃ z : BooleanCube n₁ × Slice M (M / 2),
        GroupPolynomial.eval pbar mixedSliceCoordinate z ≠
          GroupPolynomial.eval qbar mixedSliceCoordinate z := by
    rcases hne with ⟨z, hz⟩
    let y : BooleanCube n₁ × Slice M (M / 2) :=
      (z.1, _root_.Slice.complInv hsm z.2)
    refine ⟨y, ?_⟩
    rw [show pbar = claim65_mixedComplementPolynomial p' by rfl,
      show qbar = claim65_mixedComplementPolynomial q' by rfl]
    rw [claim65_eval_mixedComplementPolynomial,
      claim65_eval_mixedComplementPolynomial]
    rw [_root_.Slice.compl_complInv hsm z.2]
    rw [show p' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
            hdisjoint hcard b p by rfl,
      show q' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
            hdisjoint hcard b q by rfl]
    rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₁ j₁ pset qset hdisjoint hcard hpr b z.1 z.2 p,
      eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₂ j₂ pset qset hdisjoint hcard hpr b z.1 z.2 q]
    exact hz
  have hdist := mixedSlice_disagreement_prob_ge
    (hN := hN) pbar qbar hpbar hqbar hneLower
  have hcardLower :
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M / 2))).filter
        (fun z =>
          GroupPolynomial.eval p c₁ (z.1, _root_.Slice.compl z.2) ≠
            GroupPolynomial.eval q c₂ (z.1, _root_.Slice.compl z.2))).card =
        (mixedSliceDisagreement (r := M / 2) pbar qbar).card := by
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mixedSliceDisagreement]
    rw [show pbar = claim65_mixedComplementPolynomial p' by rfl,
      show qbar = claim65_mixedComplementPolynomial q' by rfl]
    rw [claim65_eval_mixedComplementPolynomial,
      claim65_eval_mixedComplementPolynomial]
    rw [show p' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₁ j₁ pset qset
            hdisjoint hcard b p by rfl,
      show q' =
          claim65_fixedEndpointEdgeSubstitutePolynomial i₂ j₂ pset qset
            hdisjoint hcard b q by rfl]
    rw [eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₁ j₁ pset qset hdisjoint hcard hpr b z.1 (_root_.Slice.compl z.2) p,
      eval_claim65_fixedEndpointEdgeSubstitutePolynomial
        i₂ j₂ pset qset hdisjoint hcard hpr b z.1 (_root_.Slice.compl z.2) q]
  have hupper :
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M - M / 2))).filter
        (fun z => GroupPolynomial.eval p c₁ z ≠
          GroupPolynomial.eval q c₂ z)).card =
      ((Finset.univ : Finset (BooleanCube n₁ × Slice M (M / 2))).filter
        (fun z =>
          GroupPolynomial.eval p c₁ (z.1, _root_.Slice.compl z.2) ≠
            GroupPolynomial.eval q c₂ (z.1, _root_.Slice.compl z.2))).card := by
    simpa [c₁, c₂] using
      (claim65_fixedEndpoint_upperDisagreement_card_eq_lower
        i₁ j₁ i₂ j₂ pset qset hdisjoint hcard hsm hpr b p q)
  let e : (BooleanCube n₁ × Slice M (M / 2)) ≃
      (BooleanCube n₁ × Slice M (M - M / 2)) :=
    Equiv.prodCongr (Equiv.refl _) (_root_.Slice.complEquiv hsm)
  have hcardType :
      Fintype.card (BooleanCube n₁ × Slice M (M / 2)) =
        Fintype.card (BooleanCube n₁ × Slice M (M - M / 2)) :=
    Fintype.card_congr e
  rw [← hcardLower] at hdist
  rw [hcardType] at hdist
  rw [← hupper] at hdist
  exact hdist


end Slice.LowDegreeTest
