import Slice.SymmetricGroup.MixedDegree
import Slice.SymmetricGroup.Representation
/-!
# Conditional orthogonality of the layers of a function on `S_n`

Multiplication by the indicator of an `s`-pair matching `R ↦ V` raises the degree by at most
`s` (`permDegreeLE_mul`). Hence a normalized layer of degree `j` is orthogonal, on the
conditional fiber `{π : π(R) = V}`, to every function of degree at most `k` when `s + k < j`
(`normalized_conditional_pairing_eq_zero`). In the conditional second moment of a layered
normalized representation only pairs of layers within `s` degrees of each other remain
(`layered_conditional_secondMoment_eq_band`). For a singleton `s = 1` the conditional second
moment is the sum of the diagonal terms and twice the signed pairings of adjacent layers
(`layered_singleton_secondMoment_eq_adjacent`); this is not a Pythagoras identity, since the
adjacent terms need not vanish. The setting is §6 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section
/-- For `s + t ≤ d`, the product of two matching indicators, of lengths `s` and `t`, has degree
at most `d`: compatible matchings merge into the indicator of their union, and inconsistent ones
multiply to zero. -/
theorem permMonomial_mul_mem_permDegreeLE {s t n d : ℕ} (hd : s+t≤d)
    (S T : OrderedTuple s n) (U V : OrderedTuple t n) :
    permMonomial S T * permMonomial U V ∈ permDegreeLE n d := by
  classical
  by_cases hex : ∃ π : Equiv.Perm (Fin n),
      (∀ i, π (S.val i)=T.val i) ∧ (∀ i, π (U.val i)=V.val i)
  · obtain ⟨π0,hS,hU⟩ := hex
    let A : Finset (Fin n) := univ.image S.val ∪ univ.image U.val
    let P : OrderedTuple A.card n := ⟨A.orderEmbOfFin rfl,(A.orderEmbOfFin rfl).injective⟩
    let Q : OrderedTuple A.card n := ⟨fun i => π0 (P.val i),π0.injective.comp P.property⟩
    have hcard : A.card≤d := by
      have hc := card_union_le (univ.image S.val) (univ.image U.val)
      simp only [card_image_of_injective _ S.property,
        card_image_of_injective _ U.property,card_univ,Fintype.card_fin] at hc
      exact hc.trans hd
    have hP (x : Fin n) : x∈A ↔ ∃ i, P.val i=x := by
      change x∈A ↔ x∈Set.range (A.orderEmbOfFin rfl)
      rw [range_orderEmbOfFin]
      rfl
    have heq : permMonomial S T * permMonomial U V=permMonomial P Q := by
      funext π
      have hiff :
          ((∀ i, π (S.val i)=T.val i) ∧ (∀ i, π (U.val i)=V.val i)) ↔
            ∀ i, π (P.val i)=Q.val i := by
        constructor
        · rintro ⟨hπS,hπU⟩ i
          have hi : P.val i∈A := (hP _).mpr ⟨i,rfl⟩
          rcases mem_union.mp hi with hi | hi
          · obtain ⟨j,hj,hji⟩ := mem_image.mp hi
            change π (P.val i)=π0 (P.val i)
            rw [← hji,hπS j,hS j]
          · obtain ⟨j,hj,hji⟩ := mem_image.mp hi
            change π (P.val i)=π0 (P.val i)
            rw [← hji,hπU j,hU j]
        · intro hπ
          constructor
          · intro i
            obtain ⟨j,hj⟩ := (hP (S.val i)).mp (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
            have hc : π (S.val i)=π0 (S.val i) := by simpa only [Q,hj] using hπ j
            exact hc.trans (hS i)
          · intro i
            obtain ⟨j,hj⟩ := (hP (U.val i)).mp (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
            have hc : π (U.val i)=π0 (U.val i) := by simpa only [Q,hj] using hπ j
            exact hc.trans (hU i)
      change (if ∀ i, π (S.val i)=T.val i then (1 : ℝ) else 0) *
        (if ∀ i, π (U.val i)=V.val i then (1 : ℝ) else 0) =
          if ∀ i, π (P.val i)=Q.val i then (1 : ℝ) else 0
      by_cases h1 : ∀ i, π (S.val i)=T.val i <;>
        by_cases h2 : ∀ i, π (U.val i)=V.val i
      · rw [ite_eq_left h1,ite_eq_left h2,ite_eq_left (hiff.mp ⟨h1,h2⟩),mul_one]
      · rw [ite_eq_left h1,ite_eq_right h2,
          ite_eq_right (fun hh => h2 (hiff.mpr hh).2),mul_zero]
      · rw [ite_eq_right h1,ite_eq_left h2,
          ite_eq_right (fun hh => h1 (hiff.mpr hh).1),zero_mul]
      · rw [ite_eq_right h1,ite_eq_right h2,
          ite_eq_right (fun hh => h1 (hiff.mpr hh).1),mul_zero]
    rw [heq]
    exact Submodule.subset_span ⟨A.card,hcard,P,Q,rfl⟩
  · have heq : permMonomial S T * permMonomial U V=0 := by
      funext π
      by_cases hS : ∀ i, π (S.val i)=T.val i
      · have hU : ¬∀ i, π (U.val i)=V.val i := fun hU => hex ⟨π,hS,hU⟩
        simp only [Pi.mul_apply,permMonomial,ite_eq_left hS,ite_eq_right hU,mul_zero,Pi.zero_apply]
      · simp only [Pi.mul_apply,permMonomial,ite_eq_right hS,zero_mul,Pi.zero_apply]
    rw [heq]
    exact (permDegreeLE n d).zero_mem

/-- The monomial degree spans form a multiplicative filtration. -/
theorem permDegreeLE_mul {n d e : ℕ} {F G : Equiv.Perm (Fin n) → ℝ}
    (hF : F∈permDegreeLE n d) (hG : G∈permDegreeLE n e) :
    F*G∈permDegreeLE n (d+e) := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k,hk,S,T,rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨j,hj,U,V,rfl⟩ := hG
      exact permMonomial_mul_mem_permDegreeLE (by omega : k+j≤d+e) S T U V
    | zero => simpa only [mul_zero] using (permDegreeLE n (d+e)).zero_mem
    | add G H hG hH ihG ihH =>
      simpa only [mul_add] using (permDegreeLE n (d+e)).add_mem ihG ihH
    | smul c G hG ihG =>
      simpa only [mul_smul_comm] using (permDegreeLE n (d+e)).smul_mem c ihG
  | zero => simpa only [zero_mul] using (permDegreeLE n (d+e)).zero_mem
  | add F H hF hH ihF ihH =>
    simpa only [add_mul] using (permDegreeLE n (d+e)).add_mem ihF ihH
  | smul c F hF ihF =>
    simpa only [smul_mul_assoc] using (permDegreeLE n (d+e)).smul_mem c ihF

/-- For `s + k < d`, a normalized layer of degree `d` is orthogonal to every `G` of degree at
most `k` on the conditional fiber `{π : π(R) = V}` of an `s`-pair matching. -/
theorem normalized_conditional_pairing_eq_zero {s k d n : ℕ} (hkd : s+k<d)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a)
    (G : Equiv.Perm (Fin n) → ℝ) (hG : G∈permDegreeLE n k)
    (R V : OrderedTuple s n) :
    (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
      G π*coefficientRepresentation a π)=0 := by
  classical
  have hmono : permMonomial R V∈permDegreeLE n s :=
    Submodule.subset_span ⟨s,le_rfl,R,V,rfl⟩
  have hprod := permDegreeLE_mul hmono hG
  have h := normalized_representation_orthogonal_lower hkd a ha
    (permMonomial R V*G) hprod
  simpa only [Pi.mul_apply,permMonomial,ite_mul,one_mul,zero_mul,← sum_filter] using h


/-- On the fiber `{π : π(R) = V}`, `∑ F(π)²` is the sum over all pairs of layers `(k, j)` of
`∑ F_k(π)·F_j(π)`. -/
theorem layered_conditional_secondMoment_expansion {s d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple s n) :
    (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), F π^2) =
      ∑ k ∈ range (d+1), ∑ j ∈ range (d+1),
        ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
          coefficientRepresentation (a k) π * coefficientRepresentation (a j) π := by
  classical
  have hF (π : Equiv.Perm (Fin n)) :
      F π=∑ k ∈ range (d+1), coefficientRepresentation (a k) π := by
    simpa only [Finset.sum_apply] using congrFun hrep.2 π
  simp_rw [hF,pow_two,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]

/-- On the fiber of an `s`-pair matching, only the pairs of layers `(k, j)` with `|k - j| ≤ s`
contribute to `∑ F(π)²`. -/
theorem layered_conditional_secondMoment_eq_band {s d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple s n) :
    (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), F π^2) =
      ∑ k ∈ range (d+1), ∑ j ∈ range (d+1),
        if k≤j+s ∧ j≤k+s then
          ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
            coefficientRepresentation (a k) π * coefficientRepresentation (a j) π
        else 0 := by
  classical
  rw [layered_conditional_secondMoment_expansion F a hrep R V]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  by_cases hband : k≤j+s ∧ j≤k+s
  · exact (ite_eq_left hband).symm
  · rw [ite_eq_right hband]
    by_cases hkj : k+s<j
    · exact normalized_conditional_pairing_eq_zero (by omega : s+k<j)
        (a j) (hrep.1 j) (coefficientRepresentation (a k))
        (coefficientRepresentation_mem_permDegreeLE _) R V
    · have h := normalized_conditional_pairing_eq_zero (by omega : s+j<k)
        (a k) (hrep.1 k) (coefficientRepresentation (a j))
        (coefficientRepresentation_mem_permDegreeLE _) R V
      simpa only [mul_comm] using h


/-- On the fiber of a single pair, `∑ F(π)² = ∑_k ∑ F_k(π)² + 2 ∑_k ∑ F_k(π)·F_{k+1}(π)`; the
adjacent pairings are signed. -/
theorem layered_singleton_secondMoment_eq_adjacent {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple 1 n) :
    (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), F π^2) =
      (∑ k ∈ range (d+1),
        ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
          coefficientRepresentation (a k) π^2) +
      2 * ∑ k ∈ range d,
        ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
          coefficientRepresentation (a k) π * coefficientRepresentation (a (k+1)) π := by
  classical
  let C : ℕ → ℕ → ℝ := fun k j =>
    ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
      coefficientRepresentation (a k) π * coefficientRepresentation (a j) π
  have hsym (k j : ℕ) : C k j=C j k := by
    dsimp only [C]
    apply sum_congr rfl
    intro π hπ
    exact mul_comm _ _
  have hzero (k j : ℕ) (hkj : k+1<j) : C k j=0 := by
    exact normalized_conditional_pairing_eq_zero (by omega : 1+k<j)
      (a j) (hrep.1 j) (coefficientRepresentation (a k))
      (coefficientRepresentation_mem_permDegreeLE _) R V
  have hlast (m : ℕ) : (∑ k ∈ range (m+1), C k (m+1))=C m (m+1) := by
    apply sum_eq_single m
    · intro k hk hkm
      have hk' := mem_range.mp hk
      exact hzero k (m+1) (by omega)
    · intro hm
      exact False.elim (hm (mem_range.mpr (by omega)))
  have hlastR (m : ℕ) : (∑ k ∈ range (m+1), C (m+1) k)=C m (m+1) := by
    simp_rw [hsym (m+1)]
    exact hlast m
  have hmatrix (m : ℕ) :
      (∑ k ∈ range (m+1), ∑ j ∈ range (m+1), C k j) =
        (∑ k ∈ range (m+1), C k k) + 2 * ∑ k ∈ range m, C k (k+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hinner (k : ℕ) :
          (∑ j ∈ range (m+2), C k j) =
            (∑ j ∈ range (m+1), C k j)+C k (m+1) := sum_range_succ _ _
      have hstep :
          (∑ k ∈ range (m+2), ∑ j ∈ range (m+2), C k j) =
            (∑ k ∈ range (m+1), ∑ j ∈ range (m+1), C k j) +
              (∑ k ∈ range (m+1), C k (m+1)) +
              (∑ j ∈ range (m+1), C (m+1) j) + C (m+1) (m+1) := by
        rw [sum_range_succ]
        simp_rw [hinner]
        rw [sum_add_distrib]
        ring
      change (∑ k ∈ range (m+2), ∑ j ∈ range (m+2), C k j) =
        (∑ k ∈ range (m+2), C k k) + 2 * ∑ k ∈ range (m+1), C k (k+1)
      rw [hstep,ih,hlast,hlastR,sum_range_succ (fun k => C k k) (m+1),
        sum_range_succ (fun k => C k (k+1)) m]
      ring
  rw [layered_conditional_secondMoment_expansion F a hrep R V]
  have h := hmatrix d
  simpa only [C,pow_two] using h

end
end Slice.SymmetricGroup
