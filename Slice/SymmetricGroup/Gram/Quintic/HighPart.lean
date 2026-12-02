import Slice.SymmetricGroup.Gram.Prefix.Mass
import Slice.SymmetricGroup.Gram.Prefix.Avoidance

/-!
# The part of degree four and five of a degree-five restriction

For a normalized degree-5 coefficient array `a` and a prefix pair `(R, V)` of size `s`, the
restriction of `F_a = coefficientRepresentation a` to the fiber `π(R) = V` is the sum of six
fixed-head parts. All parts with at least two heads have degree at most three
(`exists_quintic_restriction_cubic_remainder`). The one-head part is a normalized quartic plus a
function of degree at most three (`exists_quintic_containing_quartic_top_le`). Bounding the
quartic and quintic layers of the head-free part as well gives
`exists_quintic_restriction_high_part_le`: the restriction is a function of degree at most three
plus a part whose mean square is bounded by the energy of `F_a` and the singleton analytic
influences of `a`.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `n - s ≥ 16` and `n ≤ 2(n - s)`, the representation of the one-head part
`coefficientPrefixPart (h := 1) (k := 4) a R V` of a coordinate-symmetric degree-5 array `a` is
`F_b + G` with `b` a normalized quartic array and `G` of degree at most three, and the mean square
of `F_b` is at most `32 s` times the sum of the singleton analytic influence layers `I^A_{R_i,V_i}`
of `a`. -/
theorem exists_quintic_containing_quartic_top_le {s n : ℕ}
    (hn : 16 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 5 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 4 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 4 b ∧ G∈permDegreeLE (n-s) 3 ∧
      coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          32*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
            (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  obtain ⟨b,G,hb,hG,hrep,hbudget⟩ := exists_coefficientPrefixPart_top_le (h := 1) (k := 3) hn a ha R V
  refine ⟨b,G,hb,hG,hrep,?_⟩
  have hsum : (∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) =
      ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    rw [← Equiv.sum_comp degreeOneSingletonEquiv]
    rfl
  rw [hsum] at hbudget
  norm_num only [show (5 : ℕ).choose 1=5 by decide,show Nat.factorial 4=24 by decide,
    show Nat.factorial 5=120 by decide,Nat.cast_ofNat,pow_one] at hbudget
  let D : ℝ := (n-s).descFactorial 4
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 4 ≤ n-s)
  have hnm : (n : ℝ) ≤ 2*((n-s : ℕ) : ℝ) := by exact_mod_cast hbalance
  have hlow := ForMathlib.pow_le_two_pow_mul_descFactorial (by omega : 2*4 ≤ (n-s)+2)
  have hnD : (n : ℝ)^4 ≤ 256*D := by
    calc
      _ ≤ (2*((n-s : ℕ) : ℝ))^4 := by gcongr
      _ = 16*((n-s : ℕ) : ℝ)^4 := by ring
      _ ≤ 16*((2 : ℝ)^4*((n-s).descFactorial 4 : ℝ)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ = _ := by dsimp only [D]; ring
  have hsR : (0 : ℝ) ≤ s := by positivity
  have hscalar : (2*24/D)*(5^2*(s : ℝ)*(n : ℝ)^4/120^2) ≤ 32*(s : ℝ) := by
    have heq : (2*24/D)*(5^2*(s : ℝ)*(n : ℝ)^4/120^2) = (s : ℝ)*(n : ℝ)^4/(12*D) := by ring
    rw [heq]
    apply (div_le_iff₀ (mul_pos (by norm_num) hD)).mpr
    have hh := mul_le_mul_of_nonneg_left hnD hsR
    nlinarith only [hh,mul_nonneg hsR hD.le]
  have hI : 0 ≤ ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  exact hbudget.trans (by
    convert mul_le_mul_of_nonneg_right hscalar hI using 1
    dsimp only [D]
    ring)

/-- For a coordinate-symmetric degree-5 array `a`, the restriction of `F_a` to the fiber
`π(R) = V` is its head-free part plus its one-head part plus a function of degree at most three,
namely the sum of the parts with two to five heads. -/
theorem exists_quintic_restriction_cubic_remainder {s n : ℕ}
    (a : CoefficientArray 5 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ G : Equiv.Perm (Fin (n-s)) → ℝ, G∈permDegreeLE (n-s) 3 ∧
      ∀ π, coefficientRepresentation a (prefixExtendPermutation R V π) =
        coefficientRepresentation (coefficientAvoidance a R V) π+
          coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) a R V) π+G π := by
  classical
  have hzero : coefficientPrefixPart (h := 0) (k := 5) a R V=coefficientAvoidance a R V := by
    funext S T
    simp only [coefficientPrefixPart,Nat.choose_zero_right,Nat.cast_one,one_mul,Fintype.sum_unique]
    have happ (X : Fin 0 → Fin n) (Y : Fin 5 → Fin n) : Fin.append X Y=Y := by
      funext q
      fin_cases q <;> rfl
    rw [happ,happ]
    have heq := rawCoefficient_coefficientAvoidance a R V S.val T.val
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at heq
    exact heq.symm
  let G : Equiv.Perm (Fin (n-s)) → ℝ :=
    coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) a R V)+
    coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V)+
    coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V)+
    coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V)
  have hmono {j : ℕ} (hj : j ≤ 3) : permDegreeLE (n-s) j ≤ permDegreeLE (n-s) 3 := by
    apply Submodule.span_mono
    rintro H ⟨t,ht,P,Q,rfl⟩
    exact ⟨t,ht.trans hj,P,Q,rfl⟩
  have hG : G∈permDegreeLE (n-s) 3 :=
    (permDegreeLE (n-s) 3).add_mem
      ((permDegreeLE (n-s) 3).add_mem
        ((permDegreeLE (n-s) 3).add_mem
          (coefficientRepresentation_mem_permDegreeLE _)
          (hmono (by decide : 2 ≤ 3) (coefficientRepresentation_mem_permDegreeLE _)))
        (hmono (by decide : 1 ≤ 3) (coefficientRepresentation_mem_permDegreeLE _)))
      (hmono (by decide : 0 ≤ 3) (coefficientRepresentation_mem_permDegreeLE _))
  refine ⟨G,hG,?_⟩
  intro π
  have hh := coefficientRepresentation_prefix_parts a ha R V π
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
  change coefficientRepresentation a (prefixExtendPermutation R V π) =
    coefficientRepresentation (coefficientPrefixPart (h := 0) (k := 5) a R V) π+
      (coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) a R V) π+
        (coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) a R V) π+
          (coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V) π+
            (coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V) π+
              coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V) π)))) at hh
  simpa only [hzero,G,Pi.add_apply,add_assoc] using hh

/-- If `n - s ≥ 20` and `s ≤ n - s`, the restriction of `F_a` (for a normalized degree-5 array `a`)
to the fiber `π(R) = V` is `U + G` with `G` of degree at most three and
`E[U²] ≤ 3((2^65 s² / (n - s) + 2^(s+1)) E[F_a²] + 32 s ∑ᵢ I^A_{R_i,V_i})`. Here `U` is the sum of
the quartic and quintic layers of the head-free part and the normalized quartic part of the
one-head part. -/
theorem exists_quintic_restriction_high_part_le {s n : ℕ}
    (hn : 20 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 3 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            3*((((2 : ℝ)^65*(s : ℝ)^2)/((n-s : ℕ) : ℝ)+2^(s+1))*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
              32*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
                (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hbalance : n ≤ 2*(n-s) := by omega
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 5
    (coefficientRepresentation (coefficientAvoidance a R V))
    (coefficientRepresentation_mem_permDegreeLE _)
  have hb4 := coefficientAvoidance_lower_layer_le (by omega : 2*(4+1) ≤ n-s)
    hbalance a ha R V b hrep
  have hb4' : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π^2)/N ≤
      ((2 : ℝ)^65*(s : ℝ)^2/((n-s : ℕ) : ℝ))*E := by
    exact hb4.trans (by
      gcongr
      norm_num)
  have hb5 := coefficientAvoidance_top_layer_le hn a ha R V b hrep
  obtain ⟨c,Gc,hc,hGc,hC,hc4⟩ := exists_quintic_containing_quartic_top_le (by omega : 16 ≤ n-s)
    hbalance a ha.coordinateSymmetric R V
  obtain ⟨G0,hG0,hpoint⟩ := exists_quintic_restriction_cubic_remainder a ha.coordinateSymmetric R V
  let U : Equiv.Perm (Fin m) → ℝ := fun π =>
    coefficientRepresentation (b 4) π+coefficientRepresentation (b 5) π+coefficientRepresentation c π
  let G : Equiv.Perm (Fin m) → ℝ :=
    coefficientRepresentation (b 0)+coefficientRepresentation (b 1)+coefficientRepresentation (b 2)+
      coefficientRepresentation (b 3)+Gc+G0
  have hmono {j : ℕ} (hj : j ≤ 3) : permDegreeLE m j ≤ permDegreeLE m 3 := by
    apply Submodule.span_mono
    rintro H ⟨t,ht,P,Q,rfl⟩
    exact ⟨t,ht.trans hj,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 3 :=
    (permDegreeLE m 3).add_mem
      ((permDegreeLE m 3).add_mem
        ((permDegreeLE m 3).add_mem
          ((permDegreeLE m 3).add_mem
            ((permDegreeLE m 3).add_mem
              (hmono (by decide : 0 ≤ 3) (coefficientRepresentation_mem_permDegreeLE (b 0)))
              (hmono (by decide : 1 ≤ 3) (coefficientRepresentation_mem_permDegreeLE (b 1))))
            (hmono (by decide : 2 ≤ 3) (coefficientRepresentation_mem_permDegreeLE (b 2))))
          (coefficientRepresentation_mem_permDegreeLE (b 3))) hGc) hG0
  refine ⟨U,G,hG,?_,?_⟩
  · intro π
    rw [hpoint π]
    have hA := congrFun hrep.2 π
    have hB := congrFun hC π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,zero_add] at hA hB
    dsimp only [U,G,Pi.add_apply]
    linarith only [hA,hB]
  · have hsquare (π : Equiv.Perm (Fin m)) : U π^2 ≤
        3*(coefficientRepresentation (b 4) π^2+coefficientRepresentation (b 5) π^2+
          coefficientRepresentation c π^2) := by
      dsimp only [U]
      nlinarith [sq_nonneg (coefficientRepresentation (b 4) π-coefficientRepresentation (b 5) π),
        sq_nonneg (coefficientRepresentation (b 4) π-coefficientRepresentation c π),
        sq_nonneg (coefficientRepresentation (b 5) π-coefficientRepresentation c π)]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsquare π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    calc
      _ ≤ 3*((∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π^2)/N+
        (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 5) π^2)/N+
        (∑ π : Equiv.Perm (Fin m), coefficientRepresentation c π^2)/N) := by
          convert hdiv using 1
          ring
      _ ≤ 3*((((2 : ℝ)^65*(s : ℝ)^2)/((n-s : ℕ) : ℝ))*E+2^(s+1)*E+
        32*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) := by
        gcongr
      _ = _ := by ring

end Slice.SymmetricGroup
