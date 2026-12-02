import Slice.SymmetricGroup.Gram.Prefix.Partition

/-!
# Splitting a degree-four restriction by the number of fixed heads

For a coordinate-symmetric degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s`,
the restriction of `F_a = coefficientRepresentation a` to the fiber `π(R) = V` is the sum of the
parts `coefficientPrefixPart` with `0, …, 4` coordinates in the prefix (the heads); the head-free
part is `coefficientAvoidance a R V` (`quartic_prefix_restriction_eq`). The binomial weights come
from `quartic_prefix_partition`. The file also bounds the square mass of the one-head part by the
singleton analytic influence layers of `a` (`quartic_containing_cubic_mass_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- Splitting each of four summation variables over `[n]` into the prefix `R` and its complement:
if `f` is invariant under the cyclic shift of its four arguments and of its last three (so it is
symmetric), then `∑_{x,y,z,w} f` is the sum with no prefix argument, plus `4`, `6`, `4` and `1`
times the sums with one, two, three and four arguments in the prefix. -/
theorem quartic_prefix_partition {s n : ℕ} (R : OrderedTuple s n)
    (f : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hrot : ∀ x y z w, f x y z w=f y z w x)
    (htail : ∀ x y z w, f x y z w=f x z w y) :
    let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
    (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ w : Fin n, f x y z w) =
      (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s), ∑ w : Fin (n-s), f (U x) (U y) (U z) (U w))+
      4*(∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s), f (R.val i) (U x) (U y) (U z))+
      6*(∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), f (R.val i) (R.val j) (U x) (U y))+
      4*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ x : Fin (n-s), f (R.val i) (R.val j) (R.val k) (U x))+
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s, f (R.val i) (R.val j) (R.val k) (R.val l)) := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  have hsplit (g : Fin n → ℝ) : (∑ x : Fin n, g x)=
      (∑ i : Fin s, g (R.val i))+(∑ x : Fin (n-s), g (U x)) := by
    have h := Equiv.sum_comp (orderedTupleSumEquiv R) g
    simpa only [Fintype.sum_sum_type,orderedTupleSumEquiv_inl,orderedTupleSumEquiv_inr,U] using h.symm
  have h3 (x : Fin n) := cubic_prefix_partition R (f x) (htail x)
  have h1 : (∑ x : Fin (n-s), ∑ i : Fin s, ∑ y : Fin (n-s), ∑ z : Fin (n-s),
      f (U x) (R.val i) (U y) (U z)) =
      ∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ z : Fin (n-s),
        f (R.val i) (U x) (U y) (U z) := by
    have hpoint (x y z : Fin (n-s)) (i : Fin s) :
        f (U x) (R.val i) (U y) (U z)=f (R.val i) (U y) (U z) (U x) := hrot _ _ _ _
    simp_rw [hpoint]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm]
  have h2 : (∑ x : Fin (n-s), ∑ i : Fin s, ∑ j : Fin s, ∑ y : Fin (n-s),
      f (U x) (R.val i) (R.val j) (U y)) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s),
        f (R.val i) (R.val j) (U x) (U y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    exact sum_congr rfl (fun y hy => sum_congr rfl (fun x hx => hrot _ _ _ _))
  have h3' : (∑ x : Fin (n-s), ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      f (U x) (R.val i) (R.val j) (R.val k)) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ x : Fin (n-s),
        f (R.val i) (R.val j) (R.val k) (U x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    exact sum_congr rfl (fun k hk => sum_congr rfl (fun x hx => hrot _ _ _ _))
  rw [hsplit]
  simp_rw [h3]
  simp only [sum_add_distrib,← mul_sum]
  rw [h1,h2,h3']
  ring

/-- The zero-head part of a degree-4 array is its head-free part `coefficientAvoidance a R V`. -/
theorem quartic_zero_head_eq_avoidance {s n : ℕ} (a : CoefficientArray 4 n)
    (R V : OrderedTuple s n) :
    coefficientPrefixPart (h := 0) (k := 4) a R V=coefficientAvoidance a R V := by
  classical
  funext S T
  simp only [coefficientPrefixPart,Nat.choose_zero_right,Nat.cast_one,one_mul,Fintype.sum_unique]
  have happ (X : Fin 0 → Fin n) (Y : Fin 4 → Fin n) : Fin.append X Y=Y := by
    funext q
    fin_cases q <;> rfl
  rw [happ,happ]
  have heq := rawCoefficient_coefficientAvoidance a R V S.val T.val
  rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at heq
  exact heq.symm

/-- For a coordinate-symmetric degree-4 array `a`, the restriction of `F_a` to the fiber `π(R) = V`
is the sum of the head-free part `coefficientAvoidance a R V` and the parts with one to four
heads. -/
theorem quartic_prefix_restriction_eq {s n : ℕ}
    (a : CoefficientArray 4 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n)
    (π : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation a (prefixExtendPermutation R V π) =
      coefficientRepresentation (coefficientAvoidance a R V) π+
      coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V) π+
      coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 2) a R V) π+
      coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 1) a R V) π+
      coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 0) a R V) π := by
  have h := coefficientRepresentation_prefix_parts a ha R V π
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change coefficientRepresentation a (prefixExtendPermutation R V π) =
    coefficientRepresentation (coefficientPrefixPart (h := 0) (k := 4) a R V) π+
      (coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V) π+
        (coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 2) a R V) π+
          (coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 1) a R V) π+
            coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 0) a R V) π))) at h
  simpa only [quartic_zero_head_eq_avoidance,add_assoc] using h


/-- The restriction of `F_a` to the fiber `π(R) = V` (for a coordinate-symmetric degree-4 array
`a`) is its head-free part plus its one-head part plus a function of degree at most two, namely the
sum of the parts with two, three and four heads. -/
theorem exists_quartic_restriction_quadratic_remainder {s n : ℕ}
    (a : CoefficientArray 4 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ G : Equiv.Perm (Fin (n-s)) → ℝ, G∈permDegreeLE (n-s) 2 ∧
      ∀ π, coefficientRepresentation a (prefixExtendPermutation R V π) =
        coefficientRepresentation (coefficientAvoidance a R V) π+
          coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V) π+G π := by
  let G : Equiv.Perm (Fin (n-s)) → ℝ :=
    coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 2) a R V)+
    coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 1) a R V)+
    coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 0) a R V)
  have hmono {j : ℕ} (hj : j ≤ 2) : permDegreeLE (n-s) j ≤ permDegreeLE (n-s) 2 := by
    apply Submodule.span_mono
    rintro H ⟨t,ht,P,Q,rfl⟩
    exact ⟨t,ht.trans hj,P,Q,rfl⟩
  have hG : G∈permDegreeLE (n-s) 2 :=
    (permDegreeLE (n-s) 2).add_mem
      ((permDegreeLE (n-s) 2).add_mem
        (coefficientRepresentation_mem_permDegreeLE _)
        (hmono (by decide : 1 ≤ 2) (coefficientRepresentation_mem_permDegreeLE _)))
      (hmono (by decide : 0 ≤ 2) (coefficientRepresentation_mem_permDegreeLE _))
  refine ⟨G,hG,?_⟩
  intro π
  rw [quartic_prefix_restriction_eq a ha R V π]
  dsimp only [G,Pi.add_apply]
  ring


/-- The total square mass of the one-head part `coefficientPrefixPart (h := 1) (k := 3) a R V` is at
most `s n³ / 36` times the sum of the singleton analytic influence layers `I^A_{R_i,V_i}` of `a`. -/
theorem quartic_containing_cubic_mass_le {s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 4 n) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), coefficientPrefixPart (h := 1) (k := 3) a R V S T^2) ≤
      ((s : ℝ)*(n : ℝ)^3/36)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  have hinj (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 3 (n-s)) :
      Function.Injective (Fin.cons (A.val i)
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q)) : Fin 4 → Fin n) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨q,hq⟩
      exact orderedTupleEmbeddingComplement_mem ⟨A.val,A.property⟩ (S.val q)
        (mem_image.mpr ⟨i,mem_univ _,hq.symm⟩)
    · exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective.comp S.property
  let tuple (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 3 (n-s)) : OrderedTuple 4 n :=
    ⟨Fin.cons (A.val i) (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (S.val q)),hinj A i S⟩
  let H (i : Fin s) (S T : OrderedTuple 3 (n-s)) := a (tuple R i S) (tuple V i T)
  have htuple (A : OrderedTuple s n) (i : Fin s) : Function.Injective (tuple A i) := by
    intro S T h
    apply Subtype.ext
    funext q
    exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      (congrArg (fun P : OrderedTuple 4 n => P.val q.succ) h)
  have hguard (A : OrderedTuple s n) (i : Fin s) (S : OrderedTuple 3 (n-s)) :
      orderedTuplePrefixPart (by decide : 1 ≤ 4) (tuple A i S)=orderedTupleSingleton (A.val i) := by
    apply Subtype.ext
    funext q
    fin_cases q
    rfl
  have hraw (i : Fin s) (S T : OrderedTuple 3 (n-s)) :
      rawCoefficient a (tuple R i S).val (tuple V i T).val=H i S T := by
    rw [rawCoefficient,dite_eq_left (tuple R i S).property,dite_eq_left (tuple V i T).property]
  have hselect (i : Fin s) :
      576*(∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), H i S T^2) ≤
        (n : ℝ)^3*permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    let X := OrderedTuple 3 (n-s) × OrderedTuple 3 (n-s)
    let Y := OrderedTuple 4 n × OrderedTuple 4 n
    let f : X → Y := fun ST => (tuple R i ST.1,tuple V i ST.2)
    let G : Y → ℝ := fun ST =>
      if orderedTuplePrefixPart (by decide : 1 ≤ 4) ST.1=orderedTupleSingleton (R.val i) ∧
          orderedTuplePrefixPart (by decide : 1 ≤ 4) ST.2=orderedTupleSingleton (V.val i)
      then a ST.1 ST.2^2 else 0
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (htuple R i (congrArg Prod.fst h)) (htuple V i (congrArg Prod.snd h))
    have hmass : (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), H i S T^2) ≤ ∑ ST : Y, G ST := by
      have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun ST => H i ST.1 ST.2^2) (g := G) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro ST hST; simp only [G,f,hguard,eq_self,true_and,ite_true,H]; exact le_rfl)
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [X,Fintype.sum_prod_type] using h
    have hI := influence_eq_prefix_sum (by decide : 1 ≤ 4) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hI' : (n : ℝ)^3*permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) = 576*∑ ST : Y, G ST := by
      rw [hI]
      simp only [Y,G,Fintype.sum_prod_type]
      norm_num
      field_simp
    rw [hI']
    exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have hpoint (S T : OrderedTuple 3 (n-s)) : coefficientPrefixPart (h := 1) (k := 3) a R V S T^2 ≤
      16*(s : ℝ)*∑ i : Fin s, H i S T^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s)) (fun i => H i S T) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    have hC : coefficientPrefixPart (h := 1) (k := 3) a R V S T=4*∑ i : Fin s, H i S T := by
      let E : (Fin 1 → Fin s) ≃ Fin s :=
        { toFun := fun I => I 0
          invFun := fun i _ => i
          left_inv := by intro I; funext q; fin_cases q; rfl
          right_inv := by intro i; rfl }
      unfold coefficientPrefixPart
      norm_num only [show (4 : ℕ).choose 1=4 by decide,Nat.cast_ofNat]
      rw [← Equiv.sum_comp E.symm]
      apply congrArg (fun x : ℝ => 4*x)
      apply sum_congr rfl
      intro i hi
      have hh := hraw i S T
      convert hh using 1
      congr 1 <;> funext q <;> fin_cases q <;> rfl
    rw [hC]
    nlinarith only [h]
  have hsum : (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), coefficientPrefixPart (h := 1) (k := 3) a R V S T^2) ≤
      16*(s : ℝ)*∑ i : Fin s, ∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), H i S T^2 := by
    calc
      _ ≤ ∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s), 16*(s : ℝ)*∑ i : Fin s, H i S T^2 :=
        sum_le_sum (fun S hS => sum_le_sum (fun T hT => hpoint S T))
      _ = _ := by
        simp only [mul_sum]
        conv_lhs => enter [2,S]; rw [sum_comm]
        rw [sum_comm]
  have hselected := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin s))) => hselect i)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by positivity : (0 : ℝ) ≤ (s : ℝ)/36)
  exact hsum.trans (by convert hscaled using 1 <;> ring)

end
end Slice.SymmetricGroup
