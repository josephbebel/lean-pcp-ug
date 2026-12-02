import Slice.SymmetricGroup.Gram.CubicContaining
/-!
# The conditional second moment of a cubic restriction

For a normalized degree-3 coefficient array `a` on `S_n` and a prefix matching `π(R) = V` of `s`
pairs, the restriction `π ↦ f(prefixExtendPermutation R V π)` of `f = coefficientRepresentation a`
splits (`cubic_prefix_restriction_eq`) into the avoiding part, the containing quadratic with one
fixed coordinate, the linear statistic `cubicContainingLinearMatrix` with two fixed coordinates, and
the constant `cubicFixedPart`. This file bounds the variance of the linear statistic by the
two-pair analytic influences of `a` (`cubic_containing_linear_centered_square_le`) and combines the
three variance bounds into `cubic_restriction_secondMoment_le`, which bounds
`E[f² | π(R) = V]` by the squared conditional mean plus the variance terms.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `g i i = 0` for all `i`, then `∑_{i,j} g i j` is the sum of `g` over ordered pairs of
distinct indices. -/
theorem sum_ordered_two_tuple_of_diagonal_zero {s : ℕ} (g : Fin s → Fin s → ℝ)
    (hg : ∀ i, g i i=0) :
    (∑ i : Fin s, ∑ j : Fin s, g i j) = ∑ P : OrderedTuple 2 s, g (P.val 0) (P.val 1) := by
  classical
  let E : OrderedTuple 2 s ≃ {ij : Fin s × Fin s // ij.1 ≠ ij.2} :=
    { toFun := fun P => ⟨(P.val 0,P.val 1),fun h => (by decide : (0 : Fin 2) ≠ 1) (P.property h)⟩
      invFun := fun ij => ⟨![ij.val.1,ij.val.2],injectiveTwo_vector ij.property⟩
      left_inv := by intro P; apply Subtype.ext; funext q; fin_cases q <;> rfl
      right_inv := by intro ij; apply Subtype.ext; rfl }
  have h := E.sum_comp (fun ij => g ij.val.1 ij.val.2)
  have hf : (∑ ij ∈ (univ : Finset (Fin s × Fin s)).filter (fun ij => ij.1 ≠ ij.2), g ij.1 ij.2) =
      ∑ ij : {ij : Fin s × Fin s // ij.1 ≠ ij.2}, g ij.val.1 ij.val.2 :=
    sum_subtype (p := fun ij : Fin s × Fin s => ij.1 ≠ ij.2)
      (univ.filter (fun ij : Fin s × Fin s => ij.1 ≠ ij.2)) (by intro ij; simp)
      (fun ij => g ij.1 ij.2)
  rw [← hf,sum_filter] at h
  simp only [Fintype.sum_prod_type] at h
  change (∑ P : OrderedTuple 2 s, g (P.val 0) (P.val 1)) =
    ∑ i : Fin s, ∑ j : Fin s, if i ≠ j then g i j else 0 at h
  rw [h]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i=j
  · subst j; simp [hg]
  · simp [hij]

/-- The squared entries of `cubicContainingLinearMatrix a R V` sum to at most `s² n / 4` times the
sum over ordered pairs `P` of prefix positions of `permAnalyticInfluenceLayer` of the degree-3
array `a` at the two-pair prefix `(R ∘ P, V ∘ P)`. -/
theorem cubic_containing_linear_matrix_mass_le {s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 3 n) (R V : OrderedTuple s n) :
    (∑ x : Fin (n-s), ∑ y : Fin (n-s), cubicContainingLinearMatrix a R V x y^2) ≤
      ((s : ℝ)^2*(n : ℝ)/4)*∑ P : OrderedTuple 2 s,
        permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩ := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let head (A : OrderedTuple s n) (P : OrderedTuple 2 s) : OrderedTuple 2 n :=
    ⟨fun q => A.val (P.val q),A.property.comp P.property⟩
  have hne (A : OrderedTuple s n) (P : OrderedTuple 2 s) (q : Fin 2) (x : Fin (n-s)) :
      (head A P).val q ≠ orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x := by
    intro h
    exact orderedTupleEmbeddingComplement_mem ⟨A.val,A.property⟩ x (mem_image.mpr ⟨P.val q,mem_univ _,h⟩)
  have hinj (A : OrderedTuple s n) (P : OrderedTuple 2 s) (x : Fin (n-s)) :
      Function.Injective (![(head A P).val 0,(head A P).val 1,
        orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x] : Fin 3 → Fin n) := by
    have h01 : (head A P).val 0 ≠ (head A P).val 1 :=
      fun h => (by decide : (0 : Fin 2) ≠ 1) ((head A P).property h)
    apply Fin.cons_injective_of_injective
    · rintro ⟨q,hq⟩
      fin_cases q
      · exact h01 hq.symm
      · exact hne A P 0 x hq.symm
    · exact injectiveTwo_vector (hne A P 1 x)
  let tuple (A : OrderedTuple s n) (P : OrderedTuple 2 s) (x : Fin (n-s)) : OrderedTuple 3 n :=
    ⟨![(head A P).val 0,(head A P).val 1,orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x],hinj A P x⟩
  let H (P : OrderedTuple 2 s) (x y : Fin (n-s)) := a (tuple R P x) (tuple V P y)
  have htuple (A : OrderedTuple s n) (P : OrderedTuple 2 s) : Function.Injective (tuple A P) := by
    intro x y h
    exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      (congrArg (fun Z : OrderedTuple 3 n => Z.val 2) h)
  have hguard (A : OrderedTuple s n) (P : OrderedTuple 2 s) (x : Fin (n-s)) :
      orderedTuplePrefixPart (by decide : 2 ≤ 3) (tuple A P x)=head A P := by
    apply Subtype.ext
    funext q
    fin_cases q <;> rfl
  have hraw (P : OrderedTuple 2 s) (x y : Fin (n-s)) :
      rawCoefficient a (tuple R P x).val (tuple V P y).val=H P x y := by
    rw [rawCoefficient,dite_eq_left (tuple R P x).property,dite_eq_left (tuple V P y).property]
  have hselect (P : OrderedTuple 2 s) : 36*(∑ x : Fin (n-s), ∑ y : Fin (n-s), H P x y^2) ≤
      (n : ℝ)*permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a (head R P) (head V P) := by
    let X := Fin (n-s) × Fin (n-s)
    let Y := OrderedTuple 3 n × OrderedTuple 3 n
    let f : X → Y := fun xy => (tuple R P xy.1,tuple V P xy.2)
    let G : Y → ℝ := fun ST =>
      if orderedTuplePrefixPart (by decide : 2 ≤ 3) ST.1=head R P ∧
          orderedTuplePrefixPart (by decide : 2 ≤ 3) ST.2=head V P
      then a ST.1 ST.2^2 else 0
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (htuple R P (congrArg Prod.fst h)) (htuple V P (congrArg Prod.snd h))
    have hmass : (∑ x : Fin (n-s), ∑ y : Fin (n-s), H P x y^2) ≤ ∑ ST : Y, G ST := by
      have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun xy => H P xy.1 xy.2^2) (g := G) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro xy hxy; simp only [G,f,hguard,eq_self,true_and,ite_true,H]; exact le_rfl)
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [X,Fintype.sum_prod_type] using h
    have hI := influence_eq_prefix_sum (by decide : 2 ≤ 3) a (head R P) (head V P)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hI' : (n : ℝ)*permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a (head R P) (head V P) =
        36*∑ ST : Y, G ST := by
      rw [hI]
      simp only [Y,G,Fintype.sum_prod_type]
      norm_num
      field_simp
    rw [hI']
    exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have hB (x y : Fin (n-s)) : cubicContainingLinearMatrix a R V x y=3*∑ P : OrderedTuple 2 s, H P x y := by
    unfold cubicContainingLinearMatrix
    have hdiag (i : Fin s) : rawCoefficient a ![R.val i,R.val i,U x] ![V.val i,V.val i,W y]=0 := by
      have hbad : ¬Function.Injective (![R.val i,R.val i,U x] : Fin 3 → Fin n) :=
        fun h => (by decide : (0 : Fin 3) ≠ 1) (h (by rfl))
      simp only [rawCoefficient,dite_eq_right hbad]
    rw [sum_ordered_two_tuple_of_diagonal_zero _ hdiag]
    exact congrArg (fun z : ℝ => 3*z) (sum_congr rfl (fun P hP => hraw P x y))
  have hcard : (Fintype.card (OrderedTuple 2 s) : ℝ) ≤ (s : ℝ)^2 := by
    have h := Fintype.card_le_of_injective (fun P : OrderedTuple 2 s => (P.val 0,P.val 1)) (by
      intro P Q h
      apply Subtype.ext
      funext q
      fin_cases q
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using (Nat.cast_le (α := ℝ)).mpr h
  have hpoint (x y : Fin (n-s)) : cubicContainingLinearMatrix a R V x y^2 ≤
      9*(s : ℝ)^2*∑ P : OrderedTuple 2 s, H P x y^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (OrderedTuple 2 s)) (fun P => H P x y) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have h' : (∑ P : OrderedTuple 2 s, H P x y)^2 ≤ (s : ℝ)^2*∑ P : OrderedTuple 2 s, H P x y^2 := by
      calc
        _ ≤ (∑ P : OrderedTuple 2 s, H P x y^2)*(Fintype.card (OrderedTuple 2 s) : ℝ) := h
        _ ≤ (∑ P : OrderedTuple 2 s, H P x y^2)*(s : ℝ)^2 := by gcongr
        _ = _ := by ring
    rw [hB]
    nlinarith only [h']
  have hsum : (∑ x : Fin (n-s), ∑ y : Fin (n-s), cubicContainingLinearMatrix a R V x y^2) ≤
      9*(s : ℝ)^2*∑ P : OrderedTuple 2 s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), H P x y^2 := by
    calc
      _ ≤ ∑ x : Fin (n-s), ∑ y : Fin (n-s), 9*(s : ℝ)^2*∑ P : OrderedTuple 2 s, H P x y^2 :=
        sum_le_sum (fun x hx => sum_le_sum (fun y hy => hpoint x y))
      _ = _ := by
        simp only [mul_sum]
        conv_lhs => enter [2,x]; rw [sum_comm]
        rw [sum_comm]
  have hselected := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 s))) => hselect P)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by positivity : (0 : ℝ) ≤ (s : ℝ)^2/4)
  exact hsum.trans (by convert hscaled using 1 <;> ring)

/-- For `2 ≤ n - s` and `n ≤ 2(n-s-1)`, the variance on `S_{n-s}` of the linear statistic
`π ↦ ∑_x cubicContainingLinearMatrix a R V x (π x)` is at most `s²/2` times the sum over ordered
pairs `P` of prefix positions of `permAnalyticInfluenceLayer` of `a` at the two-pair prefix
`(R ∘ P, V ∘ P)`. -/
theorem cubic_containing_linear_centered_square_le {s n : ℕ}
    (hn : 2 ≤ n-s) (hbalance : n ≤ 2*(n-s-1))
    (a : CoefficientArray 3 n) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)),
      ((∑ x : Fin (n-s), cubicContainingLinearMatrix a R V x (π x))-
        (∑ x : Fin (n-s), ∑ y : Fin (n-s), cubicContainingLinearMatrix a R V x y)/((n-s : ℕ) : ℝ))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((s : ℝ)^2/2)*∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩ := by
  have h := DegreeTwo.linear_permutation_centered_square_le hn (cubicContainingLinearMatrix a R V)
  have hmass := cubic_containing_linear_matrix_mass_le (by omega : 0 < n) a R V
  have hp : (0 : ℝ) < ((n-s-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-s-1)
  have hratio : (n : ℝ)/((n-s-1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast hbalance
  have henergy : 0 ≤ ∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩ := by
    apply sum_nonneg
    intro P hP
    unfold permAnalyticInfluenceLayer
    positivity
  calc
    _ ≤ (1/((n-s-1 : ℕ) : ℝ))*(((s : ℝ)^2*(n : ℝ)/4)*
        ∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) :=
      h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = ((n : ℝ)/((n-s-1 : ℕ) : ℝ))*(((s : ℝ)^2/4)*
        ∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) := by ring
    _ ≤ 2*(((s : ℝ)^2/4)*∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
        ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
        ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

/-- For `12 ≤ n - s` and `n ≤ 2(n-s-1)`, the conditional second moment
`E[f² | π(R) = V]` of `f = coefficientRepresentation a`, with `a` normalized of degree 3, is at
most the squared conditional mean plus `3 · (C · E[f²] + 8s ∑_i I_{R i, V i} + (s²/2) ∑_P I_P)`
with `C = 2¹⁵ s² + 2²² s²/(n-s) + 384 + 9216 s³`, the sum of the variance bounds for the avoiding
part, the containing quadratic and the two-fixed-coordinate linear statistic. Here `I_{R i, V i}`
and `I_P` are `permAnalyticInfluenceLayer` of `a` at the one-pair prefixes `(R i, V i)` and the
two-pair prefixes `(R ∘ P, V ∘ P)`. -/
theorem cubic_restriction_secondMoment_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hbalance : n ≤ 2*(n-s-1))
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    permCondSq (coefficientRepresentation a) R V ≤
      ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2+
      3*((32768*(s : ℝ)^2+4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ)+384+9216*(s : ℝ)^3)*
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
        8*(s : ℝ)*(∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))+
        ((s : ℝ)^2/2)*∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let A : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation (coefficientAvoidance a R V)
  let C : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation (cubicContainingQuadratic a R V)
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ x : Fin m, cubicContainingLinearMatrix a R V x (π x)
  let G : Equiv.Perm (Fin m) → ℝ := fun π => coefficientRepresentation a (prefixExtendPermutation R V π)
  let μA : ℝ := (∑ π : Equiv.Perm (Fin m), A π)/N
  let μC : ℝ := (∑ π : Equiv.Perm (Fin m), C π)/N
  let K : ℝ := (∑ x : Fin m, ∑ y : Fin m, cubicContainingLinearMatrix a R V x y)/(m : ℝ)
  let D : ℝ := μA+μC+K+cubicFixedPart a R V
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : s ≤ n-s := by omega
  have hA := cubic_avoidance_centered_secondMoment_le hn hs a ha R V
  have hC := cubic_containing_quadratic_centered_secondMoment_le (by omega : 8 ≤ n-s) hs a ha R V
  have hL := cubic_containing_linear_centered_square_le (by omega : 2 ≤ n-s) hbalance a R V
  change (∑ π : Equiv.Perm (Fin m), (A π-μA)^2)/N ≤ _ at hA
  change (∑ π : Equiv.Perm (Fin m), (C π-μC)^2)/N ≤ _ at hC
  change (∑ π : Equiv.Perm (Fin m), (L π-K)^2)/N ≤ _ at hL
  have hpoint (π : Equiv.Perm (Fin m)) : (G π-D)^2 ≤
      3*(A π-μA)^2+3*(C π-μC)^2+3*(L π-K)^2 := by
    have h := cubic_prefix_restriction_eq a ha.coordinateSymmetric R V π
    change G π=A π+C π+(L π+cubicFixedPart a R V) at h
    have hid : G π-D=(A π-μA)+(C π-μC)+(L π-K) := by dsimp only [D]; linarith only [h]
    rw [hid]
    nlinarith [sq_nonneg ((A π-μA)-(C π-μC)),sq_nonneg ((A π-μA)-(L π-K)),
      sq_nonneg ((C π-μC)-(L π-K))]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hpoint π)
  simp only [sum_add_distrib,← mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN.le
  simp only [add_div,mul_div_assoc] at hdiv
  have hvar : (∑ π : Equiv.Perm (Fin m), (G π-D)^2)/N ≤
      3*((32768*(s : ℝ)^2+4194304*(s : ℝ)^2/(m : ℝ)+384+9216*(s : ℝ)^3)*E+
        8*(s : ℝ)*(∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))+
        ((s : ℝ)^2/2)*∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) a
          ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
          ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) := by
    nlinarith only [hA,hC,hL,hdiv]
  have hidentity : (∑ π : Equiv.Perm (Fin m), G π^2)/N = (∑ π, (G π-D)^2)/N+
      ((∑ π, G π)/N)^2-(D-(∑ π, G π)/N)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change (∑ π, G π^2)/N =
      ((∑ π, G π^2)-(2*∑ π, G π)*D+N*D^2)/N+
        ((∑ π, G π)/N)^2-(D^2-2*D*((∑ π, G π)/N)+((∑ π, G π)/N)^2)
    field_simp
    ring
  rw [permCondSq_eq_prefix_complement_mean]
  change (∑ π, G π^2)/N ≤ _
  rw [hidentity]
  change _ ≤ ((∑ π, G π)/N)^2+_
  nlinarith only [hvar,sq_nonneg (D-(∑ π, G π)/N)]

end
end Slice.SymmetricGroup
