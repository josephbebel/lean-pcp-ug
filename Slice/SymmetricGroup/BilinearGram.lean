import Slice.SymmetricGroup.PrefixGram
/-!
# Bilinear Gram identities for coefficient arrays on `S_n`

Bilinear versions, for two coefficient arrays `a` and `b` of the same degree, of Claim 6.4 of
Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*, and of a
Parseval-type computation of their §6.2. Only `b` is assumed normalized
(`IsNormalizedArray`); in the intersection identities `a` is assumed coordinate-symmetric. For an
array `a`, write `â(A, B)` for the sum of the coefficients `a_{S,T}` whose source and target
tuples have images `A` and `B`. The pairings
`∑ a_{S,T} b_{U,W} ∑_π x_{S→T}(π) x_{U→W}(π)` are computed exactly as a factorial placement
count times `∑_{A,B} â(A,B)·b̂(A,B)`; the source and target zero sums of `b` turn sums over
tuples outside a support into sums inside it. The result is a signed sum and need not be
nonnegative; `bilinear_gram_intersection_prefix_sq_le` bounds its square by Cauchy–Schwarz.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section
/-- For `b` normalized, `∑_{S,T} a_{S,T} ∑ b_{U,W}`, where `U` and `W` range over the tuples
avoiding the images of `S` and `T`, equals `∑_{A,B} â(A,B)·b̂(A,B)`. -/
theorem normalized_disjoint_pair_sum_eq_support_mul {d n : ℕ}
    (a b : CoefficientArray d n) (hb : IsNormalizedArray d b) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ W : {W : OrderedTuple d n // ∀ i, W.val i ∉ univ.image T.val}, b U.val W.val) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          if univ.image S.val=A ∧ univ.image T.val=B then a S T else 0) *
        (∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
          if univ.image U.val=A ∧ univ.image W.val=B then b U W else 0) := by
  classical
  have hsub (R : OrderedTuple d n) (f : OrderedTuple d n → ℝ) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image R.val}, f U.val) =
        ∑ U : OrderedTuple d n, if univ.image U.val=univ.image R.val then f U else 0 := by
    have h :
        (∑ U∈univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i∈univ.image R.val), f U) =
          ∑ U : {U : OrderedTuple d n // ∀ i, U.val i∈univ.image R.val}, f U.val :=
      sum_subtype (p := fun U : OrderedTuple d n => ∀ i, U.val i∈univ.image R.val)
        (univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i∈univ.image R.val))
        (by intro U; simp) f
    rw [sum_filter] at h
    simp_rw [orderedTuple_image_eq_iff] at h
    exact h.symm
  have hpoint (S T : OrderedTuple d n) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ W : {W : OrderedTuple d n // ∀ i, W.val i ∉ univ.image T.val}, b U.val W.val) =
        ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
          if univ.image U.val=univ.image S.val ∧ univ.image W.val=univ.image T.val then b U W else 0 := by
    rw [normalized_outside_pair_sum_eq_inside b hb
      (fun i => i∈univ.image S.val) (fun i => i∈univ.image T.val)]
    refine (hsub S (fun U =>
      ∑ W : {W : OrderedTuple d n // ∀ i, W.val i∈univ.image T.val}, b U W.val)).trans ?_
    apply sum_congr rfl
    intro U hU
    by_cases h : univ.image U.val=univ.image S.val
    · rw [ite_eq_left h]
      have hh := hsub T (fun W => b U W)
      refine hh.trans ?_
      apply sum_congr rfl
      intro W hW
      simp only [h,true_and]
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro W hW
      exact ite_eq_right (fun hh => h hh.1)
  simp_rw [hpoint]
  let X := OrderedTuple d n × OrderedTuple d n
  let Y := Finset (Fin n) × Finset (Fin n)
  let g : X → Y := fun ST => (univ.image ST.1.val,univ.image ST.2.val)
  let f : X → ℝ := fun ST => a ST.1 ST.2
  let h : X → ℝ := fun UW => b UW.1 UW.2
  have hregroup :
      (∑ x : X, f x * ∑ y : X, if g y=g x then h y else 0) =
        ∑ z : Y, (∑ x : X, if g x=z then f x else 0) *
          (∑ y : X, if g y=z then h y else 0) := by
    rw [← sum_fiberwise univ g (fun x => f x * ∑ y : X, if g y=g x then h y else 0)]
    apply sum_congr rfl
    intro z hz
    rw [sum_filter]
    calc
      _ = ∑ x : X, (if g x=z then f x else 0) *
          (∑ y : X, if g y=z then h y else 0) := by
        apply sum_congr rfl
        intro x hx
        by_cases hh : g x=z <;> simp [hh]
      _ = _ := by rw [← sum_mul]
  simpa only [X,Y,g,f,h,Fintype.sum_prod_type,Prod.mk.injEq] using hregroup
/-- For `b` normalized, the pairing
`∑_{S,T} a_{S,T} ∑_{U avoiding S} ∑_V b_{U,V} ∑_π x_{S→T}(π)·x_{U→V}(π)` equals
`(n - 2d)! · ∑_{A,B} â(A,B)·b̂(A,B)`. -/
theorem disjoint_permutation_bilinear_gram_eq_support_mul {d n : ℕ}
    (a b : CoefficientArray d n) (hb : IsNormalizedArray d b) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, b U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π) =
    (Nat.factorial (n-(d+d)) : ℝ) *
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          if univ.image S.val=A ∧ univ.image T.val=B then a S T else 0) *
        (∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
          if univ.image U.val=A ∧ univ.image V.val=B then b U V else 0) := by
  classical
  have hpoint (S T : OrderedTuple d n) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, b U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π) =
      (Nat.factorial (n-(d+d)) : ℝ) *
        ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
          ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, b U.val V.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro U hU
    exact sum_disjoint_target_gram b S T U.val U.property
  calc
    _ = ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        (Nat.factorial (n-(d+d)) : ℝ) *
          (a S T * ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
            ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, b U.val V.val) := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro T hT
      rw [hpoint S T]
      ring
    _ = (Nat.factorial (n-(d+d)) : ℝ) *
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          a S T * ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
            ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, b U.val V.val) := by
      simp only [mul_sum]
    _ = _ := congrArg (fun x : ℝ => (Nat.factorial (n-(d+d)) : ℝ)*x)
      (normalized_disjoint_pair_sum_eq_support_mul a b hb)
/-- For `a` coordinate-symmetric, `b` normalized, and tuples `R, V` of length `s`: the sum of
`a_{S,T}·b_{U,W}·∑_π x_{S→T}(π)·x_{U→W}(π)` over the degree-`(s+t)` tuples whose pair supports
intersect exactly in the pair support of `(R, V)` equals
`((s+t)ₛ)² · ((n-s) - 2t)! · ∑_{A,B} â_{R,V}(A,B)·b̂_{R,V}(A,B)`, where `â_{R,V}` and
`b̂_{R,V}` are built from the restrictions `coefficientRestriction a R V` and
`coefficientRestriction b R V`, and `(s+t)ₛ = (s+t).descFactorial s`. -/
theorem bilinear_gram_intersection_prefix_eq {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a)
    (b : CoefficientArray (s+t) n) (hb : IsNormalizedArray (s+t) b)
    (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
        a S T * b U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)) =
    (((s+t).descFactorial s : ℝ)^2) * (Nat.factorial ((n-s)-(t+t)) : ℝ) *
      ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
        (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0) *
        (∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
          if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b R V U W else 0) := by
  classical
  let G : OrderedTuple (s+t) n → OrderedTuple (s+t) n →
      OrderedTuple (s+t) n → OrderedTuple (s+t) n → ℝ := fun S T U W =>
    a S T * b U W *
      (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)
  have hsym := ha
  have hsymb := isCoordinateSymmetric_of_isNormalizedArray b hb
  have hleft : ∀ σ S T U W, G (orderedTupleReindex σ S) (orderedTupleReindex σ T) U W = G S T U W := by
    intro σ S T U W
    dsimp only [G]
    rw [hsym σ S T,orderedTuplePairSupport_reindex]
    have hk : (∑ π : Equiv.Perm (Fin n),
        permMonomial (orderedTupleReindex σ S) (orderedTupleReindex σ T) π * permMonomial U W π) =
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
      apply sum_congr rfl
      intro π hπ
      rw [congrFun (permMonomial_reindex σ S T) π]
    rw [hk]
  have hright : ∀ σ S T U W, G S T (orderedTupleReindex σ U) (orderedTupleReindex σ W) = G S T U W := by
    intro σ S T U W
    dsimp only [G]
    rw [hsymb σ U W,orderedTuplePairSupport_reindex]
    have hk : (∑ π : Equiv.Perm (Fin n),
        permMonomial S T π * permMonomial (orderedTupleReindex σ U) (orderedTupleReindex σ W) π) =
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
      apply sum_congr rfl
      intro π hπ
      rw [congrFun (permMonomial_reindex σ U W) π]
    rw [hk]
  have hin (S T U W : OrderedTuple (s+t) n) :
      G S T U W =
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0 else 0 := by
    by_cases h : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V
    · have hL : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T := by
        rw [← h]
        exact inter_subset_left
      have hR : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W := by
        rw [← h]
        exact inter_subset_right
      rw [ite_eq_left hL,ite_eq_left hR]
    · simp only [G,ite_eq_right h,mul_zero,ite_self]
  have hprefix :
      (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
        ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n, G S T U W) =
      (((s+t).descFactorial s : ℝ)^2) *
        ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
            G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
              (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
    calc
      _ = ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
          ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
            if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
              if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0 else 0 := by
        apply sum_congr rfl
        intro S hS
        apply sum_congr rfl
        intro T hT
        apply sum_congr rfl
        intro U hU
        apply sum_congr rfl
        intro W hW
        exact hin S T U W
      _ = _ := by
        simp only [sum_ite_irrel,sum_const_zero]
        simpa only [pow_two] using sum_pairSupport_joint_prefix_reindex G hleft hright R V
  change (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
    ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n, G S T U W) = _
  rw [hprefix]
  dsimp only [G]
  simp_rw [sum_permMonomial_inter_prefix]
  let aR := coefficientRestriction a R V
  let bR := coefficientRestriction b R V
  have hsub (I J : OrderedTuple t (n-s)) :
      (∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), aR I J * bR U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
      aR I J * ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
        ∑ W : OrderedTuple t (n-s), bR U.val W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ := by
    have hs :
        (∑ U ∈ univ.filter (fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val),
          ∑ W : OrderedTuple t (n-s), bR U W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ) =
        ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
          ∑ W : OrderedTuple t (n-s), bR U.val W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ :=
      sum_subtype (p := fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val)
        (univ.filter (fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val))
        (by intro U; simp) (fun U => ∑ W : OrderedTuple t (n-s), bR U W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ)
    rw [← hs,sum_filter,mul_sum]
    apply sum_congr rfl
    intro U hU
    by_cases h : ∀ i, U.val i ∉ univ.image I.val
    · simp only [ite_eq_left h,mul_sum,mul_assoc]
    · simp only [ite_eq_right h,mul_zero,sum_const_zero]
  have hsum :
      (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
        ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), aR I J * bR U W *
          (if (∀ i, U.val i ∉ univ.image I.val) then
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
      (Nat.factorial ((n-s)-(t+t)) : ℝ) *
        ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
          (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
            if univ.image I.val=A ∧ univ.image J.val=B then aR I J else 0) *
          (∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
            if univ.image U.val=A ∧ univ.image W.val=B then bR U W else 0) := by
    simp_rw [hsub]
    exact disjoint_permutation_bilinear_gram_eq_support_mul aR bR (isNormalizedArray_coefficientRestriction b hb R V)
  change (((s+t).descFactorial s : ℝ)^2) *
    (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), aR I J * bR U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) = _
  rw [hsum]
  ring

/-- The square of the sum in `bilinear_gram_intersection_prefix_eq` is at most the product of
the corresponding expressions with `â_{R,V}·b̂_{R,V}` replaced by `â_{R,V}²` and `b̂_{R,V}²`
(Cauchy–Schwarz over the pairs `(A, B)`). -/
theorem bilinear_gram_intersection_prefix_sq_le {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a)
    (b : CoefficientArray (s+t) n) (hb : IsNormalizedArray (s+t) b)
    (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
        a S T * b U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0))^2 ≤
      ((((s+t).descFactorial s : ℝ)^2) * (Nat.factorial ((n-s)-(t+t)) : ℝ) *
        ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)), (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0)^2) *
      ((((s+t).descFactorial s : ℝ)^2) * (Nat.factorial ((n-s)-(t+t)) : ℝ) *
        ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)), (∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
          if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b R V U W else 0)^2) := by
  classical
  rw [bilinear_gram_intersection_prefix_eq a ha b hb R V]
  let Y := Finset (Fin (n-s)) × Finset (Fin (n-s))
  let f : Y → ℝ := fun AB => ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
    if univ.image I.val=AB.1 ∧ univ.image J.val=AB.2 then coefficientRestriction a R V I J else 0
  let g : Y → ℝ := fun AB => ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
    if univ.image U.val=AB.1 ∧ univ.image W.val=AB.2 then coefficientRestriction b R V U W else 0
  let c : ℝ := (((s+t).descFactorial s : ℝ)^2) * (Nat.factorial ((n-s)-(t+t)) : ℝ)
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset Y)) f g
  have hscaled := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
  have hbound : (c*(∑ AB : Y, f AB*g AB))^2 ≤
      (c*∑ AB : Y, f AB^2)*(c*∑ AB : Y, g AB^2) := by
    calc
      _ = c^2*(∑ AB : Y, f AB*g AB)^2 := by ring
      _ ≤ c^2*((∑ AB : Y, f AB^2)*(∑ AB : Y, g AB^2)) := hscaled
      _ = _ := by ring
  simpa only [Y,f,g,c,Fintype.sum_prod_type] using hbound


end
end Slice.SymmetricGroup
