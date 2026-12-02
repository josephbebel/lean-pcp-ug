import Slice.SymmetricGroup.Gram.FiberEnergy
import Slice.SymmetricGroup.BilinearGram
import Slice.SymmetricGroup.MixedDegree

/-!
# The Gram upper bound and the normalized top component

This file proves the Gram upper bound of Claim 6.4 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*: for a normalized coefficient array `a` of degree `d`
on `S_n` with `4d ≤ n`,
`∑_π (coefficientRepresentation a)(π)² ≤ 2 · d! · (n-d)! · ∑_{S,T} a S T²`
(`coefficient_gram_upper_bound`).

The proof writes the moment `∑_π (coefficientRepresentation a)(π) (coefficientRepresentation b)(π)`,
for coordinate symmetric `a` and normalized `b`, as the frame pairing `coefficientFramePairing a b`:
a weighted sum over common prefix matchings `(R, V)` of size `s` and tail supports `(A, B)`, in
which each matching is counted through its `s!` ordered representatives
(`coefficientFramePairing_eq_moment`). Cauchy–Schwarz over the joint index `(s, R, V, A, B)` and the
frame energy bound `coefficientFrameEnergy_le` then give `normalized_bilinear_moment_sq_le`.

For a coordinate symmetric array that is not normalized, `exists_normalized_top_component_le`
writes `coefficientRepresentation a` as a normalized degree-`(k+1)` part plus a function of degree
`≤ k`, and bounds the norm of the normalized part by the same Gram constant.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section
/-- Each pair support `orderedTuplePairSupport R V` (a set of matched pairs) has exactly `s!`
ordered
representatives `(S, T)`. -/
theorem sum_ordered_pairSupport_fiber {s n : ℕ} (R V : OrderedTuple s n) (x : ℝ) :
    (∑ S : OrderedTuple s n, ∑ T : OrderedTuple s n,
      if orderedTuplePairSupport S T=orderedTuplePairSupport R V then x else 0) =
        (s.factorial : ℝ)*x := by
  rw [← orderedTuplePairSupportFiber_sum_eq_nested,
    orderedTuplePairSupportFiber_sum_eq_card_mul (a := fun _ _ => x) (by intro σ S T; rfl)
      R V _ rfl,orderedTuplePairSupportFiber_card_eq_factorial]

/-- Summing over all `s ≤ d` and all ordered representatives `(R, V)` of the intersection of the
pair
supports of `(S, T)` and `(U, W)`, with weight `1/s!`, counts that intersection exactly once. -/
theorem matching_intersection_ordered_average {d n : ℕ}
    (S T U W : OrderedTuple d n) (x : ℝ) :
    (∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
      ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        if orderedTuplePairSupport R V=orderedTuplePairSupport S T∩orderedTuplePairSupport U W
          then x else 0)=x := by
  classical
  let C := orderedTuplePairSupport S T∩orderedTuplePairSupport U W
  have hle : C.card≤d := by
    have h := card_le_card (inter_subset_left :
      orderedTuplePairSupport S T∩orderedTuplePairSupport U W⊆orderedTuplePairSupport S T)
    simpa only [orderedTuplePairSupport_card] using h
  let c : Fin (d+1) := ⟨C.card,by omega⟩
  have hzero (s : Fin (d+1)) (hsc : s≠c) :
      (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        if orderedTuplePairSupport R V=C then x else 0)=0 := by
    apply sum_eq_zero
    intro R hR
    apply sum_eq_zero
    intro V hV
    apply ite_eq_right
    intro h
    apply hsc
    apply Fin.ext
    have hc := congrArg Finset.card h
    simpa only [orderedTuplePairSupport_card] using hc
  change (∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
    ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
      if orderedTuplePairSupport R V=C then x else 0)=x
  have hcollapse :
      (∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if orderedTuplePairSupport R V=C then x else 0) =
      (1/(c.val.factorial : ℝ)) *
        ∑ R : OrderedTuple c.val n, ∑ V : OrderedTuple c.val n,
          if orderedTuplePairSupport R V=C then x else 0 := by
    apply sum_eq_single c
    · intro s hs hsc
      rw [hzero s hsc,mul_zero]
    · intro hc
      exact False.elim (hc (mem_univ _))
  rw [hcollapse]
  obtain ⟨R,V,hRV⟩ := exists_orderedTuplePairSupport_eq_of_subset S T C inter_subset_left
  have hsum :
      (∑ R' : OrderedTuple c.val n, ∑ V' : OrderedTuple c.val n,
        if orderedTuplePairSupport R' V'=C then x else 0)=(c.val.factorial : ℝ)*x := by
    simpa only [hRV] using sum_ordered_pairSupport_fiber R V x
  rw [hsum]
  have hf : (c.val.factorial : ℝ)≠0 := by positivity
  field_simp

/-- The frame pairing of two arrays of degree `d`: the bilinear form whose diagonal is
`coefficientFrameEnergy`, pairing for each `s ≤ d`, prefix pair `(R, V)` and tail supports `(A, B)`
the support-fiber sums of the restrictions of `a` and of `b`, with weight
`((d)_s)² (n-s-2(d-s))! / s!`. -/
def coefficientFramePairing {d n : ℕ} (a b : CoefficientArray d n) : ℝ :=
  ∑ s : Fin (d+1),
    let t := d-s.val
    let h : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
    let a0 : CoefficientArray (s.val+t) n :=
      fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
    let b0 : CoefficientArray (s.val+t) n :=
      fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)
    (((s.val+t).descFactorial s.val : ℝ)^2 *
        (Nat.factorial ((n-s.val)-(t+t)) : ℝ)/(s.val.factorial : ℝ)) *
      ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
        ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
          (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
            if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a0 R V I J else 0) *
          (∑ U : OrderedTuple t (n-s.val), ∑ W : OrderedTuple t (n-s.val),
            if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b0 R V U W else 0)

/-- `coefficientFramePairing a a = coefficientFrameEnergy a`. -/
theorem coefficientFramePairing_self {d n : ℕ} (a : CoefficientArray d n) :
    coefficientFramePairing a a=coefficientFrameEnergy a := by
  simp only [coefficientFramePairing,coefficientFrameEnergy,pow_two]

/-- For coordinate symmetric `a` and normalized `b`, the frame pairing equals the moment
`∑_π (coefficientRepresentation a)(π) (coefficientRepresentation b)(π)`. -/
theorem coefficientFramePairing_eq_moment {d n : ℕ}
    (a b : CoefficientArray d n) (ha : IsCoordinateSymmetric a) (hb : IsNormalizedArray d b) :
    coefficientFramePairing a b =
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π*coefficientRepresentation b π := by
  classical
  let X := (OrderedTuple d n × OrderedTuple d n) ×
    (OrderedTuple d n × OrderedTuple d n)
  let C : X → Finset (Fin (n*n)) := fun x =>
    orderedTuplePairSupport x.1.1 x.1.2∩orderedTuplePairSupport x.2.1 x.2.2
  let f : X → ℝ := fun x => a x.1.1 x.1.2*b x.2.1 x.2.2 *
    ∑ π : Equiv.Perm (Fin n), permMonomial x.1.1 x.1.2 π*permMonomial x.2.1 x.2.2 π
  have hcast {p q : ℕ} (h : p=q) (b : CoefficientArray q n)
      (hb : IsNormalizedArray q b) :
      IsNormalizedArray p (fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)) := by
    cases h
    exact hb
  have hcastSym {p q : ℕ} (h : p=q) (a : CoefficientArray q n)
      (ha : IsCoordinateSymmetric a) :
      IsCoordinateSymmetric (fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)) := by
    cases h
    exact ha
  have htransport {p q : ℕ} (h : p=q) (a b : CoefficientArray q n)
      (Q : Finset (Fin (n*n))) :
      (∑ S : OrderedTuple p n, ∑ T : OrderedTuple p n,
        ∑ U : OrderedTuple p n, ∑ W : OrderedTuple p n,
          a (orderedTupleCast h S) (orderedTupleCast h T) *
            b (orderedTupleCast h U) (orderedTupleCast h W) *
            (if orderedTuplePairSupport S T∩orderedTuplePairSupport U W=Q then
              ∑ π : Equiv.Perm (Fin n), permMonomial S T π*permMonomial U W π else 0)) =
      ∑ S : OrderedTuple q n, ∑ T : OrderedTuple q n,
        ∑ U : OrderedTuple q n, ∑ W : OrderedTuple q n, a S T*b U W *
          (if orderedTuplePairSupport S T∩orderedTuplePairSupport U W=Q then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π*permMonomial U W π else 0) := by
    cases h
    rfl
  have hblock (s : Fin (d+1)) :
      (let t := d-s.val
       let h : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
       let a0 : CoefficientArray (s.val+t) n :=
         fun S T => a (orderedTupleCast h S) (orderedTupleCast h T)
       let b0 : CoefficientArray (s.val+t) n :=
         fun S T => b (orderedTupleCast h S) (orderedTupleCast h T)
       (((s.val+t).descFactorial s.val : ℝ)^2 *
           (Nat.factorial ((n-s.val)-(t+t)) : ℝ)/(s.val.factorial : ℝ)) *
         ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
           ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
             (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
               if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a0 R V I J else 0) *
             (∑ U : OrderedTuple t (n-s.val), ∑ W : OrderedTuple t (n-s.val),
               if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b0 R V U W else 0)) =
        (1/(s.val.factorial : ℝ)) *
          ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
            ∑ x : X, if C x=orderedTuplePairSupport R V then f x else 0 := by
    let t := d-s.val
    have hs : s.val+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ s.isLt)
    let a0 : CoefficientArray (s.val+t) n :=
      fun S T => a (orderedTupleCast hs S) (orderedTupleCast hs T)
    let b0 : CoefficientArray (s.val+t) n :=
      fun S T => b (orderedTupleCast hs S) (orderedTupleCast hs T)
    have ha0 : IsCoordinateSymmetric a0 := hcastSym hs a ha
    have hb0 : IsNormalizedArray (s.val+t) b0 := hcast hs b hb
    have hcomponent (R V : OrderedTuple s.val n) :
        (∑ x : X, if C x=orderedTuplePairSupport R V then f x else 0) =
        (((s.val+t).descFactorial s.val : ℝ)^2) *
          (Nat.factorial ((n-s.val)-(t+t)) : ℝ) *
          ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
            (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
              if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a0 R V I J else 0) *
             (∑ U : OrderedTuple t (n-s.val), ∑ W : OrderedTuple t (n-s.val),
               if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b0 R V U W else 0) := by
      have hh := bilinear_gram_intersection_prefix_eq a0 ha0 b0 hb0 R V
      rw [htransport hs a b (orderedTuplePairSupport R V)] at hh
      simpa only [X,C,f,Fintype.sum_prod_type,mul_ite,mul_zero] using hh
    simp_rw [hcomponent]
    let c : ℝ := ((s.val+t).descFactorial s.val : ℝ)^2 *
      (Nat.factorial ((n-s.val)-(t+t)) : ℝ)
    let Z (R V : OrderedTuple s.val n) : ℝ :=
      ∑ A : Finset (Fin (n-s.val)), ∑ B : Finset (Fin (n-s.val)),
        (∑ I : OrderedTuple t (n-s.val), ∑ J : OrderedTuple t (n-s.val),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a0 R V I J else 0) *
        (∑ U : OrderedTuple t (n-s.val), ∑ W : OrderedTuple t (n-s.val),
          if univ.image U.val=A ∧ univ.image W.val=B then coefficientRestriction b0 R V U W else 0)
    change (c/(s.val.factorial : ℝ)) *
      (∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n, Z R V) =
      (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n, c*Z R V
    simp only [← mul_sum]
    ring
  have hframe : coefficientFramePairing a b =
      ∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          ∑ x : X, if C x=orderedTuplePairSupport R V then f x else 0 :=
    sum_congr rfl (fun s hs => hblock s)
  rw [hframe]
  have hswap :
      (∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          ∑ x : X, if C x=orderedTuplePairSupport R V then f x else 0) =
      ∑ x : X, ∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if C x=orderedTuplePairSupport R V then f x else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    rw [← mul_sum]
    congr 1
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro R hR
    exact sum_comm
  rw [hswap]
  have hcount (x : X) :
      (∑ s : Fin (d+1), (1/(s.val.factorial : ℝ)) *
        ∑ R : OrderedTuple s.val n, ∑ V : OrderedTuple s.val n,
          if C x=orderedTuplePairSupport R V then f x else 0)=f x := by
    simpa only [C,eq_comm] using
      matching_intersection_ordered_average x.1.1 x.1.2 x.2.1 x.2.2 (f x)
  simp_rw [hcount]
  have hexp := coefficient_product_moment_expansion a b
  simpa only [X,f,Fintype.sum_prod_type,mul_sum,mul_assoc] using hexp.symm



/-- For a normalized array, `coefficientFrameEnergy a = ∑_π (coefficientRepresentation a)(π)²`. -/
theorem coefficientFrameEnergy_eq_secondMoment {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    coefficientFrameEnergy a =
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2 := by
  have h := coefficientFramePairing_eq_moment a a
    (isCoordinateSymmetric_of_isNormalizedArray a ha) ha
  simpa only [coefficientFramePairing_self,pow_two] using h


/-- Cauchy–Schwarz for the frame pairing:
`(coefficientFramePairing a b)² ≤ coefficientFrameEnergy a · coefficientFrameEnergy b`. -/
theorem coefficientFramePairing_sq_le {d n : ℕ} (a b : CoefficientArray d n) :
    coefficientFramePairing a b^2 ≤ coefficientFrameEnergy a*coefficientFrameEnergy b := by
  classical
  let X : Type := Σ s : Fin (d+1),
    (OrderedTuple s.val n × OrderedTuple s.val n) ×
      (Finset (Fin (n-s.val)) × Finset (Fin (n-s.val)))
  let c : X → ℝ := fun x =>
    ((x.1.val+(d-x.1.val)).descFactorial x.1.val : ℝ)^2 *
      (Nat.factorial ((n-x.1.val)-((d-x.1.val)+(d-x.1.val))) : ℝ) /
        (x.1.val.factorial : ℝ)
  let f (u : CoefficientArray d n) (x : X) : ℝ :=
    let s := x.1.val
    let t := d-s
    let h : s+t=d := Nat.add_sub_of_le (Nat.le_of_lt_succ x.1.isLt)
    ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      if univ.image I.val=x.2.2.1 ∧ univ.image J.val=x.2.2.2 then
        u (orderedTupleCast h (coefficientRestrictionTuple x.2.1.1 I))
          (orderedTupleCast h (coefficientRestrictionTuple x.2.1.2 J)) else 0
  have hc (x : X) : 0≤c x := by dsimp only [c]; positivity
  have hpair (u v : CoefficientArray d n) :
      (∑ x : X, c x*(f u x*f v x))=coefficientFramePairing u v := by
    simp only [X,c,f,coefficientFramePairing,Fintype.sum_sigma,Fintype.sum_prod_type,
      coefficientRestriction,mul_sum]
  have henergy (u : CoefficientArray d n) :
      (∑ x : X, c x*(f u x)^2)=coefficientFrameEnergy u := by
    simpa only [pow_two,coefficientFramePairing_self] using hpair u u
  have hterm (x : X) :
      (Real.sqrt (c x)*f a x)*(Real.sqrt (c x)*f b x)=c x*(f a x*f b x) := by
    calc
      _ = (Real.sqrt (c x))^2*(f a x*f b x) := by ring
      _ = _ := by rw [Real.sq_sqrt (hc x)]
  have hnorm (u : CoefficientArray d n) (x : X) :
      (Real.sqrt (c x)*f u x)^2=c x*(f u x)^2 := by
    rw [mul_pow,Real.sq_sqrt (hc x)]
  have h := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset X))
    (fun x => Real.sqrt (c x)*f a x) (fun x => Real.sqrt (c x)*f b x)
  simp_rw [hterm,hnorm] at h
  rw [hpair,henergy,henergy] at h
  exact h

/-- Claim 6.4 (Gram upper bound): for a normalized array `a` of degree `d` with `4d ≤ n`,
`∑_π (coefficientRepresentation a)(π)² ≤ 2 · d! · (n-d)! · ∑_{S,T} a S T²`. -/
theorem coefficient_gram_upper_bound {d n : ℕ} (hn : 4*d≤n)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) ≤
      2*(d.factorial : ℝ)*((n-d).factorial : ℝ) *
        ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2 := by
  rw [← coefficientFrameEnergy_eq_secondMoment a ha]
  exact coefficientFrameEnergy_le hn a

/-- For `4d ≤ n`, coordinate symmetric `a` and normalized `b`, the squared moment
`(∑_π (coefficientRepresentation a)(π) (coefficientRepresentation b)(π))²` is at most
`2 · d! · (n-d)! · ∑ a² · ∑_π (coefficientRepresentation b)(π)²`. -/
theorem normalized_bilinear_moment_sq_le {d n : ℕ} (hn : 4*d≤n)
    (a b : CoefficientArray d n) (ha : IsCoordinateSymmetric a)
    (hb : IsNormalizedArray d b) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π*coefficientRepresentation b π)^2 ≤
      (2*(d.factorial : ℝ)*((n-d).factorial : ℝ) *
        ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) *
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation b π^2 := by
  have h := coefficientFramePairing_sq_le a b
  rw [coefficientFramePairing_eq_moment a b ha hb,
    coefficientFrameEnergy_eq_secondMoment b hb] at h
  exact h.trans (mul_le_mul_of_nonneg_right (coefficientFrameEnergy_le hn a) (by positivity))


/-- For `4(k+1) ≤ n` and coordinate symmetric `a` of degree `k+1`, there are a normalized `b` of
degree `k+1` and `G` of degree `≤ k` with
`coefficientRepresentation a = coefficientRepresentation b + G`
and `∑_π (coefficientRepresentation b)(π)² ≤ 2 · (k+1)! · (n-k-1)! · ∑ a²`. -/
theorem exists_normalized_top_component_le {k n : ℕ} (hn : 4*(k+1)≤n)
    (a : CoefficientArray (k+1) n) (ha : IsCoordinateSymmetric a) :
    ∃ (b : CoefficientArray (k+1) n) (G : Equiv.Perm (Fin n) → ℝ),
      IsNormalizedArray (k+1) b ∧ G∈permDegreeLE n k ∧
        coefficientRepresentation a=coefficientRepresentation b+G ∧
        (∑ π : Equiv.Perm (Fin n), coefficientRepresentation b π^2) ≤
          2*((k+1).factorial : ℝ)*((n-(k+1)).factorial : ℝ) *
            ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2 := by
  classical
  obtain ⟨b,G,hb,hbmem,hG,hrep⟩ := normalized_rep_exists
    (coefficientRepresentation a) (coefficientRepresentation_mem_permDegreeLE a)
  have hb' : IsNormalizedArray (k+1) b := hb
  have horth := normalized_representation_orthogonal_lower (Nat.lt_succ_self k) b hb' G hG
  have hpair :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π*coefficientRepresentation b π) =
        ∑ π : Equiv.Perm (Fin n), coefficientRepresentation b π^2 := by
    calc
      _ = ∑ π : Equiv.Perm (Fin n),
          (coefficientRepresentation b π+G π)*coefficientRepresentation b π := by
        apply sum_congr rfl
        intro π hπ
        have h := congrFun hrep π
        simp only [Pi.add_apply] at h
        rw [h]
      _ = (∑ π : Equiv.Perm (Fin n), coefficientRepresentation b π^2) +
          ∑ π : Equiv.Perm (Fin n), G π*coefficientRepresentation b π := by
        simp only [add_mul,sum_add_distrib,pow_two]
      _ = _ := by rw [horth,add_zero]
  have h := normalized_bilinear_moment_sq_le hn a b ha hb'
  rw [hpair] at h
  refine ⟨b,G,hb',hG,hrep,?_⟩
  let N : ℝ := ∑ π : Equiv.Perm (Fin n), coefficientRepresentation b π^2
  let M : ℝ := 2*((k+1).factorial : ℝ)*((n-(k+1)).factorial : ℝ) *
    ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2
  change N≤M
  change N^2≤M*N at h
  have hN : 0≤N := by dsimp [N]; positivity
  by_cases hz : N=0
  · rw [hz]
    dsimp [M]
    positivity
  · have hpos : 0<N := lt_of_le_of_ne hN (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hpos).mp
    simpa only [pow_two] using h

end
end Slice.SymmetricGroup
