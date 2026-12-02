import Slice.SymmetricGroup.PrefixPermutation
import Slice.SymmetricGroup.Representation

/-!
# Restriction of a function on `S_n` at one fixed pair

Fix `R = (r)` and `V = (v)` and consider the permutations `π` with `π(r) = v`, written as
`prefixExtendPermutation R V ρ` for `ρ ∈ S_{n-1}`. The signed coefficient sum of a layer `a`
splits into the terms whose tuples avoid both fixed coordinates and the terms whose matching
contains the pair `r ↦ v`. The first part is the representation of the array
`coefficientAvoidance a R V` on the unused coordinates, which keeps its degree and need not be
normalized; the second is `(1+k)` times the representation of the restriction
`coefficientRestriction a R V` (`coefficientRepresentation_singleton_restriction`).

Summing over the layers of a layered normalized representation gives the restriction of `F`
itself (`layered_singleton_restriction_eq`), and hence the conditional second moment
`permCondSq F R V` as the mean of the square of this signed sum
(`layered_singleton_condSq_eq`). This is the singleton case of the conditional subset
decomposition in §6 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric
group*.
-/
namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

/-- The coefficients of `a` whose source and target tuples avoid the images of `R` and `V`,
indexed by tuples on the `n - s` unused coordinates. -/
def coefficientAvoidance {s k n : ℕ} (a : CoefficientArray k n)
    (R V : OrderedTuple s n) : CoefficientArray k (n-s) :=
  fun I J => a (coefficientRestrictionTailEquiv R I).val
    (coefficientRestrictionTailEquiv V J).val

/-- For tuples `I, J` on the unused coordinates, the matching indicator of their images at
`prefixExtendPermutation R V ρ` is the matching indicator of `I, J` at `ρ`. -/
theorem permMonomial_avoiding_prefix_complement {s k n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple k (n-s))
    (ρ : Equiv.Perm (Fin (n-s))) :
    permMonomial (coefficientRestrictionTailEquiv R I).val
      (coefficientRestrictionTailEquiv V J).val (prefixExtendPermutation R V ρ) =
        permMonomial I J ρ := by
  classical
  have heq :
      (∀ r, prefixExtendPermutation R V ρ
        ((coefficientRestrictionTailEquiv R I).val.val r) =
          (coefficientRestrictionTailEquiv V J).val.val r) ↔
        (∀ r, ρ (I.val r)=J.val r) := by
    constructor
    · intro h r
      have hh := h r
      change prefixExtendPermutation R V ρ
        (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val r)) =
          orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val r) at hh
      rw [prefixExtendPermutation_complement] at hh
      exact (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective hh
    · intro h r
      change prefixExtendPermutation R V ρ
        (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val r)) =
          orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val r)
      rw [prefixExtendPermutation_complement,h r]
  simp only [permMonomial,heq]

/-- The representation of `coefficientAvoidance a R V` at `ρ` is the sum of
`a_{S,T}·x_{S→T}(π)`, `π = prefixExtendPermutation R V ρ`, over the tuples `S` avoiding `R` and
`T` avoiding `V`. -/
theorem coefficientAvoidance_representation_eq {s k n : ℕ}
    (a : CoefficientArray k n) (R V : OrderedTuple s n)
    (ρ : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation (coefficientAvoidance a R V) ρ =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j) then
          a S T * permMonomial S T (prefixExtendPermutation R V ρ) else 0 := by
  classical
  have hsub (P : OrderedTuple s n) (f : OrderedTuple k n → ℝ) :
      (∑ U : {U : OrderedTuple k n // ∀ i j, P.val i≠U.val j}, f U.val) =
        ∑ U : OrderedTuple k n, if ∀ i j, P.val i≠U.val j then f U else 0 := by
    rw [← sum_filter]
    exact (sum_subtype (p := fun U : OrderedTuple k n => ∀ i j, P.val i≠U.val j)
      (univ.filter (fun U : OrderedTuple k n => ∀ i j, P.val i≠U.val j))
      (by intro U; simp) f).symm
  have hsum :
      coefficientRepresentation (coefficientAvoidance a R V) ρ =
        ∑ S : {S : OrderedTuple k n // ∀ i j, R.val i≠S.val j},
          ∑ T : {T : OrderedTuple k n // ∀ i j, V.val i≠T.val j},
            a S.val T.val * permMonomial S.val T.val (prefixExtendPermutation R V ρ) := by
    unfold coefficientRepresentation
    apply Fintype.sum_equiv (coefficientRestrictionTailEquiv R)
    intro I
    apply Fintype.sum_equiv (coefficientRestrictionTailEquiv V)
    intro J
    rw [permMonomial_avoiding_prefix_complement]
    rfl
  refine hsum.trans ((hsub R (fun S =>
    ∑ T : {T : OrderedTuple k n // ∀ i j, V.val i≠T.val j},
      a S T.val * permMonomial S T.val (prefixExtendPermutation R V ρ))).trans ?_)
  apply sum_congr rfl
  intro S hS
  by_cases h : ∀ i j, R.val i≠S.val j
  · refine (ite_eq_left h).trans ((hsub V
      (fun T => a S T * permMonomial S T (prefixExtendPermutation R V ρ))).trans ?_)
    apply sum_congr rfl
    intro T hT
    by_cases ht : ∀ i j, V.val i≠T.val j
    · rw [ite_eq_left ht,ite_eq_left ⟨h,ht⟩]
    · rw [ite_eq_right ht,ite_eq_right (fun hh => ht hh.2)]
  · refine (ite_eq_right h).trans ?_
    symm
    apply sum_eq_zero
    intro T hT
    exact ite_eq_right (fun hh => h hh.1)

/-- At a permutation mapping `R` to `V`, a matching `S → T` with nonzero indicator either
avoids both fixed coordinates or contains the pair `(R, V)`. -/
theorem singleton_prefix_monomial_split {k n : ℕ}
    (R V : OrderedTuple 1 n) (S T : OrderedTuple k n)
    (ρ : Equiv.Perm (Fin (n-1))) :
    permMonomial S T (prefixExtendPermutation R V ρ) =
      (if (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j) then
        permMonomial S T (prefixExtendPermutation R V ρ) else 0) +
      (if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        permMonomial S T (prefixExtendPermutation R V ρ) else 0) := by
  classical
  let π := prefixExtendPermutation R V ρ
  have hpre : orderedTuplePairSupport R V =
      {pairCoordinate (R.val 0) (V.val 0)} := by
    ext q
    simp [orderedTuplePairSupport]
  have hcontains :
      orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T ↔
        ∃ j : Fin k, S.val j=R.val 0 ∧ T.val j=V.val 0 := by
    rw [hpre,singleton_subset_iff]
    simp only [orderedTuplePairSupport,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      have hh := (finProdFinEquiv (m := n) (n := n)).injective hj
      exact ⟨j,congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    · rintro ⟨j,hS,hT⟩
      exact ⟨j,by rw [hS,hT]⟩
  by_cases hπ : ∀ j, π (S.val j)=T.val j
  · have hiff :
        ((∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j)) ↔
          ¬orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T := by
      constructor
      · rintro ⟨hS,hT⟩ h
        obtain ⟨j,hjS,hjT⟩ := hcontains.mp h
        exact hS 0 j hjS.symm
      · intro h
        constructor
        · intro i j hij
          have hi : i=0 := Subsingleton.elim _ _
          subst i
          apply h
          apply hcontains.mpr
          refine ⟨j,hij.symm,?_⟩
          exact (hπ j).symm.trans (by
            rw [← hij]
            exact prefixExtendPermutation_prefix R V ρ 0)
        · intro i j hij
          have hi : i=0 := Subsingleton.elim _ _
          subst i
          apply h
          apply hcontains.mpr
          refine ⟨j,?_,hij.symm⟩
          apply π.injective
          exact (hπ j).trans (hij.symm.trans (prefixExtendPermutation_prefix R V ρ 0).symm)
    by_cases hc : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T
    · have hn := hiff.not.mpr (not_not.mpr hc)
      rw [ite_eq_right hn,ite_eq_left hc,zero_add]
    · have hf := hiff.mpr hc
      rw [ite_eq_left hf,ite_eq_right hc,add_zero]
  · have hz : permMonomial S T (prefixExtendPermutation R V ρ)=0 := by
      exact ite_eq_right hπ
    rw [hz]
    simp only [ite_self,add_zero]


/-- For coordinate-symmetric `a` of degree `1+k`, the representation of `a` at
`prefixExtendPermutation R V ρ` is the representation of `coefficientAvoidance a R V` at `ρ` plus
`(1+k)` times the representation of `coefficientRestriction a R V` at `ρ`. -/
theorem coefficientRepresentation_singleton_restriction {k n : ℕ}
    (a : CoefficientArray (1+k) n) (ha : IsCoordinateSymmetric a)
    (R V : OrderedTuple 1 n) (ρ : Equiv.Perm (Fin (n-1))) :
    coefficientRepresentation a (prefixExtendPermutation R V ρ) =
      coefficientRepresentation (coefficientAvoidance a R V) ρ +
        ((1+k : ℕ) : ℝ) * coefficientRepresentation (coefficientRestriction a R V) ρ := by
  classical
  have hsplit :
      coefficientRepresentation a (prefixExtendPermutation R V ρ) =
        (∑ S : OrderedTuple (1+k) n, ∑ T : OrderedTuple (1+k) n,
          if (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j) then
            a S T * permMonomial S T (prefixExtendPermutation R V ρ) else 0) +
        (∑ S : OrderedTuple (1+k) n, ∑ T : OrderedTuple (1+k) n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
            a S T * permMonomial S T (prefixExtendPermutation R V ρ) else 0) := by
    unfold coefficientRepresentation
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S hS
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T hT
    calc
      _ = a S T *
          ((if (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j) then
            permMonomial S T (prefixExtendPermutation R V ρ) else 0) +
          (if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
            permMonomial S T (prefixExtendPermutation R V ρ) else 0)) :=
        congrArg (a S T * ·) (singleton_prefix_monomial_split R V S T ρ)
      _ = _ := by simp only [mul_add,mul_ite,mul_zero]
  rw [hsplit,← coefficientAvoidance_representation_eq,
    prefix_containing_representation_eq a ha R V ρ]
  simp only [Nat.descFactorial_one]

/-- In degree zero only the avoidance term occurs. -/
theorem coefficientRepresentation_zero_singleton_restriction {n : ℕ}
    (a : CoefficientArray 0 n) (R V : OrderedTuple 1 n)
    (ρ : Equiv.Perm (Fin (n-1))) :
    coefficientRepresentation a (prefixExtendPermutation R V ρ) =
      coefficientRepresentation (coefficientAvoidance a R V) ρ := by
  rw [coefficientAvoidance_representation_eq]
  unfold coefficientRepresentation
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  symm
  apply ite_eq_left
  constructor <;> intro i j <;> exact Fin.elim0 j



/-- For a layered normalized representation of `F` of degree `d`,
`F(prefixExtendPermutation R V ρ)` equals the sum of the avoidance representations of all layers
plus `∑_k (1+k)·` the representation of the restriction of layer `1+k`. -/
theorem layered_singleton_restriction_eq {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (R V : OrderedTuple 1 n) (ρ : Equiv.Perm (Fin (n-1))) :
    F (prefixExtendPermutation R V ρ) =
      (∑ k ∈ range (d+1), coefficientRepresentation (coefficientAvoidance (a k) R V) ρ) +
        ∑ k ∈ range d, ((1+k : ℕ) : ℝ) *
          coefficientRepresentation (coefficientRestriction (a (1+k)) R V) ρ := by
  classical
  let g : ℕ → ℝ := fun k => coefficientRepresentation (a k) (prefixExtendPermutation R V ρ)
  let h : ℕ → ℝ := fun k => coefficientRepresentation (coefficientAvoidance (a k) R V) ρ
  let b : ℕ → ℝ := fun k => ((1+k : ℕ) : ℝ) *
    coefficientRepresentation (coefficientRestriction (a (1+k)) R V) ρ
  have hpoint := congrFun hrep.2 (prefixExtendPermutation R V ρ)
  simp only [Finset.sum_apply] at hpoint
  change F (prefixExtendPermutation R V ρ) = ∑ k ∈ range (d+1), g k at hpoint
  rw [sum_range_succ'] at hpoint
  have hsplit (k : ℕ) : g (k+1)=h (k+1)+b k := by
    have hsym : IsCoordinateSymmetric (a (1+k)) := by
      have hnorm := hrep.1 (1+k)
      rw [Nat.add_comm 1 k] at hnorm ⊢
      exact hnorm.coordinateSymmetric
    rw [Nat.add_comm k 1]
    exact coefficientRepresentation_singleton_restriction (a (1+k)) hsym R V ρ
  have hzero : g 0=h 0 := coefficientRepresentation_zero_singleton_restriction (a 0) R V ρ
  change F (prefixExtendPermutation R V ρ) = (∑ k ∈ range (d+1), h k) + ∑ k ∈ range d, b k
  rw [hpoint,hzero]
  simp_rw [hsplit]
  rw [sum_add_distrib,sum_range_succ']
  ring

/-- The conditional second moment `permCondSq F R V` is the mean over `ρ ∈ S_{n-1}` of the
square of the signed sum in `layered_singleton_restriction_eq`. -/
theorem layered_singleton_condSq_eq {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple 1 n) :
    permCondSq F R V =
      (∑ ρ : Equiv.Perm (Fin (n-1)),
        ((∑ k ∈ range (d+1), coefficientRepresentation (coefficientAvoidance (a k) R V) ρ) +
          ∑ k ∈ range d, ((1+k : ℕ) : ℝ) *
            coefficientRepresentation (coefficientRestriction (a (1+k)) R V) ρ)^2) /
        (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) := by
  rw [permCondSq_eq_prefix_complement_mean]
  congr 1
  apply sum_congr rfl
  intro ρ hρ
  rw [layered_singleton_restriction_eq F a hrep R V ρ]

open AnalyticContraction

/-- The raw coefficients of `coefficientAvoidance a R V` are the raw coefficients of `a` at the
images of the tuples in the unused coordinates, including at colliding tuples. -/
theorem rawCoefficient_coefficientAvoidance {s k n : ℕ}
    (a : CoefficientArray k n) (R V : OrderedTuple s n)
    (P Q : Fin k → Fin (n-s)) :
    rawCoefficient (coefficientAvoidance a R V) P Q =
      rawCoefficient a (fun r => ((orderedTupleComplementEquiv R) (P r)).val)
        (fun r => ((orderedTupleComplementEquiv V) (Q r)).val) := by
  have hinj (A : OrderedTuple s n) (U : Fin k → Fin (n-s)) :
      Function.Injective (fun r => ((orderedTupleComplementEquiv A) (U r)).val) ↔
        Function.Injective U := by
    constructor
    · intro h i j hij
      exact h (congrArg (fun x => ((orderedTupleComplementEquiv A) x).val) hij)
    · intro h i j hij
      apply h
      apply (orderedTupleComplementEquiv A).injective
      exact Subtype.ext hij
  by_cases hP : Function.Injective P <;> by_cases hQ : Function.Injective Q
  · simp only [rawCoefficient,dite_eq_left hP,dite_eq_left hQ,
      dite_eq_left ((hinj R P).mpr hP),dite_eq_left ((hinj V Q).mpr hQ)]
    rfl
  · simp only [rawCoefficient,dite_eq_left hP,dite_eq_right hQ,
      dite_eq_left ((hinj R P).mpr hP),
      dite_eq_right (fun h => hQ ((hinj V Q).mp h))]
  · simp only [rawCoefficient,dite_eq_right hP,
      dite_eq_right (fun h => hP ((hinj R P).mp h))]
  · simp only [rawCoefficient,dite_eq_right hP,
      dite_eq_right (fun h => hP ((hinj R P).mp h))]

/-- If `∑_i f(i) = 0`, the sum of `f` over the coordinates other than `R 0` is `-f(R 0)`. -/
theorem sum_complement_singleton_eq_neg {n : ℕ}
    (R : OrderedTuple 1 n) (f : Fin n → ℝ) (hf : ∑ i, f i=0) :
    (∑ i : Fin (n-1), f ((orderedTupleComplementEquiv R) i).val) = -f (R.val 0) := by
  classical
  have hpre : univ.image R.val={R.val 0} := by ext i; simp
  have hsub :
      (∑ i : Fin (n-1), f ((orderedTupleComplementEquiv R) i).val) =
        ∑ i : Fin n, if i∉univ.image R.val then f i else 0 := by
    calc
      _ = ∑ i : {i : Fin n // i∉univ.image R.val}, f i.val :=
        (orderedTupleComplementEquiv R).sum_comp (fun i => f i.val)
      _ = ∑ i∈univ.filter (fun i => i∉univ.image R.val), f i :=
        (sum_subtype (p := fun i : Fin n => i∉univ.image R.val)
          (univ.filter (fun i => i∉univ.image R.val)) (by intro i; simp) f).symm
      _ = _ := sum_filter _ _
  rw [hsub,hpre]
  have hs := sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (fun i => i=R.val 0) f
  simp only [sum_filter] at hs
  have heq : (∑ i : Fin n, if i=R.val 0 then f i else 0)=f (R.val 0) := by simp
  rw [heq,hf] at hs
  simpa only [mem_singleton] using (eq_neg_of_add_eq_zero_right hs)

/-- For normalized `a`, summing the raw coefficient over the values of coordinate `r` of the
source outside `R 0` and of coordinate `t` of the target outside `V 0` gives the raw coefficient
with those coordinates set to `R 0` and `V 0` (the two sign changes cancel). -/
theorem normalized_raw_update_complements {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a)
    (r t : Fin d) (S T : Fin d → Fin n) (R V : OrderedTuple 1 n) :
    (∑ i : Fin (n-1), ∑ j : Fin (n-1),
      rawCoefficient a
        (Function.update S r ((orderedTupleComplementEquiv R) i).val)
        (Function.update T t ((orderedTupleComplementEquiv V) j).val)) =
      rawCoefficient a (Function.update S r (R.val 0)) (Function.update T t (V.val 0)) := by
  classical
  have hrow (W : Fin d → Fin n) :
      ∑ i : Fin n, rawCoefficient a (Function.update S r i) W=0 := by
    cases d with
    | zero => exact Fin.elim0 r
    | succ k => exact sum_rawCoefficient_source_update a ha.source r S W
  have hcol (U : Fin d → Fin n) :
      ∑ j : Fin n, rawCoefficient a U (Function.update T t j)=0 := by
    cases d with
    | zero => exact Fin.elim0 t
    | succ k => exact sum_rawCoefficient_target_update a ha.target t U T
  rw [sum_comm]
  simp_rw [sum_complement_singleton_eq_neg R _ (hrow _)]
  rw [sum_neg_distrib,sum_complement_singleton_eq_neg V _ (hcol _),neg_neg]

/-- For normalized `a`, summing the raw coefficients of `coefficientAvoidance a R V` over both
head coordinates gives the raw coefficient of `coefficientRestriction a R V`. -/
theorem coefficientAvoidance_double_head_sum {k n : ℕ}
    (a : CoefficientArray (1+k) n) (ha : IsNormalizedArray (1+k) a)
    (R V : OrderedTuple 1 n) (P Q : Fin k → Fin (n-1)) :
    (∑ i : Fin (n-1), ∑ j : Fin (n-1),
      rawCoefficient (coefficientAvoidance a R V)
        (Fin.append (fun _ : Fin 1 => i) P)
        (Fin.append (fun _ : Fin 1 => j) Q)) =
      rawCoefficient (coefficientRestriction a R V) P Q := by
  classical
  let U : Fin k → Fin n := fun q => ((orderedTupleComplementEquiv R) (P q)).val
  let W : Fin k → Fin n := fun q => ((orderedTupleComplementEquiv V) (Q q)).val
  have hmap (A : OrderedTuple 1 n) (Z : Fin k → Fin (n-1)) (i : Fin (n-1)) :
      (fun q => ((orderedTupleComplementEquiv A)
        ((Fin.append (fun _ : Fin 1 => i) Z) q)).val) =
      Fin.append (fun _ : Fin 1 => ((orderedTupleComplementEquiv A) i).val)
        (fun q => ((orderedTupleComplementEquiv A) (Z q)).val) := by
    funext q
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
      simp only [Fin.append_left,Fin.append_right]
  have hupdate (Z : Fin 1 → Fin n) (B : Fin k → Fin n) (i : Fin n) :
      Function.update (Fin.append Z B) (Fin.castAdd k (0 : Fin 1)) i =
        Fin.append (fun _ : Fin 1 => i) B := by
    funext q
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · have hq : q=0 := Subsingleton.elim _ _
      subst q
      simp only [Function.update_self,Fin.append_left]
    · have hne : Fin.natAdd 1 q≠Fin.castAdd k (0 : Fin 1) := by
        intro hh
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_zero] at hv
        omega
      simp only [Function.update_of_ne hne,Fin.append_right]
  have hconst (A : OrderedTuple 1 n) :
      (fun _ : Fin 1 => A.val 0)=A.val := by
    funext q
    have hq : q=0 := Subsingleton.elim _ _
    subst q
    rfl
  have h := normalized_raw_update_complements a ha (Fin.castAdd k (0 : Fin 1))
    (Fin.castAdd k (0 : Fin 1)) (Fin.append R.val U) (Fin.append V.val W) R V
  simp_rw [hupdate,hconst] at h
  rw [rawCoefficient_coefficientRestriction]
  simp_rw [rawCoefficient_coefficientAvoidance,hmap]
  exact h


end
end Slice.SymmetricGroup
