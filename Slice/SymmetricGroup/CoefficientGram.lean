import ForMathlib.Algebra.BigOperators.FiniteSums
import Slice.SymmetricGroup.CoefficientRestriction
import Slice.SymmetricGroup.RestrictionAmplification

/-!
# Extreme overlap contributions to the coefficient Gram form

For a coefficient array `a` of degree `d` on `S_n`, the second moment
`∑_π (∑_{S,T} a_{S,T} x_{S→T}(π))²` is expanded as a sum over pairs of partial matchings
(`coefficient_secondMoment_expansion`). Two extreme cases are computed exactly:

* identical matchings contribute `d!·(n-d)!·∑_{S,T} a_{S,T}²` (`diagonal_permutation_gram_eq`);
* for normalized `a`, matchings with disjoint sources contribute
  `(n-2d)!·∑_{A,B} â(A,B)²`, where `â(A,B)` is the sum of the coefficients with source image `A`
  and target image `B` (`disjoint_permutation_gram_eq_support_sq`), which is nonnegative.

For `0 < d` the second moment is the sum of these two terms and the remaining signed overlap sum
(`coefficient_secondMoment_eq_extremes_add_remainder`). These are the two extreme cases of the
Parseval-type calculation of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the
symmetric group*, §6.2, with the overlap multiplicities computed here.
-/
namespace Slice.SymmetricGroup
open AnalyticContraction
open Finset
open scoped BigOperators
noncomputable section
/-- For normalized `a` and predicates `p`, `q` on `Fin n`, the sum of `rawCoefficient a S T` over
all maps `S : Fin d → {i // ¬p i}` and `T : Fin d → {i // ¬q i}` equals the same sum over maps
into `{i // p i}` and `{i // q i}`; non-injective maps contribute zero. The source and target
complement exchanges have the same sign `(-1)^d`, which cancels. -/
theorem rawCoefficient_rect_compl {d n : ℕ} (a : CoefficientArray d n)
    (ha : IsNormalizedArray d a) (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ S : Fin d → {i : Fin n // ¬p i}, ∑ T : Fin d → {i : Fin n // ¬q i},
      rawCoefficient a (fun r => (S r).val) (fun r => (T r).val)) =
    ∑ S : Fin d → {i : Fin n // p i}, ∑ T : Fin d → {i : Fin n // q i},
      rawCoefficient a (fun r => (S r).val) (fun r => (T r).val) := by
  classical
  have hs (T : Fin d → Fin n) :
      (∑ S : Fin d → {i : Fin n // ¬p i}, rawCoefficient a (fun r => (S r).val) T) =
      (-1 : ℝ)^d * ∑ S : Fin d → {i : Fin n // p i}, rawCoefficient a (fun r => (S r).val) T := by
    apply ForMathlib.sum_tuple_compl p d (fun S => rawCoefficient a S T)
    intro r S
    cases d with
    | zero => exact Fin.elim0 r
    | succ k => exact sum_rawCoefficient_source_update a ha.source r S T
  have ht (S : Fin d → Fin n) :
      (∑ T : Fin d → {i : Fin n // ¬q i}, rawCoefficient a S (fun r => (T r).val)) =
      (-1 : ℝ)^d * ∑ T : Fin d → {i : Fin n // q i}, rawCoefficient a S (fun r => (T r).val) := by
    apply ForMathlib.sum_tuple_compl q d (fun T => rawCoefficient a S T)
    intro r T
    cases d with
    | zero => exact Fin.elim0 r
    | succ k => exact sum_rawCoefficient_target_update a ha.target r S T
  rw [sum_comm]
  simp_rw [hs]
  rw [← mul_sum, sum_comm]
  simp_rw [ht]
  rw [← mul_sum, ← mul_assoc, ← mul_pow]
  norm_num

/-- If `f` vanishes on non-injective tuples, its sum over the injective tuples with values in
`p` equals its sum over all functions `Fin d → {i // p i}`. -/
theorem sum_injective_tuple_subtype {d n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : (Fin d → Fin n) → ℝ)
    (hf : ∀ S, ¬Function.Injective S → f S = 0) :
    (∑ S : {S : OrderedTuple d n // ∀ i, p (S.val i)}, f S.val.val) =
      ∑ S : Fin d → {i : Fin n // p i}, f (fun r => (S r).val) := by
  classical
  let e : {S : OrderedTuple d n // ∀ i, p (S.val i)} → (Fin d → {i : Fin n // p i}) :=
    fun S r => ⟨S.val.val r, S.property r⟩
  have he : Function.Injective e := by
    intro S T h
    apply Subtype.ext
    apply Subtype.ext
    funext r
    exact congrArg (fun U => (U r).val) h
  apply Fintype.sum_of_injective e he
  · intro S hS
    apply hf
    intro hinj
    apply hS
    refine ⟨⟨⟨fun r => (S r).val, hinj⟩,fun r => (S r).property⟩, ?_⟩
    funext r
    apply Subtype.ext
    rfl
  · intro S
    rfl

/-- For normalized `a`, the sum of `a_{S,T}` over injective tuples `S` avoiding `p` and `T`
avoiding `q` equals the sum over `S` inside `p` and `T` inside `q`. -/
theorem normalized_outside_pair_sum_eq_inside {d n : ℕ} (a : CoefficientArray d n)
    (ha : IsNormalizedArray d a) (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ S : {S : OrderedTuple d n // ∀ i, ¬p (S.val i)},
      ∑ T : {T : OrderedTuple d n // ∀ i, ¬q (T.val i)}, a S.val T.val) =
    ∑ S : {S : OrderedTuple d n // ∀ i, p (S.val i)},
      ∑ T : {T : OrderedTuple d n // ∀ i, q (T.val i)}, a S.val T.val := by
  classical
  have hsum (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] :
      (∑ S : {S : OrderedTuple d n // ∀ i, p (S.val i)},
        ∑ T : {T : OrderedTuple d n // ∀ i, q (T.val i)}, a S.val T.val) =
      ∑ S : Fin d → {i : Fin n // p i}, ∑ T : Fin d → {i : Fin n // q i},
        rawCoefficient a (fun r => (S r).val) (fun r => (T r).val) := by
    have ht (S : OrderedTuple d n) :
        (∑ T : {T : OrderedTuple d n // ∀ i, q (T.val i)}, a S T.val) =
          ∑ T : Fin d → {i : Fin n // q i}, rawCoefficient a S.val (fun r => (T r).val) := by
      calc
        _ = ∑ T : {T : OrderedTuple d n // ∀ i, q (T.val i)}, rawCoefficient a S.val T.val.val := by
          apply sum_congr rfl
          intro T hT
          simp only [rawCoefficient,dite_eq_left S.property,dite_eq_left T.val.property]
          rfl
        _ = _ := sum_injective_tuple_subtype q (fun T => rawCoefficient a S.val T)
          (by intro T hT; simp [rawCoefficient,hT])
    simp_rw [ht]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro T hT
    exact sum_injective_tuple_subtype p (fun S => rawCoefficient a S (fun r => (T r).val))
      (by intro S hS; simp [rawCoefficient,hS])
  exact (hsum (fun i => ¬p i) (fun i => ¬q i)).trans
    ((rawCoefficient_rect_compl a ha p q).trans (hsum p q).symm)


/-- An injective tuple contained in another tuple of the same length has the same image. -/
theorem orderedTuple_image_eq_iff {d n : ℕ} (U S : OrderedTuple d n) :
    (∀ i, U.val i ∈ univ.image S.val) ↔ univ.image U.val = univ.image S.val := by
  classical
  constructor
  · intro h
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => h i))
    simp only [card_image_of_injective _ S.property,card_image_of_injective _ U.property]
    exact le_refl _
  · intro h i
    rw [← h]
    exact mem_image.mpr ⟨i,mem_univ i,rfl⟩


/-- For normalized `a`, `∑_{S,T} a_{S,T} ∑ a_{U,V}`, with `U` and `V` ranging over the tuples
avoiding the images of `S` and `T`, equals `∑_{A,B} â(A,B)²`. -/
theorem normalized_disjoint_pair_sum_eq_support_sq {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      a S T *
        ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
          ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val) =
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        if univ.image S.val=A ∧ univ.image T.val=B then a S T else 0)^2 := by
  classical
  have hin (S T : OrderedTuple d n) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image S.val},
        ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∈ univ.image T.val}, a U.val V.val) =
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if univ.image U.val=univ.image S.val ∧ univ.image V.val=univ.image T.val then a U V else 0 := by
    have hsub (R : OrderedTuple d n) (f : OrderedTuple d n → ℝ) :
        (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image R.val}, f U.val) =
        ∑ U : OrderedTuple d n, if univ.image U.val=univ.image R.val then f U else 0 := by
      have h :
          (∑ U ∈ univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image R.val), f U) =
          ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∈ univ.image R.val}, f U.val :=
        sum_subtype (p := fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image R.val)
          (univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∈ univ.image R.val))
          (by intro U; simp) f
      rw [sum_filter] at h
      simp_rw [orderedTuple_image_eq_iff] at h
      exact h.symm
    calc
      _ = ∑ U : OrderedTuple d n, if univ.image U.val=univ.image S.val then
          ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∈ univ.image T.val}, a U V.val else 0 :=
        hsub S (fun U => ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∈ univ.image T.val}, a U V.val)
      _ = _ := by
        apply sum_congr rfl
        intro U hU
        by_cases h : univ.image U.val=univ.image S.val
        · simp only [h,ite_true,true_and]
          exact hsub T (fun V => a U V)
        · simp [h]
  have hpoint (S T : OrderedTuple d n) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val) =
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if univ.image U.val=univ.image S.val ∧ univ.image V.val=univ.image T.val then a U V else 0 :=
    (normalized_outside_pair_sum_eq_inside a ha
      (fun i => i∈univ.image S.val) (fun i => i∈univ.image T.val)).trans (hin S T)
  simp_rw [hpoint]
  have h := ForMathlib.sum_mul_fiber_sum_eq_sum_sq
    (fun ST : OrderedTuple d n × OrderedTuple d n => (univ.image ST.1.val,univ.image ST.2.val))
    (fun ST => a ST.1 ST.2)
  simp only [Fintype.sum_prod_type, Prod.mk.injEq] at h
  exact h

/-- For normalized `a`, the sum in `normalized_disjoint_pair_sum_eq_support_sq` is nonnegative. -/
theorem normalized_disjoint_pair_sum_nonneg {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    0 ≤ ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      a S T *
        ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
          ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val := by
  rw [normalized_disjoint_pair_sum_eq_support_sq a ha]
  positivity


/-- An injective partial matching `S → T` of length `d` extends to exactly `(n-d)!`
permutations. -/
theorem sum_permMonomial_eq_factorial {d n : ℕ} (S T : OrderedTuple d n) :
    (∑ π : Equiv.Perm (Fin n), permMonomial S T π) = (Nat.factorial (n-d) : ℝ) := by
  classical
  unfold permMonomial
  rw [sum_boole, ← Fintype.card_subtype, card_permConstraintFiber]

/-- For disjoint source tuples and disjoint target tuples, the product of the two matching
indicators is the indicator of the appended matching. -/
theorem permMonomial_append_mul {s t n : ℕ}
    (S T : OrderedTuple s n) (U V : OrderedTuple t n)
    (hSU : ∀ i j, S.val i ≠ U.val j) (hTV : ∀ i j, T.val i ≠ V.val j)
    (π : Equiv.Perm (Fin n)) :
    permMonomial S T π * permMonomial U V π =
      permMonomial (orderedTupleAppend S U hSU) (orderedTupleAppend T V hTV) π := by
  classical
  have heq :
      (∀ r, π ((orderedTupleAppend S U hSU).val r) =
        (orderedTupleAppend T V hTV).val r) ↔
        (∀ r, π (S.val r)=T.val r) ∧ (∀ r, π (U.val r)=V.val r) := by
    constructor
    · intro h
      constructor
      · intro r
        simpa only [orderedTupleAppend,Fin.append_left] using h (Fin.castAdd t r)
      · intro r
        simpa only [orderedTupleAppend,Fin.append_right] using h (Fin.natAdd s r)
    · rintro ⟨hS,hU⟩ r
      refine Fin.addCases ?_ ?_ r
      · intro i
        simpa only [orderedTupleAppend,Fin.append_left] using hS i
      · intro i
        simpa only [orderedTupleAppend,Fin.append_right] using hU i
  simp only [permMonomial,heq]
  split_ifs <;> simp_all

/-- Matchings of lengths `s` and `t` with disjoint sources and disjoint targets have exactly
`(n-(s+t))!` common extensions to permutations. -/
theorem sum_disjoint_permMonomial_mul {s t n : ℕ} (S T : OrderedTuple s n) (U V : OrderedTuple t n)
    (hSU : ∀ i, U.val i ∉ univ.image S.val) (hTV : ∀ i, V.val i ∉ univ.image T.val) :
    (∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π) =
      (Nat.factorial (n-(s+t)) : ℝ) := by
  have hS : ∀ i j, S.val i≠U.val j :=
    fun i j h => hSU j (mem_image.mpr ⟨i,mem_univ i,h⟩)
  have hT : ∀ i j, T.val i≠V.val j :=
    fun i j h => hTV j (mem_image.mpr ⟨i,mem_univ i,h⟩)
  simp_rw [permMonomial_append_mul S T U V hS hT]
  exact sum_permMonomial_eq_factorial _ _

/-- If the source tuple `U` avoids the image of `S`, then
`∑_V a_{U,V} ∑_π x_{S→T}(π) x_{U→V}(π) = (n-(s+t))! · ∑_{V avoiding T} a_{U,V}`: target tuples
meeting the image of `T` contribute nothing. -/
theorem sum_disjoint_target_gram {s t n : ℕ} (a : CoefficientArray t n)
    (S T : OrderedTuple s n) (U : OrderedTuple t n) (hSU : ∀ i, U.val i ∉ univ.image S.val) :
    (∑ V : OrderedTuple t n, a U V *
      ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π) =
    (Nat.factorial (n-(s+t)) : ℝ) *
      ∑ V : {V : OrderedTuple t n // ∀ i, V.val i ∉ univ.image T.val}, a U V.val := by
  classical
  have hout :
      (∑ V : {V : OrderedTuple t n // ∀ i, V.val i ∉ univ.image T.val},
        a U V.val * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V.val π) =
      ∑ V : OrderedTuple t n, a U V *
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π := by
    apply Fintype.sum_of_injective (fun V => V.val) Subtype.val_injective
    · intro V hV
      have hbad : ¬(∀ i, V.val i ∉ univ.image T.val) := by
        intro h
        exact hV ⟨⟨V,h⟩,rfl⟩
      push Not at hbad
      obtain ⟨i,hi⟩ := hbad
      obtain ⟨j,hj,hji⟩ := mem_image.mp hi
      have hz (π : Equiv.Perm (Fin n)) :
          permMonomial S T π * permMonomial U V π = 0 := by
        by_cases hS : ∀ r, π (S.val r)=T.val r
        · by_cases hU : ∀ r, π (U.val r)=V.val r
          · have hh : S.val j=U.val i := π.injective ((hS j).trans (hji.trans (hU i).symm))
            exact False.elim (hSU i (mem_image.mpr ⟨j,mem_univ j,hh⟩))
          · simp [permMonomial,hU]
        · simp [permMonomial,hS]
      simp only [hz,sum_const_zero,mul_zero]
    · intro V
      rfl
  rw [← hout]
  calc
    _ = ∑ V : {V : OrderedTuple t n // ∀ i, V.val i ∉ univ.image T.val},
        a U V.val * (Nat.factorial (n-(s+t)) : ℝ) := by
      apply sum_congr rfl
      intro V hV
      rw [sum_disjoint_permMonomial_mul S T U V.val hSU V.property]
    _ = _ := by rw [← sum_mul,mul_comm]

/-- For normalized `a`, the contribution of the pairs of matchings with disjoint sources is
`(n-2d)! · ∑_{A,B} â(A,B)²`. -/
theorem disjoint_permutation_gram_eq_support_sq {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, a U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π) =
    (Nat.factorial (n-(d+d)) : ℝ) *
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          if univ.image S.val=A ∧ univ.image T.val=B then a S T else 0)^2 := by
  classical
  have hpoint (S T : OrderedTuple d n) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, a U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π) =
      (Nat.factorial (n-(d+d)) : ℝ) *
        ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
          ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro U hU
    exact sum_disjoint_target_gram a S T U.val U.property
  calc
    _ = ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        (Nat.factorial (n-(d+d)) : ℝ) *
          (a S T * ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
            ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val) := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro T hT
      rw [hpoint S T]
      ring
    _ = (Nat.factorial (n-(d+d)) : ℝ) *
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          a S T * ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
            ∑ V : {V : OrderedTuple d n // ∀ i, V.val i ∉ univ.image T.val}, a U.val V.val) := by
      simp only [mul_sum]
    _ = _ := congrArg (fun x : ℝ => (Nat.factorial (n-(d+d)) : ℝ)*x)
      (normalized_disjoint_pair_sum_eq_support_sq a ha)

/-- For normalized `a`, the contribution of the pairs of matchings with disjoint sources is
nonnegative. -/
theorem disjoint_permutation_gram_nonneg {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    0 ≤ ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, a U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π := by
  rw [disjoint_permutation_gram_eq_support_sq a ha]
  positivity


/-- For coordinate-symmetric `a`, pairs of matchings with the same pair support contribute
exactly `d!·(n-d)!·∑_{S,T} a_{S,T}²`. -/
theorem diagonal_permutation_gram_eq {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsCoordinateSymmetric a) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if orderedTuplePairSupport U V=orderedTuplePairSupport S T then
          a U V * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π
        else 0) =
    (Nat.factorial d : ℝ) * (Nat.factorial (n-d) : ℝ) *
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2 := by
  classical
  have hmono (S T U V : OrderedTuple d n)
      (h : orderedTuplePairSupport U V=orderedTuplePairSupport S T) :
      (∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π) =
        (Nat.factorial (n-d) : ℝ) := by
    have heq (π : Equiv.Perm (Fin n)) : permMonomial U V π=permMonomial S T π :=
      coordinateSymmetric_of_pairSupport_eq (a := fun R W => permMonomial R W π)
        (fun σ R W => congrFun (permMonomial_reindex σ R W) π) U V S T h
    simp_rw [heq]
    have hsquare (π : Equiv.Perm (Fin n)) :
        permMonomial S T π * permMonomial S T π = permMonomial S T π := by
      unfold permMonomial
      split_ifs <;> norm_num
    simp_rw [hsquare]
    exact sum_permMonomial_eq_factorial S T
  have hpoint (S T : OrderedTuple d n) :
      (∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if orderedTuplePairSupport U V=orderedTuplePairSupport S T then
          a U V * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π else 0) =
      (Nat.factorial (n-d) : ℝ) * ((Nat.factorial d : ℝ) * a S T) := by
    calc
      _ = (Nat.factorial (n-d) : ℝ) *
          ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
            if orderedTuplePairSupport U V=orderedTuplePairSupport S T then a U V else 0 := by
        conv_rhs =>
          rw [mul_sum]
          arg 2
          ext U
          rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        apply sum_congr rfl
        intro V hV
        by_cases h : orderedTuplePairSupport U V=orderedTuplePairSupport S T
        · rw [ite_eq_left h,ite_eq_left h,hmono S T U V h]
          ring
        · simp [h]
      _ = _ := by
        rw [← orderedTuplePairSupportFiber_sum_eq_nested,
          orderedTuplePairSupportFiber_sum_eq_card_mul ha S T _ rfl,
          orderedTuplePairSupportFiber_card_eq_factorial]
  calc
    _ = ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        ((Nat.factorial d : ℝ) * (Nat.factorial (n-d) : ℝ)) * a S T^2 := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro T hT
      rw [hpoint S T]
      ring
    _ = _ := by simp only [mul_sum]


/-- The second moment `∑_π F(π)²` of the represented function expands as
`∑_{S,T,U,V} a_{S,T}·a_{U,V}·∑_π x_{S→T}(π)·x_{U→V}(π)`. -/
theorem coefficient_secondMoment_expansion {d n : ℕ} (a : CoefficientArray d n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) =
    ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n, a U V *
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π := by
  classical
  have hp (π : Equiv.Perm (Fin n)) : coefficientRepresentation a π^2 =
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
        ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
          a U V * (permMonomial S T π * permMonomial U V π) := by
    unfold coefficientRepresentation
    rw [pow_two]
    simp only [sum_mul,mul_sum]
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T hT
    apply sum_congr rfl
    intro U hU
    apply sum_congr rfl
    intro V hV
    ring
  simp_rw [hp]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  rw [sum_comm]
  apply sum_congr rfl
  intro V hV
  rw [← mul_sum]


/-- For `0 < d`, if `(U, V)` and `(S, T)` have the same pair support then `U` meets the image
of `S`. -/
theorem not_disjoint_of_pairSupport_eq {d n : ℕ} (hd : 0<d)
    (S T U V : OrderedTuple d n)
    (h : orderedTuplePairSupport U V=orderedTuplePairSupport S T) :
    ¬(∀ i, U.val i ∉ univ.image S.val) := by
  classical
  intro hdisjoint
  let i : Fin d := ⟨0,hd⟩
  have hmem : pairCoordinate (U.val i) (V.val i) ∈ orderedTuplePairSupport S T := by
    rw [← h]
    exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
  obtain ⟨j,hj,hji⟩ := mem_image.mp hmem
  have hsource : S.val j=U.val i := congrArg Prod.fst
    ((finProdFinEquiv (m := n) (n := n)).injective hji)
  exact hdisjoint i (mem_image.mpr ⟨j,mem_univ j,hsource⟩)

/-- For `0 < d` and normalized `a`, the second moment is
`d!·(n-d)!·∑ a_{S,T}² + (n-2d)!·∑_{A,B} â(A,B)² + R`, where the remainder `R` is the signed sum
over the pairs of matchings with different pair supports whose sources meet. -/
theorem coefficient_secondMoment_eq_extremes_add_remainder {d n : ℕ} (hd : 0<d)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) =
    (Nat.factorial d : ℝ) * (Nat.factorial (n-d) : ℝ) *
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) +
    (Nat.factorial (n-(d+d)) : ℝ) *
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          if univ.image S.val=A ∧ univ.image T.val=B then a S T else 0)^2) +
    ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T *
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if orderedTuplePairSupport U V≠orderedTuplePairSupport S T ∧
            ¬(∀ i, U.val i ∉ univ.image S.val) then
          a U V * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π
        else 0 := by
  classical
  have hsym : IsCoordinateSymmetric a := by
    cases d with
    | zero => omega
    | succ k => exact ha.coordinateSymmetric
  have hsub (S T : OrderedTuple d n) (F : OrderedTuple d n → OrderedTuple d n → ℝ) :
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, F U.val V) =
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if (∀ i, U.val i ∉ univ.image S.val) then F U V else 0 := by
    have h :
        (∑ U ∈ univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∉ univ.image S.val),
          ∑ V : OrderedTuple d n, F U V) =
        ∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
          ∑ V : OrderedTuple d n, F U.val V :=
      sum_subtype (p := fun U : OrderedTuple d n => ∀ i, U.val i ∉ univ.image S.val)
        (univ.filter (fun U : OrderedTuple d n => ∀ i, U.val i ∉ univ.image S.val))
        (by intro U; simp) (fun U => ∑ V : OrderedTuple d n, F U V)
    rw [sum_filter] at h
    simpa only [sum_ite_irrel,sum_const_zero] using h.symm
  have hsplit (S T : OrderedTuple d n) :
      (∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n, a U V *
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π) =
      (∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if orderedTuplePairSupport U V=orderedTuplePairSupport S T then
          a U V * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π else 0) +
      (∑ U : {U : OrderedTuple d n // ∀ i, U.val i ∉ univ.image S.val},
        ∑ V : OrderedTuple d n, a U.val V *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U.val V π) +
      ∑ U : OrderedTuple d n, ∑ V : OrderedTuple d n,
        if orderedTuplePairSupport U V≠orderedTuplePairSupport S T ∧
            ¬(∀ i, U.val i ∉ univ.image S.val) then
          a U V * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π else 0 := by
    rw [hsub S T (fun U V => a U V *
      ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U V π)]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro U hU
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro V hV
    by_cases h : orderedTuplePairSupport U V=orderedTuplePairSupport S T
    · have hnot := not_disjoint_of_pairSupport_eq hd S T U V h
      have hres : ¬(orderedTuplePairSupport U V≠orderedTuplePairSupport S T ∧
          ¬(∀ i, U.val i ∉ univ.image S.val)) := fun hh => hh.1 h
      rw [ite_eq_left h,ite_eq_right hnot,ite_eq_right hres]
      ring
    · by_cases hdisjoint : ∀ i, U.val i ∉ univ.image S.val
      · have hres : ¬(orderedTuplePairSupport U V≠orderedTuplePairSupport S T ∧
            ¬(∀ i, U.val i ∉ univ.image S.val)) := fun hh => hh.2 hdisjoint
        rw [ite_eq_right h,ite_eq_left hdisjoint,ite_eq_right hres]
        ring
      · rw [ite_eq_right h,ite_eq_right hdisjoint,ite_eq_left (And.intro h hdisjoint)]
        ring
  rw [coefficient_secondMoment_expansion]
  simp_rw [hsplit,mul_add,sum_add_distrib]
  rw [diagonal_permutation_gram_eq a hsym,disjoint_permutation_gram_eq_support_sq a ha]

end
end Slice.SymmetricGroup
