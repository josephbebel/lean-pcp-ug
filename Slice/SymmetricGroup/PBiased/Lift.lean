import Slice.SymmetricGroup.Hypercontractivity
import Boolean.Cube.Character

/-!
# The p-biased cube lift of a symmetric-group function

The `p`-biased lift of Filmus–Kindler–Lifshitz–Minzer, §6.4: a coefficient array on ordered tuple
pairs becomes a function on the cube `{0,1}^{n×n}` with one coordinate per matrix entry.  This file
proves its character expansion, bounds its generalized influences by the coefficient mass
(`cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper`), and supplies the
prefix–tail reindexing of tuple pairs used for these bounds.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-! The p-biased cube lift used in the proof of the symmetric-group estimate. -/

/-- The cube coordinate corresponding to a source-target pair `(i,j)`. -/
def pairCoordinate {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  finProdFinEquiv (i, j)

/-- The matrix-coordinate support of an ordered source-target tuple pair. -/
def orderedTuplePairSupport {k n : ℕ} (S T : OrderedTuple k n) :
    Finset (Fin (n * n)) :=
  Finset.univ.image (fun l : Fin k => pairCoordinate (S.1 l) (T.1 l))

theorem pairCoordinate_tuple_injective {k n : ℕ}
    (S T : OrderedTuple k n) :
    Function.Injective (fun l : Fin k => pairCoordinate (S.1 l) (T.1 l)) := by
  intro a b hab
  apply S.2
  exact congrArg Prod.fst
    ((finProdFinEquiv (m := n) (n := n)).injective hab)

theorem orderedTuplePairSupport_card {k n : ℕ}
    (S T : OrderedTuple k n) :
    (orderedTuplePairSupport S T).card = k := by
  unfold orderedTuplePairSupport
  simpa using
    (Finset.card_image_of_injective (Finset.univ : Finset (Fin k))
      (pairCoordinate_tuple_injective S T))

/-- The ordered positions of a pair support form an equivalence with its elements. -/
def orderedTuplePairSupportEquiv {k n : ℕ} (S T : OrderedTuple k n) :
    Fin k ≃ {q // q ∈ orderedTuplePairSupport S T} := by
  apply Equiv.ofBijective
    (fun l =>
      ⟨pairCoordinate (S.1 l) (T.1 l), by
        simp [orderedTuplePairSupport]⟩)
  constructor
  · intro a b hab
    apply pairCoordinate_tuple_injective S T
    exact congrArg Subtype.val hab
  · intro q
    rcases Finset.mem_image.mp q.2 with ⟨l, -, hq⟩
    exact ⟨l, Subtype.ext hq⟩

/-! A subset of a tuple-pair support is itself a tuple-pair support. -/

/-- Represent a finite subset of an ordered tuple-pair support by ordered source and target tuples.

This is the support-classification step used in the paper's generalized-influence estimate:
nonzero influence sets are first shown to be subsets of a support, and only then are they
reindexed by their own ordered source/target tuples. -/
theorem exists_orderedTuplePairSupport_eq_of_subset
    {k n : ℕ} (S T : OrderedTuple k n)
    (Q : Finset (Fin (n * n)))
    (hQ : Q ⊆ orderedTuplePairSupport S T) :
    ∃ R V : OrderedTuple Q.card n,
      orderedTuplePairSupport R V = Q := by
  classical
  let eQ : Q ≃ Fin Q.card := Finset.equivFin Q
  let eP := orderedTuplePairSupportEquiv S T
  let r : Fin Q.card → Fin k := fun l =>
    eP.symm ⟨(eQ.symm l).1, hQ (eQ.symm l).2⟩
  have hr : Function.Injective r := by
    intro a b hab
    have hP : eP (r a) = eP (r b) := congrArg eP hab
    have hEPa := eP.apply_symm_apply
      ⟨(eQ.symm a).1, hQ (eQ.symm a).2⟩
    have hEPb := eP.apply_symm_apply
      ⟨(eQ.symm b).1, hQ (eQ.symm b).2⟩
    have hval : (eQ.symm a).1 = (eQ.symm b).1 := by
      calc
        (eQ.symm a).1 = (eP (r a)).1 := by
          exact (congrArg Subtype.val hEPa).symm
        _ = (eP (r b)).1 := congrArg Subtype.val hP
        _ = (eQ.symm b).1 := congrArg Subtype.val hEPb
    exact eQ.symm.injective (Subtype.ext hval)
  let R : OrderedTuple Q.card n :=
    ⟨fun l => S.1 (r l), S.2.comp hr⟩
  let V : OrderedTuple Q.card n :=
    ⟨fun l => T.1 (r l), T.2.comp hr⟩
  refine ⟨R, V, ?_⟩
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨l, -, hl⟩
    change pairCoordinate (S.1 (r l)) (T.1 (r l)) = q at hl
    have hEP := eP.apply_symm_apply
      ⟨(eQ.symm l).1, hQ (eQ.symm l).2⟩
    have hEPval :
        pairCoordinate (S.1 (r l)) (T.1 (r l)) = (eQ.symm l).1 :=
      congrArg Subtype.val hEP
    have hql : (eQ.symm l).1 = q := hEPval.symm.trans hl
    exact hql ▸ (eQ.symm l).2
  · intro hq
    let l : Fin Q.card := eQ ⟨q, hq⟩
    have hEP := eP.apply_symm_apply
      ⟨(eQ.symm l).1, hQ (eQ.symm l).2⟩
    have hEPval :
        pairCoordinate (S.1 (r l)) (T.1 (r l)) = (eQ.symm l).1 :=
      congrArg Subtype.val hEP
    have hl : (eQ.symm l).1 = q := by
      exact congrArg Subtype.val (eQ.symm_apply_apply ⟨q, hq⟩)
    refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩
    change pairCoordinate (S.1 (r l)) (T.1 (r l)) = q
    rw [hEPval, hl]

theorem orderedTuplePairSupport_reindex {k n : ℕ}
    (σ : Equiv.Perm (Fin k)) (S T : OrderedTuple k n) :
    orderedTuplePairSupport (orderedTupleReindex σ S)
        (orderedTupleReindex σ T) = orderedTuplePairSupport S T := by
  classical
  ext q
  simp only [orderedTuplePairSupport, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨σ l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨σ.symm l, by simp [orderedTupleReindex, Function.comp_apply]⟩

theorem coordinateSymmetric_of_pairSupport_eq {k n : ℕ}
    {a : OrderedTuple k n → OrderedTuple k n → ℝ}
    (ha : IsCoordinateSymmetric a)
    (S T S' T' : OrderedTuple k n)
    (hSupport : orderedTuplePairSupport S T = orderedTuplePairSupport S' T') :
    a S T = a S' T' := by
  let eST := orderedTuplePairSupportEquiv S T
  let eS' : Fin k ≃ {q // q ∈ orderedTuplePairSupport S T} := by
    apply Equiv.ofBijective
      (fun l =>
        ⟨pairCoordinate (S'.1 l) (T'.1 l), by
          rw [hSupport]
          simp [orderedTuplePairSupport]⟩)
    constructor
    · intro a b hab
      apply pairCoordinate_tuple_injective S' T'
      exact congrArg Subtype.val hab
    · intro q
      have hq : q.1 ∈ orderedTuplePairSupport S' T' := by
        rw [← hSupport]
        exact q.2
      rcases Finset.mem_image.mp hq with ⟨l, -, hq'⟩
      exact ⟨l, Subtype.ext hq'⟩
  let σ : Equiv.Perm (Fin k) := eS'.trans eST.symm
  have hpair (l : Fin k) :
      pairCoordinate (S.1 (σ l)) (T.1 (σ l)) =
        pairCoordinate (S'.1 l) (T'.1 l) := by
    have heq : eST (σ l) = eS' l := by
      dsimp [σ]
      exact eST.apply_symm_apply (eS' l)
    have hval := congrArg Subtype.val heq
    have heS' : (eS' l).val = pairCoordinate (S'.1 l) (T'.1 l) := by
      rfl
    change pairCoordinate (S.1 (σ l)) (T.1 (σ l)) = (eS' l).val at hval
    rw [heS'] at hval
    exact hval
  have hS : orderedTupleReindex σ S = S' := by
    apply Subtype.ext
    funext l
    change S.1 (σ l) = S'.1 l
    exact congrArg Prod.fst
      ((finProdFinEquiv (m := n) (n := n)).injective (hpair l))
  have hT : orderedTupleReindex σ T = T' := by
    apply Subtype.ext
    funext l
    change T.1 (σ l) = T'.1 l
    exact congrArg Prod.snd
      ((finProdFinEquiv (m := n) (n := n)).injective (hpair l))
  have hsymm := ha σ S T
  rw [hS, hT] at hsymm
  exact hsymm.symm

/-- The p-biased cube lift of a degree-`k` coefficient array.

The cube has one Bernoulli coordinate for every matrix entry `(i,j)`.  This is
the paper's unnormalised product basis: a permutation indicator is replaced by
the centered bit `1_{(i,j)} - p`, while the coefficient sums are unchanged. -/
def symmetricGroupPBiasedLift {k n : ℕ} (p : ℝ)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    (Fin (n * n) → Bool) → ℝ :=
  fun x => ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
    a S T *
      ∏ l : Fin k,
        ((if x (pairCoordinate (S.1 l) (T.1 l)) then 1 else 0) - p)

theorem pairProduct_eq_sqrt_pow_mul_cubeCharacter {k n : ℕ}
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (S T : OrderedTuple k n) (x : Fin (n * n) → Bool) :
    (∏ l : Fin k,
        ((if x (pairCoordinate (S.1 l) (T.1 l)) then 1 else 0) - p)) =
      Real.sqrt (p * (1 - p)) ^ k *
        Boolean.MultilinearPoly.cubeCharacter (n * n) p
          (orderedTuplePairSupport S T) x := by
  classical
  let c : Fin (n * n) → ℝ :=
    fun i => ((if x i then 1 else 0) - p)
  let z := Real.sqrt (p * (1 - p))
  have hz : z ≠ 0 := by
    dsimp [z]
    exact ne_of_gt (Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.mpr hp1)))
  have hpair : Function.Injective
      (fun l : Fin k => pairCoordinate (S.1 l) (T.1 l)) :=
    pairCoordinate_tuple_injective S T
  have hprod :
      (∏ i ∈ orderedTuplePairSupport S T, c i / z) =
        ∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) / z := by
    unfold orderedTuplePairSupport
    rw [Finset.prod_image]
    exact hpair.injOn
  have hscale :
      z ^ k * (∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) / z) =
        ∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) := by
    calc
      z ^ k * (∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) / z) =
          (∏ l : Fin k, z) *
            (∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) / z) := by
        simp
      _ = ∏ l : Fin k,
          (z * (c (pairCoordinate (S.1 l) (T.1 l)) / z)) := by
        rw [Finset.prod_mul_distrib]
      _ = ∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l)) := by
        apply Finset.prod_congr rfl
        intro l hl
        field_simp [hz]
  change (∏ l : Fin k, c (pairCoordinate (S.1 l) (T.1 l))) =
    z ^ k * ∏ i ∈ orderedTuplePairSupport S T, c i / z
  rw [hprod, hscale]

/-- The p-biased lift in the cube-character basis used by the paper. -/
theorem symmetricGroupPBiasedLift_eq_cubeCharacterExpansion {k n : ℕ}
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (x : Fin (n * n) → Bool) :
    symmetricGroupPBiasedLift p a x =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        (Real.sqrt (p * (1 - p)) ^ k * a S T) *
          Boolean.MultilinearPoly.cubeCharacter (n * n) p
            (orderedTuplePairSupport S T) x := by
  unfold symmetricGroupPBiasedLift
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [pairProduct_eq_sqrt_pow_mul_cubeCharacter p hp0 hp1 S T x]
  ring

theorem cubeFourierCoeff_symmetricGroupPBiasedLift {k n : ℕ}
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n))) :
    Boolean.MultilinearPoly.cubeFourierCoeff (n * n) p
        (symmetricGroupPBiasedLift p a) Q =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePairSupport S T = Q then
          Real.sqrt (p * (1 - p)) ^ k * a S T
        else 0 := by
  classical
  rw [show symmetricGroupPBiasedLift p a =
      (fun x => ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        (Real.sqrt (p * (1 - p)) ^ k * a S T) *
          Boolean.MultilinearPoly.cubeCharacter (n * n) p
            (orderedTuplePairSupport S T) x) by
    funext x
    exact symmetricGroupPBiasedLift_eq_cubeCharacterExpansion p hp0 hp1 a x]
  rw [Boolean.MultilinearPoly.cubeFourierCoeff_sum_left
    (n * n) p (Finset.univ : Finset (OrderedTuple k n))
    (fun S x => ∑ T : OrderedTuple k n,
      (Real.sqrt (p * (1 - p)) ^ k * a S T) *
        Boolean.MultilinearPoly.cubeCharacter (n * n) p
          (orderedTuplePairSupport S T) x) Q]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Boolean.MultilinearPoly.cubeFourierCoeff_sum_left
    (n * n) p (Finset.univ : Finset (OrderedTuple k n))
    (fun T x =>
      (Real.sqrt (p * (1 - p)) ^ k * a S T) *
        Boolean.MultilinearPoly.cubeCharacter (n * n) p
          (orderedTuplePairSupport S T) x) Q]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Boolean.MultilinearPoly.cubeFourierCoeff_smul]
  rw [Boolean.MultilinearPoly.cubeFourierCoeff_cubeCharacter
    (n * n) p hp0 hp1]
  by_cases h : Q = orderedTuplePairSupport S T
  · simp [h]
  · simp [h, Ne.symm h]

theorem cubeFourierCoeff_symmetricGroupPBiasedLift_eq_zero_of_card_ne
    {k n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n))) (hQ : Q.card ≠ k) :
    Boolean.MultilinearPoly.cubeFourierCoeff (n * n) p
        (symmetricGroupPBiasedLift p a) Q = 0 := by
  rw [cubeFourierCoeff_symmetricGroupPBiasedLift p hp0 hp1 a Q]
  apply Finset.sum_eq_zero
  intro S hS
  apply Finset.sum_eq_zero
  intro T hT
  by_cases h : orderedTuplePairSupport S T = Q
  · exfalso
    apply hQ
    rw [← h, orderedTuplePairSupport_card]
  · simp [h]

/-! ### Generalized cube influences -/

/-- The generalized influence of `g` at a coordinate set `Q`: the sum of the squared `p`-biased
Fourier coefficients `ĝ(U)²` over all `U ⊇ Q`. -/
def cubeGeneralizedInfluence {m : ℕ} (p : ℝ)
    (g : (Fin m → Bool) → ℝ) (Q : Finset (Fin m)) : ℝ :=
  ∑ U : Finset (Fin m),
    if Q ⊆ U then (Boolean.MultilinearPoly.cubeFourierCoeff m p g U) ^ 2 else 0

theorem cubeGeneralizedInfluence_symmetricGroupPBiasedLift_eq_support_sum
    {k n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n))) :
    cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q =
      ∑ U : Finset (Fin (n * n)),
        if Q ⊆ U then
          (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
            if orderedTuplePairSupport S T = U then
              Real.sqrt (p * (1 - p)) ^ k * a S T
            else 0) ^ 2
        else 0 := by
  unfold cubeGeneralizedInfluence
  apply Finset.sum_congr rfl
  intro U hU
  rw [cubeFourierCoeff_symmetricGroupPBiasedLift p hp0 hp1 a U]

/-- The finite support fiber appearing in the generalized-influence proof. -/
def orderedTuplePairSupportFiber {k n : ℕ} (Q : Finset (Fin (n * n))) :
    Finset (OrderedTuple k n × OrderedTuple k n) :=
  (Finset.univ.product Finset.univ).filter
    (fun ST => orderedTuplePairSupport ST.1 ST.2 = Q)

theorem orderedTuplePairSupportFiber_sum_eq_nested
    {k n : ℕ} (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n))) :
    ∑ ST ∈ orderedTuplePairSupportFiber Q, a ST.1 ST.2 =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePairSupport S T = Q then a S T else 0 := by
  classical
  unfold orderedTuplePairSupportFiber
  rw [Finset.sum_filter]
  change (∑ ST ∈ ((Finset.univ : Finset (OrderedTuple k n)) ×ˢ
      (Finset.univ : Finset (OrderedTuple k n))),
      if orderedTuplePairSupport ST.1 ST.2 = Q then a ST.1 ST.2 else 0) = _
  rw [Finset.sum_product]

theorem orderedTuplePairSupportFiber_sum_eq_card_mul
    {k n : ℕ} {a : OrderedTuple k n → OrderedTuple k n → ℝ}
    (ha : IsCoordinateSymmetric a)
    (S T : OrderedTuple k n) (Q : Finset (Fin (n * n)))
    (hQ : orderedTuplePairSupport S T = Q) :
    ∑ ST ∈ orderedTuplePairSupportFiber Q, a ST.1 ST.2 =
      ((orderedTuplePairSupportFiber (k := k) (n := n) Q).card : ℝ) * a S T := by
  classical
  have hconst : ∀ ST ∈ orderedTuplePairSupportFiber Q,
      a ST.1 ST.2 = a S T := by
    intro ST hST
    exact coordinateSymmetric_of_pairSupport_eq ha ST.1 ST.2 S T
      ((Finset.mem_filter.mp hST).2.trans hQ.symm)
  calc
    ∑ ST ∈ orderedTuplePairSupportFiber Q, a ST.1 ST.2 =
        ∑ ST ∈ orderedTuplePairSupportFiber Q, a S T := by
      apply Finset.sum_congr rfl
      intro ST hST
      exact hconst ST hST
    _ = ((orderedTuplePairSupportFiber (k := k) (n := n) Q).card : ℝ) * a S T := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem orderedTuplePairSupportFiber_card_eq_factorial
    {k n : ℕ} (S T : OrderedTuple k n) :
    (orderedTuplePairSupportFiber (k := k) (n := n)
      (orderedTuplePairSupport S T)).card = Nat.factorial k := by
  classical
  let f : Equiv.Perm (Fin k) → OrderedTuple k n × OrderedTuple k n :=
    fun σ => (orderedTupleReindex σ S, orderedTupleReindex σ T)
  have hcard :
      (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
        (orderedTuplePairSupportFiber (k := k) (n := n)
          (orderedTuplePairSupport S T)).card := by
    refine Finset.card_bij
      (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
      (t := orderedTuplePairSupportFiber (k := k) (n := n)
        (orderedTuplePairSupport S T))
      (fun σ _ => f σ) ?_ ?_ ?_
    · intro σ hσ
      rw [orderedTuplePairSupportFiber]
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · exact orderedTuplePairSupport_reindex σ S T
    · intro σ hσ τ hτ hEq
      apply Equiv.ext
      intro l
      have htuple : orderedTupleReindex σ S = orderedTupleReindex τ S :=
        congrArg Prod.fst hEq
      have hcoord := congrArg (fun R : OrderedTuple k n => R.1 l) htuple
      exact S.2 (by
        simpa [orderedTupleReindex, Function.comp_apply] using hcoord)
    · intro b hb
      have hb' : b ∈
          (Finset.univ.product Finset.univ).filter
            (fun ST => orderedTuplePairSupport ST.1 ST.2 =
              orderedTuplePairSupport S T) := by
        simpa [orderedTuplePairSupportFiber] using hb
      have hB : orderedTuplePairSupport b.1 b.2 =
          orderedTuplePairSupport S T :=
        (Finset.mem_filter.mp hb').2
      let eST := orderedTuplePairSupportEquiv S T
      let eB : Fin k ≃ {q // q ∈ orderedTuplePairSupport S T} := by
        apply Equiv.ofBijective
          (fun l =>
            ⟨pairCoordinate (b.1.1 l) (b.2.1 l), by
              rw [← hB]
              simp [orderedTuplePairSupport]⟩)
        constructor
        · intro l₁ l₂ hab
          apply pairCoordinate_tuple_injective b.1 b.2
          exact congrArg Subtype.val hab
        · intro q
          have hq : q.1 ∈ orderedTuplePairSupport b.1 b.2 := by
            rw [hB]
            exact q.2
          rcases Finset.mem_image.mp hq with ⟨l, -, hq'⟩
          exact ⟨l, Subtype.ext hq'⟩
      let σ : Equiv.Perm (Fin k) := eB.trans eST.symm
      have hpair (l : Fin k) :
          pairCoordinate (S.1 (σ l)) (T.1 (σ l)) =
            pairCoordinate (b.1.1 l) (b.2.1 l) := by
        have heq : eST (σ l) = eB l := by
          dsimp [σ]
          exact eST.apply_symm_apply (eB l)
        have hval := congrArg Subtype.val heq
        have heB : (eB l).val = pairCoordinate (b.1.1 l) (b.2.1 l) := by
          rfl
        change pairCoordinate (S.1 (σ l)) (T.1 (σ l)) = (eB l).val at hval
        rw [heB] at hval
        exact hval
      have hS : orderedTupleReindex σ S = b.1 := by
        apply Subtype.ext
        funext l
        change S.1 (σ l) = b.1.1 l
        exact congrArg Prod.fst
          ((finProdFinEquiv (m := n) (n := n)).injective (hpair l))
      have hT : orderedTupleReindex σ T = b.2 := by
        apply Subtype.ext
        funext l
        change T.1 (σ l) = b.2.1 l
        exact congrArg Prod.snd
          ((finProdFinEquiv (m := n) (n := n)).injective (hpair l))
      exact ⟨σ, Finset.mem_univ _, by
        exact Prod.ext hS hT⟩
  calc
    (orderedTuplePairSupportFiber (k := k) (n := n)
      (orderedTuplePairSupport S T)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin k))).card := hcard.symm
    _ = Nat.factorial k := by simp [Fintype.card_perm, Fintype.card_fin]

theorem orderedTuplePairSupportFiber_weighted_sq_le_factorial
    {k n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (S T : OrderedTuple k n) :
    (∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n)
        (orderedTuplePairSupport S T),
      Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2 ≤
      (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n)
          (orderedTuplePairSupport S T), (a ST.1 ST.2) ^ 2 := by
  let z : ℝ := Real.sqrt (p * (1 - p))
  let fiber : Finset (OrderedTuple k n × OrderedTuple k n) :=
    orderedTuplePairSupportFiber (k := k) (n := n)
      (orderedTuplePairSupport S T)
  have hzsq : z ^ 2 = p * (1 - p) := by
    dsimp [z]
    rw [Real.sq_sqrt]
    exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hcs :
      (∑ ST ∈ fiber, z ^ k * a ST.1 ST.2) ^ 2 ≤
        (fiber.card : ℝ) * ∑ ST ∈ fiber, (z ^ k * a ST.1 ST.2) ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hfactor :
      ∑ ST ∈ fiber, (z ^ k * a ST.1 ST.2) ^ 2 =
        (p * (1 - p)) ^ k * ∑ ST ∈ fiber, (a ST.1 ST.2) ^ 2 := by
    calc
      ∑ ST ∈ fiber, (z ^ k * a ST.1 ST.2) ^ 2 =
          ∑ ST ∈ fiber, (z ^ k) ^ 2 * (a ST.1 ST.2) ^ 2 := by
        apply Finset.sum_congr rfl
        intro ST hST
        rw [mul_pow]
      _ = (z ^ k) ^ 2 * ∑ ST ∈ fiber, (a ST.1 ST.2) ^ 2 := by
        rw [Finset.mul_sum]
      _ = (p * (1 - p)) ^ k * ∑ ST ∈ fiber, (a ST.1 ST.2) ^ 2 := by
        rw [← hzsq, ← pow_mul]
        ring_nf
  rw [orderedTuplePairSupportFiber_card_eq_factorial S T] at hcs
  calc
    (∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n)
        (orderedTuplePairSupport S T),
      Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2 =
        (∑ ST ∈ fiber, z ^ k * a ST.1 ST.2) ^ 2 := by rfl
    _ ≤ (Nat.factorial k : ℝ) *
        ∑ ST ∈ fiber, (z ^ k * a ST.1 ST.2) ^ 2 := hcs
    _ = (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ ST ∈ fiber, (a ST.1 ST.2) ^ 2 := by
      rw [hfactor]
      ring
    _ = (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n)
          (orderedTuplePairSupport S T), (a ST.1 ST.2) ^ 2 := by rfl

theorem orderedTuplePairSupportFiber_subset_sum_eq_filtered
    {k n : ℕ} (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q₀ : Finset (Fin (n * n))) :
    (∑ U : Finset (Fin (n * n)),
      if Q₀ ⊆ U then
        ∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n) U,
          a ST.1 ST.2
      else 0) =
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if Q₀ ⊆ orderedTuplePairSupport S T then a S T else 0 := by
  classical
  have hfiber (U : Finset (Fin (n * n))) :
      ∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n) U,
          a ST.1 ST.2 =
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if orderedTuplePairSupport S T = U then a S T else 0 :=
    orderedTuplePairSupportFiber_sum_eq_nested a U
  have hpoint (S T : OrderedTuple k n) :
      (∑ U : Finset (Fin (n * n)),
        if Q₀ ⊆ U then
          if orderedTuplePairSupport S T = U then a S T else 0
        else 0) =
        if Q₀ ⊆ orderedTuplePairSupport S T then a S T else 0 := by
    by_cases hQ : Q₀ ⊆ orderedTuplePairSupport S T
    · calc
        (∑ U : Finset (Fin (n * n)),
            if Q₀ ⊆ U then
              if orderedTuplePairSupport S T = U then a S T else 0
            else 0) =
            ∑ U : Finset (Fin (n * n)),
              if orderedTuplePairSupport S T = U then a S T else 0 := by
                apply Finset.sum_congr rfl
                intro U hU
                by_cases hUeq : orderedTuplePairSupport S T = U
                · subst U
                  simp [hQ]
                · simp [hUeq]
        _ = a S T := by simp
        _ = if Q₀ ⊆ orderedTuplePairSupport S T then a S T else 0 := by
          simp [hQ]
    · rw [ite_eq_right hQ]
      apply Finset.sum_eq_zero
      intro U hU
      by_cases hUeq : orderedTuplePairSupport S T = U
      · subst U
        simp [hQ]
      · simp [hUeq]
  calc
    (∑ U : Finset (Fin (n * n)),
        if Q₀ ⊆ U then
          ∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n) U,
            a ST.1 ST.2
        else 0) =
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then
            ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
              if orderedTuplePairSupport S T = U then a S T else 0
          else 0 := by
            apply Finset.sum_congr rfl
            intro U hU
            by_cases hQU : Q₀ ⊆ U
            · simp only [ite_eq_left hQU]
              exact hfiber U
            · simp [hQU]
    _ = ∑ U : Finset (Fin (n * n)),
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if Q₀ ⊆ U then
            if orderedTuplePairSupport S T = U then a S T else 0
          else 0 := by
            apply Finset.sum_congr rfl
            intro U hU
            by_cases hQU : Q₀ ⊆ U
            · simp [hQU]
            · simp [hQU]
    _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then
            if orderedTuplePairSupport S T = U then a S T else 0
          else 0 := by
            calc
              (∑ U : Finset (Fin (n * n)),
                  ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
                    if Q₀ ⊆ U then
                      if orderedTuplePairSupport S T = U then a S T else 0
                    else 0) =
                  ∑ S : OrderedTuple k n, ∑ U : Finset (Fin (n * n)),
                    ∑ T : OrderedTuple k n,
                      if Q₀ ⊆ U then
                        if orderedTuplePairSupport S T = U then a S T else 0
                      else 0 := by
                    exact Finset.sum_comm
              _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
                    ∑ U : Finset (Fin (n * n)),
                      if Q₀ ⊆ U then
                        if orderedTuplePairSupport S T = U then a S T else 0
                      else 0 := by
                    apply Finset.sum_congr rfl
                    intro S hS
                    exact Finset.sum_comm
    _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if Q₀ ⊆ orderedTuplePairSupport S T then a S T else 0 := by
          apply Finset.sum_congr rfl
          intro S hS
          apply Finset.sum_congr rfl
          intro T hT
          exact hpoint S T

theorem orderedTuplePairSupportFiber_subset_weighted_sq_sum_le_factorial
    {k n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q₀ : Finset (Fin (n * n))) :
    (∑ U : Finset (Fin (n * n)),
      if Q₀ ⊆ U then
        (∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n) U,
          Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2
      else 0) ≤
      (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if Q₀ ⊆ orderedTuplePairSupport S T then (a S T) ^ 2 else 0 := by
  classical
  let z : ℝ := Real.sqrt (p * (1 - p))
  let fiber (U : Finset (Fin (n * n))) :
      Finset (OrderedTuple k n × OrderedTuple k n) :=
    orderedTuplePairSupportFiber (k := k) (n := n) U
  have hU (U : Finset (Fin (n * n))) :
      (∑ ST ∈ fiber U, z ^ k * a ST.1 ST.2) ^ 2 ≤
        (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
          ∑ ST ∈ fiber U, (a ST.1 ST.2) ^ 2 := by
    by_cases hnonempty : (fiber U).Nonempty
    · rcases hnonempty with ⟨ST, hST⟩
      have hST' : ST ∈
          (Finset.univ.product Finset.univ).filter
            (fun ST => orderedTuplePairSupport ST.1 ST.2 = U) := by
        simpa [fiber, orderedTuplePairSupportFiber] using hST
      have hSupport : orderedTuplePairSupport ST.1 ST.2 = U :=
        (Finset.mem_filter.mp hST').2
      simpa [fiber, z, hSupport] using
        (orderedTuplePairSupportFiber_weighted_sq_le_factorial
          p hp0 hp1 a ST.1 ST.2)
    · have hEmpty : fiber U = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hnonempty
      simp [hEmpty]
  calc
    (∑ U : Finset (Fin (n * n)),
        if Q₀ ⊆ U then
          (∑ ST ∈ orderedTuplePairSupportFiber (k := k) (n := n) U,
            Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2
        else 0) ≤
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then
            (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
              ∑ ST ∈ fiber U, (a ST.1 ST.2) ^ 2
          else 0 := by
            apply Finset.sum_le_sum
            intro U hUmem
            by_cases hQU : Q₀ ⊆ U
            · simp only [ite_eq_left hQU]
              simpa [fiber, z] using hU U
            · simp [hQU]
    _ = (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then ∑ ST ∈ fiber U, (a ST.1 ST.2) ^ 2 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hUmem
          by_cases hQU : Q₀ ⊆ U
          · simp [hQU]
          · simp [hQU]
    _ = (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if Q₀ ⊆ orderedTuplePairSupport S T then (a S T) ^ 2 else 0 := by
          rw [orderedTuplePairSupportFiber_subset_sum_eq_filtered
            (a := fun S T => (a S T) ^ 2) Q₀]

/-! ### Fixed-prefix remainder reindex -/

/-- Ordered source/target tails disjoint from a fixed source/target prefix. -/
abbrev orderedTuplePairRemainder {s m n : ℕ} (R V : OrderedTuple s n) : Type :=
  {IJ : OrderedTuple m n × OrderedTuple m n //
    (∀ a b, R.1 a ≠ IJ.1.1 b) ∧
      (∀ a b, V.1 a ≠ IJ.2.1 b)}

instance orderedTuplePairRemainderFintype {s m n : ℕ} (R V : OrderedTuple s n) :
    Fintype (orderedTuplePairRemainder (s := s) (m := m) (n := n) R V) := inferInstance

/-- Append a remainder pair to a fixed prefix, transporting the length to `k`. -/
def orderedTuplePairRemainderAppend {s m k n : ℕ} (h : s + m = k)
    (R V : OrderedTuple s n)
    (IJ : orderedTuplePairRemainder (s := s) (m := m) (n := n) R V) :
    OrderedTuple k n × OrderedTuple k n :=
  (orderedTupleAppendAt h R IJ.1.1 IJ.2.1,
    orderedTupleAppendAt h V IJ.1.2 IJ.2.2)

/-- Enumerate the complement of an injectively placed prefix in increasing order. -/
def orderedTupleEmbeddingComplement {s k : ℕ} (e : Fin s ↪ Fin k) :
    Fin (k - s) ↪ Fin k := by
  let C : Finset (Fin k) := Finset.univ \ Finset.univ.image e
  have hC : C.card = k - s := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Finset.card_image_of_injective _ e.injective]
    simp
  exact (C.orderEmbOfFin hC).toEmbedding

theorem orderedTupleEmbeddingComplement_mem {s k : ℕ}
    (e : Fin s ↪ Fin k) (j : Fin (k - s)) :
    orderedTupleEmbeddingComplement e j ∉ Finset.univ.image e := by
  let C : Finset (Fin k) := Finset.univ \ Finset.univ.image e
  have hC : C.card = k - s := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Finset.card_image_of_injective _ e.injective]
    simp
  have hmem : orderedTupleEmbeddingComplement e j ∈ C := by
    dsimp [orderedTupleEmbeddingComplement, C]
    exact Finset.orderEmbOfFin_mem _ hC j
  exact (Finset.mem_sdiff.mp hmem).2

/-- Extend a prefix embedding by the increasing complement to a permutation. -/
noncomputable def orderedTupleEmbeddingExtendPerm {s k : ℕ} (hsk : s ≤ k)
    (e : Fin s ↪ Fin k) : Equiv.Perm (Fin k) := by
  let ec := orderedTupleEmbeddingComplement e
  let f : Fin (s + (k - s)) → Fin k := Fin.append e ec
  have hinj : Function.Injective f := by
    rw [Fin.append_injective_iff]
    refine ⟨e.injective, ec.injective, ?_⟩
    intro i j hij
    exact orderedTupleEmbeddingComplement_mem e j (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, hij⟩)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa using Nat.add_sub_of_le hsk⟩
  exact (finCongr (Nat.add_sub_of_le hsk)).symm.trans (Equiv.ofBijective f hbij)

theorem orderedTupleEmbeddingExtendPerm_apply {s k : ℕ} (hsk : s ≤ k)
    (e : Fin s ↪ Fin k) (x : Fin (s + (k - s))) :
    orderedTupleEmbeddingExtendPerm hsk e (finCongr (Nat.add_sub_of_le hsk) x) =
      Fin.append e (orderedTupleEmbeddingComplement e) x := by
  simp [orderedTupleEmbeddingExtendPerm]

/-- Full tuple pairs containing the labeled prefix support. -/
abbrev orderedTuplePairPrefixFiber {s k n : ℕ} (R V : OrderedTuple s n) : Type :=
  {ST : OrderedTuple k n × OrderedTuple k n //
    orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2}

/-- Recover the unique coordinate placement of a fixed prefix inside a full pair. -/
noncomputable def orderedTuplePrefixEmbedding {s k n : ℕ} (R V : OrderedTuple s n)
    (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    Fin s ↪ Fin k := by
  let er := orderedTuplePairSupportEquiv R V
  let et := orderedTuplePairSupportEquiv ST.1 ST.2
  let qmap : {q // q ∈ orderedTuplePairSupport R V} →
      {q // q ∈ orderedTuplePairSupport ST.1 ST.2} :=
    fun q => ⟨q.1, hQ q.2⟩
  have hqmap : Function.Injective qmap := by
    intro q₁ q₂ h
    apply Subtype.ext
    simpa [qmap] using congrArg Subtype.val h
  exact ⟨et.symm ∘ qmap ∘ er, by
    exact et.symm.injective.comp (hqmap.comp er.injective)⟩

theorem orderedTuplePrefixEmbedding_pair_eq {s k n : ℕ} (R V : OrderedTuple s n)
    (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
    (i : Fin s) :
    pairCoordinate (ST.1.1 (orderedTuplePrefixEmbedding R V ST hQ i))
        (ST.2.1 (orderedTuplePrefixEmbedding R V ST hQ i)) =
      pairCoordinate (R.1 i) (V.1 i) := by
  let er := orderedTuplePairSupportEquiv R V
  let et := orderedTuplePairSupportEquiv ST.1 ST.2
  let qmap : {q // q ∈ orderedTuplePairSupport R V} →
      {q // q ∈ orderedTuplePairSupport ST.1 ST.2} :=
    fun q => ⟨q.1, hQ q.2⟩
  have happly : et (et.symm (qmap (er i))) = qmap (er i) :=
    et.apply_symm_apply _
  have hval := congrArg Subtype.val happly
  change pairCoordinate (ST.1.1 (et.symm (qmap (er i))))
      (ST.2.1 (et.symm (qmap (er i)))) =
    pairCoordinate (R.1 i) (V.1 i) at hval
  simpa [orderedTuplePrefixEmbedding, Function.comp_apply, er, et, qmap] using hval

theorem orderedTuplePrefixEmbedding_source_disjoint {s k n : ℕ}
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
    (i : Fin s) (j : Fin (k - s)) :
    R.1 i ≠ ST.1.1
      (orderedTupleEmbeddingComplement (orderedTuplePrefixEmbedding R V ST hQ) j) := by
  intro h
  let e := orderedTuplePrefixEmbedding R V ST hQ
  have hpair := orderedTuplePrefixEmbedding_pair_eq R V ST hQ i
  have hsource : ST.1.1 (e i) = R.1 i := by
    have hprod : (ST.1.1 (e i), ST.2.1 (e i)) = (R.1 i, V.1 i) := by
      simpa [pairCoordinate] using hpair
    exact congrArg Prod.fst hprod
  have hslot : e i = orderedTupleEmbeddingComplement e j := ST.1.2 (by
    calc
      ST.1.1 (e i) = R.1 i := hsource
      _ = ST.1.1 (orderedTupleEmbeddingComplement e j) := h
  )
  apply orderedTupleEmbeddingComplement_mem e j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨i, hslot⟩

theorem orderedTuplePrefixEmbedding_target_disjoint {s k n : ℕ}
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
    (i : Fin s) (j : Fin (k - s)) :
    V.1 i ≠ ST.2.1
      (orderedTupleEmbeddingComplement (orderedTuplePrefixEmbedding R V ST hQ) j) := by
  intro h
  let e := orderedTuplePrefixEmbedding R V ST hQ
  have hpair := orderedTuplePrefixEmbedding_pair_eq R V ST hQ i
  have htarget : ST.2.1 (e i) = V.1 i := by
    have hprod : (ST.1.1 (e i), ST.2.1 (e i)) = (R.1 i, V.1 i) := by
      simpa [pairCoordinate] using hpair
    exact congrArg Prod.snd hprod
  have hslot : e i = orderedTupleEmbeddingComplement e j := ST.2.2 (by
    calc
      ST.2.1 (e i) = V.1 i := htarget
      _ = ST.2.1 (orderedTupleEmbeddingComplement e j) := h
  )
  apply orderedTupleEmbeddingComplement_mem e j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨i, hslot⟩

/-- For a full pair `(S, T)` whose support contains that of the prefix pair `(R, V)`, the source and
target tails left after removing the slots where `(R, V)` sits, listed in increasing slot order. -/
noncomputable def orderedTuplePrefixRemainderPair {s k n : ℕ}
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    orderedTuplePairRemainder (m := k - s) R V := by
  let e := orderedTuplePrefixEmbedding R V ST hQ
  let ec := orderedTupleEmbeddingComplement e
  let I : OrderedTuple (k - s) n :=
    ⟨fun j => ST.1.1 (ec j), ST.1.2.comp ec.injective⟩
  let J : OrderedTuple (k - s) n :=
    ⟨fun j => ST.2.1 (ec j), ST.2.2.comp ec.injective⟩
  exact ⟨(I, J),
    orderedTuplePrefixEmbedding_source_disjoint R V ST hQ,
    orderedTuplePrefixEmbedding_target_disjoint R V ST hQ⟩

theorem orderedTuplePrefixRemainderPair_source_apply {s k n : ℕ}
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
    (j : Fin (k - s)) :
    (orderedTuplePrefixRemainderPair R V ST hQ).1.1.1 j =
      ST.1.1 (orderedTupleEmbeddingComplement
        (orderedTuplePrefixEmbedding R V ST hQ) j) := by
  rfl

theorem orderedTuplePrefixRemainderPair_target_apply {s k n : ℕ}
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
    (j : Fin (k - s)) :
    (orderedTuplePrefixRemainderPair R V ST hQ).1.2.1 j =
      ST.2.1 (orderedTupleEmbeddingComplement
        (orderedTuplePrefixEmbedding R V ST hQ) j) := by
  rfl

theorem orderedTuplePrefixRemainderPair_source_canonical {s k n : ℕ} (hsk : s ≤ k)
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    orderedTupleReindex
        (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)) ST.1 =
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
        (orderedTuplePrefixRemainderPair R V ST hQ)).1 := by
  apply Subtype.ext
  funext x
  let y := (finCongr (Nat.add_sub_of_le hsk)).symm x
  have hx : x = finCongr (Nat.add_sub_of_le hsk) y := by
    simp [y]
  rw [hx]
  change ST.1.1
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)
        (finCongr (Nat.add_sub_of_le hsk) y)) =
    (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
      (orderedTuplePrefixRemainderPair R V ST hQ)).1.1
        (finCongr (Nat.add_sub_of_le hsk) y)
  rw [orderedTupleEmbeddingExtendPerm_apply]
  simp only [orderedTuplePairRemainderAppend, orderedTupleAppendAt, orderedTupleCast,
    Function.comp_apply]
  refine Fin.addCases ?_ ?_ y
  · intro i
    have hpair := orderedTuplePrefixEmbedding_pair_eq R V ST hQ i
    have hsource : ST.1.1 (orderedTuplePrefixEmbedding R V ST hQ i) = R.1 i := by
      have hprod :
          (ST.1.1 (orderedTuplePrefixEmbedding R V ST hQ i),
            ST.2.1 (orderedTuplePrefixEmbedding R V ST hQ i)) = (R.1 i, V.1 i) := by
        simpa [pairCoordinate] using hpair
      exact congrArg Prod.fst hprod
    simp [orderedTupleAppend, Fin.append_left, hsource]
  · intro j
    have hidx :
        Fin.cast (Nat.add_sub_of_le hsk).symm
            (finCongr (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) =
          Fin.natAdd s j := by
      simp
    rw [hidx]
    simpa only [orderedTupleAppend, Fin.append_right] using
      (orderedTuplePrefixRemainderPair_source_apply R V ST hQ j).symm

theorem orderedTuplePrefixRemainderPair_target_canonical {s k n : ℕ} (hsk : s ≤ k)
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    orderedTupleReindex
        (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)) ST.2 =
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
        (orderedTuplePrefixRemainderPair R V ST hQ)).2 := by
  apply Subtype.ext
  funext x
  let y := (finCongr (Nat.add_sub_of_le hsk)).symm x
  have hx : x = finCongr (Nat.add_sub_of_le hsk) y := by
    simp [y]
  rw [hx]
  change ST.2.1
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)
        (finCongr (Nat.add_sub_of_le hsk) y)) =
    (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
      (orderedTuplePrefixRemainderPair R V ST hQ)).2.1
        (finCongr (Nat.add_sub_of_le hsk) y)
  rw [orderedTupleEmbeddingExtendPerm_apply]
  simp only [orderedTuplePairRemainderAppend, orderedTupleAppendAt, orderedTupleCast,
    Function.comp_apply]
  refine Fin.addCases ?_ ?_ y
  · intro i
    have hpair := orderedTuplePrefixEmbedding_pair_eq R V ST hQ i
    have htarget : ST.2.1 (orderedTuplePrefixEmbedding R V ST hQ i) = V.1 i := by
      have hprod :
          (ST.1.1 (orderedTuplePrefixEmbedding R V ST hQ i),
            ST.2.1 (orderedTuplePrefixEmbedding R V ST hQ i)) = (R.1 i, V.1 i) := by
        simpa [pairCoordinate] using hpair
      exact congrArg Prod.snd hprod
    simp [orderedTupleAppend, Fin.append_left, htarget]
  · intro j
    have hidx :
        Fin.cast (Nat.add_sub_of_le hsk).symm
            (finCongr (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) =
          Fin.natAdd s j := by
      simp
    rw [hidx]
    simpa only [orderedTupleAppend, Fin.append_right] using
      (orderedTuplePrefixRemainderPair_target_apply R V ST hQ j).symm

theorem orderedTuplePrefixRemainderPair_source_recover {s k n : ℕ} (hsk : s ≤ k)
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    ST.1 = orderedTupleReindex
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)).symm
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
        (orderedTuplePrefixRemainderPair R V ST hQ)).1 := by
  have hcomp :
      orderedTupleReindex
          (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)).symm
          (orderedTupleReindex
            (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ))
            ST.1) = ST.1 := by
    apply Subtype.ext
    funext x
    simp [orderedTupleReindex, Function.comp_apply]
  rw [← hcomp, orderedTuplePrefixRemainderPair_source_canonical]

theorem orderedTuplePrefixRemainderPair_target_recover {s k n : ℕ} (hsk : s ≤ k)
    (R V : OrderedTuple s n) (ST : OrderedTuple k n × OrderedTuple k n)
    (hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2) :
    ST.2 = orderedTupleReindex
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)).symm
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
        (orderedTuplePrefixRemainderPair R V ST hQ)).2 := by
  have hcomp :
      orderedTupleReindex
          (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ)).symm
          (orderedTupleReindex
            (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST hQ))
            ST.2) = ST.2 := by
    apply Subtype.ext
    funext x
    simp [orderedTupleReindex, Function.comp_apply]
  rw [← hcomp, orderedTuplePrefixRemainderPair_target_canonical]

theorem orderedTuplePrefixPair_map_injective {s k n : ℕ} (hsk : s ≤ k)
    (R V : OrderedTuple s n) :
    Function.Injective (fun ST : orderedTuplePairPrefixFiber (k := k) R V =>
      (orderedTuplePrefixEmbedding R V ST.1 ST.2,
        orderedTuplePrefixRemainderPair R V ST.1 ST.2)) := by
  intro ST₁ ST₂ h
  apply Subtype.ext
  apply Prod.ext
  · have he : orderedTuplePrefixEmbedding R V ST₁.1 ST₁.2 =
        orderedTuplePrefixEmbedding R V ST₂.1 ST₂.2 := congrArg Prod.fst h
    have hσ : orderedTupleEmbeddingExtendPerm hsk
          (orderedTuplePrefixEmbedding R V ST₁.1 ST₁.2) =
        orderedTupleEmbeddingExtendPerm hsk
          (orderedTuplePrefixEmbedding R V ST₂.1 ST₂.2) :=
      congrArg (orderedTupleEmbeddingExtendPerm hsk) he
    have htail : orderedTuplePrefixRemainderPair R V ST₁.1 ST₁.2 =
        orderedTuplePrefixRemainderPair R V ST₂.1 ST₂.2 := congrArg Prod.snd h
    have happend :
        orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
            (orderedTuplePrefixRemainderPair R V ST₁.1 ST₁.2) =
          orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
            (orderedTuplePrefixRemainderPair R V ST₂.1 ST₂.2) :=
      congrArg (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V) htail
    rw [orderedTuplePrefixRemainderPair_source_recover hsk R V ST₁.1 ST₁.2,
      orderedTuplePrefixRemainderPair_source_recover hsk R V ST₂.1 ST₂.2]
    rw [hσ, happend]
  · have he : orderedTuplePrefixEmbedding R V ST₁.1 ST₁.2 =
        orderedTuplePrefixEmbedding R V ST₂.1 ST₂.2 := congrArg Prod.fst h
    have hσ : orderedTupleEmbeddingExtendPerm hsk
          (orderedTuplePrefixEmbedding R V ST₁.1 ST₁.2) =
        orderedTupleEmbeddingExtendPerm hsk
          (orderedTuplePrefixEmbedding R V ST₂.1 ST₂.2) :=
      congrArg (orderedTupleEmbeddingExtendPerm hsk) he
    have htail : orderedTuplePrefixRemainderPair R V ST₁.1 ST₁.2 =
        orderedTuplePrefixRemainderPair R V ST₂.1 ST₂.2 := congrArg Prod.snd h
    have happend :
        orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
            (orderedTuplePrefixRemainderPair R V ST₁.1 ST₁.2) =
          orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V
            (orderedTuplePrefixRemainderPair R V ST₂.1 ST₂.2) :=
      congrArg (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V) htail
    rw [orderedTuplePrefixRemainderPair_target_recover hsk R V ST₁.1 ST₁.2,
      orderedTuplePrefixRemainderPair_target_recover hsk R V ST₂.1 ST₂.2]
    rw [hσ, happend]

/-- The fixed-prefix filtered coefficient mass is bounded by the paper's appended-tail mass.

The exact placement multiplicity is `k.descFactorial s`; the displayed `k!` is the weaker
normalization used in the generalized-influence estimate. -/
theorem orderedTuplePairSupport_subset_sum_le_factorial_append
    {s k n : ℕ} (hsk : s ≤ k) (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        (a S T) ^ 2 else 0) ≤
      (Nat.factorial k : ℝ) *
        ∑ IJ : orderedTuplePairRemainder R V,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
  classical
  let full : Type := orderedTuplePairPrefixFiber (s := s) (k := k) (n := n) R V
  let tail : Type := orderedTuplePairRemainder (s := s) (m := k - s) (n := n) R V
  let map : full → (Fin s ↪ Fin k) × tail := fun ST =>
    (orderedTuplePrefixEmbedding R V ST.1 ST.2,
      orderedTuplePrefixRemainderPair R V ST.1 ST.2)
  let f : full → ℝ := fun ST => (a ST.1.1 ST.1.2) ^ 2
  let g : (Fin s ↪ Fin k) × tail → ℝ := fun y =>
    (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V y.2).1
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V y.2).2) ^ 2
  have hsource :
      (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
          (a S T) ^ 2 else 0) = ∑ ST : full, f ST := by
    calc
      (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
            (a S T) ^ 2 else 0) =
          ∑ ST : OrderedTuple k n × OrderedTuple k n,
            if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2 then
              (a ST.1 ST.2) ^ 2 else 0 := by
            exact (Fintype.sum_prod_type'
              (fun S T => if orderedTuplePairSupport R V ⊆
                orderedTuplePairSupport S T then (a S T) ^ 2 else 0)).symm
      _ = ∑ ST ∈ (Finset.univ : Finset (OrderedTuple k n × OrderedTuple k n)).filter
            (fun ST => orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2),
            (a ST.1 ST.2) ^ 2 := by
            rw [← Finset.sum_filter]
      _ = ∑ ST : full, f ST := by
            simpa [full, orderedTuplePairPrefixFiber, f] using
              (Finset.sum_subtype
                ((Finset.univ : Finset (OrderedTuple k n × OrderedTuple k n)).filter
                  (fun ST => orderedTuplePairSupport R V ⊆
                    orderedTuplePairSupport ST.1 ST.2))
                (by intro ST; simp)
                (fun ST => (a ST.1 ST.2) ^ 2))
  have hvalue (ST : full) : f ST = g (map ST) := by
    have hsym := ha
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST.1 ST.2))
      ST.1.1 ST.1.2
    rw [orderedTuplePrefixRemainderPair_source_canonical hsk R V ST.1 ST.2,
      orderedTuplePrefixRemainderPair_target_canonical hsk R V ST.1 ST.2] at hsym
    simpa [f, g, map] using congrArg (fun z : ℝ => z ^ 2) hsym.symm
  have hmap : Function.Injective map := by
    simpa [map, full, tail] using orderedTuplePrefixPair_map_injective hsk R V
  let g' : (Fin s ↪ Fin k) × tail → ℝ := fun y =>
    if y ∈ Set.range map then g y else 0
  have hsum : ∑ ST : full, f ST = ∑ y, g' y := by
    refine Fintype.sum_of_injective map hmap f g' ?_ ?_
    · intro y hy
      change (if y ∈ Set.range map then g y else 0) = 0
      rw [ite_eq_right hy]
    · intro ST
      change f ST = if map ST ∈ Set.range map then g (map ST) else 0
      rw [ite_eq_left ⟨ST, rfl⟩]
      exact hvalue ST
  have hnonneg : ∀ y, 0 ≤ g y := by
    intro y
    exact sq_nonneg _
  have hpoint : ∀ y, g' y ≤ g y := by
    intro y
    change (if y ∈ Set.range map then g y else 0) ≤ g y
    by_cases hy : y ∈ Set.range map
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy]
      exact hnonneg y
  have hle : (∑ y, g' y) ≤ ∑ y, g y :=
    Finset.sum_le_sum fun y _ => hpoint y
  have htarget :
      (∑ y : (Fin s ↪ Fin k) × tail, g y) =
        (Fintype.card (Fin s ↪ Fin k) : ℝ) *
          ∑ IJ : tail,
            (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [g, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hcard : Fintype.card (Fin s ↪ Fin k) ≤ Nat.factorial k := by
    rw [Fintype.card_embedding_eq]
    simpa [Fintype.card_fin] using
      (show k.descFactorial s ≤ k.factorial from
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq
          (Nat.factorial_mul_descFactorial hsk))
  have htailnonneg :
      0 ≤ ∑ IJ : tail,
        (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
    exact Finset.sum_nonneg fun IJ _ => sq_nonneg _
  have hcardReal : (Fintype.card (Fin s ↪ Fin k) : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast hcard
  calc
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
          (a S T) ^ 2 else 0) = ∑ ST : full, f ST := hsource
    _ = ∑ y, g' y := hsum
    _ ≤ ∑ y, g y := hle
    _ = (Fintype.card (Fin s ↪ Fin k) : ℝ) *
        ∑ IJ : tail,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := htarget
    _ ≤ (Nat.factorial k : ℝ) *
        ∑ IJ : tail,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 :=
      mul_le_mul_of_nonneg_right hcardReal htailnonneg

/-! ### Analytic-influence suffix bound -/

/-- Bound one generalized influence of the p-biased lift by the homogeneous suffix mass.

The support-fiber Cauchy--Schwarz step contributes `p * (1 - p)`, and the final weakening to
`p` is the scalar normalization used when this estimate is inserted into the paper's
p-biased fourth-moment inequality. -/
theorem cubeGeneralizedInfluence_symmetricGroupPBiasedLift_le_factorial_sq_mul_p_pow_remainder
    {s k n : ℕ} (hsk : s ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a)
        (orderedTuplePairSupport R V) ≤
      (Nat.factorial k : ℝ) ^ 2 * p ^ k *
        ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
  classical
  let Q₀ := orderedTuplePairSupport R V
  have hfiber :
      cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q₀ =
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then
            (∑ ST ∈ orderedTuplePairSupportFiber U,
              Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2
          else 0 := by
    rw [cubeGeneralizedInfluence_symmetricGroupPBiasedLift_eq_support_sum
      p hp0 hp1 a Q₀]
    apply Finset.sum_congr rfl
    intro U hU
    by_cases hQU : Q₀ ⊆ U
    · simp only [ite_eq_left hQU]
      rw [orderedTuplePairSupportFiber_sum_eq_nested
        (a := fun S T => Real.sqrt (p * (1 - p)) ^ k * a S T) U]
    · simp [hQU]
  have haggregate := orderedTuplePairSupportFiber_subset_weighted_sq_sum_le_factorial
    p (le_of_lt hp0) (le_of_lt hp1) a Q₀
  have hprefix := orderedTuplePairSupport_subset_sum_le_factorial_append hsk a ha R V
  have htailnonneg :
      0 ≤ ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
        (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
    exact Finset.sum_nonneg fun IJ _ => sq_nonneg _
  have hqnonneg : 0 ≤ p * (1 - p) :=
    mul_nonneg (le_of_lt hp0) (le_of_lt (sub_pos.mpr hp1))
  have hqle : p * (1 - p) ≤ p := by
    nlinarith [sq_nonneg p]
  have hpow : (p * (1 - p)) ^ k ≤ p ^ k :=
    pow_le_pow_left₀ hqnonneg hqle k
  have hfactorialnonneg : 0 ≤ (Nat.factorial k : ℝ) := by
    positivity
  have hcoefficientnonneg :
      0 ≤ (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k :=
    mul_nonneg hfactorialnonneg (pow_nonneg hqnonneg k)
  calc
    cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q₀ =
        ∑ U : Finset (Fin (n * n)),
          if Q₀ ⊆ U then
            (∑ ST ∈ orderedTuplePairSupportFiber U,
              Real.sqrt (p * (1 - p)) ^ k * a ST.1 ST.2) ^ 2
          else 0 := hfiber
    _ ≤ (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if Q₀ ⊆ orderedTuplePairSupport S T then (a S T) ^ 2 else 0 := haggregate
    _ ≤ (Nat.factorial k : ℝ) * (p * (1 - p)) ^ k *
        ((Nat.factorial k : ℝ) *
          ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
            (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
                (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hprefix hcoefficientnonneg
    _ = (Nat.factorial k : ℝ) ^ 2 * (p * (1 - p)) ^ k *
        ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
          ring
    _ ≤ (Nat.factorial k : ℝ) ^ 2 * p ^ k *
        ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
          · exact htailnonneg

/-! ### Fixed-degree analytic influence comparison -/

/-- Claim 6.11 of Filmus–Kindler–Lifshitz–Minzer in fixed degree `k`: the generalized
influences of the lift are bounded by the analytic influences of the coefficients.

For a coordinate-symmetric coefficient array `a` and `p = 1 / n`, the generalized influence of
the p-biased lift at the support of a prefix pair
`(R, V)` is at most `(k!)² / n^k` times the squared coefficient mass of the full pairs extending
`(R, V)`, the homogeneous degree-`k` contribution to the analytic influence of the coefficient
array. -/
theorem cubeGeneralizedInfluence_symmetricGroupPBiasedLift_gen_inf_upper
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    cubeGeneralizedInfluence (1 / (n : ℝ))
        (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
        (orderedTuplePairSupport R V) ≤
      (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k *
        ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
          (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
              (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
  have hp0 : 0 < (1 / (n : ℝ)) := by
    positivity
  have hp1 : (1 / (n : ℝ)) < 1 := by
    have hnR : (1 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le (by decide) hn)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
    norm_num at hnR ⊢
    exact hnR
  have hbound :=
    cubeGeneralizedInfluence_symmetricGroupPBiasedLift_le_factorial_sq_mul_p_pow_remainder
      hsk (1 / (n : ℝ)) hp0 hp1 a ha R V
  calc
    cubeGeneralizedInfluence (1 / (n : ℝ))
        (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
        (orderedTuplePairSupport R V) ≤
        (Nat.factorial k : ℝ) ^ 2 * (1 / (n : ℝ)) ^ k *
          ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
            (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
                (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := hbound
    _ = (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k *
          ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
            (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
                (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2) ^ 2 := by
      rw [one_div, inv_pow]
      ring

end
end Slice.SymmetricGroup
