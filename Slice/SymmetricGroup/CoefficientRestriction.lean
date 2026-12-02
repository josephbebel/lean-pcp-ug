import Slice.SymmetricGroup.AnalyticContraction

/-!
# Coefficient restrictions to the unused coordinates

Fix source and target prefixes `R, V` of length `s`. The restriction
`coefficientRestriction a R V` of a coefficient array `a` of degree `s + t` on `S_n` is the array
of degree `t` on `S_{n-s}` given by `(P, Q) ↦ a(R ++ P, V ++ Q)`, where the tails `P, Q` are
read in the unused coordinates through the increasing embeddings `Fin (n-s) ≃ Fin n \ image R`
(`orderedTupleComplementEquiv`). Every injective tail is indexed, so no coefficient is projected
or averaged.

The source and target zero sums and simultaneous coordinate symmetry pass to the restriction
(`isNormalizedArray_coefficientRestriction`). Reindexing the tails expresses the layer `t` of
the analytic influence `I^A_{R,V}` exactly through the coefficient mass of the restriction,
with the factor `((n-s)/n)^t` (`permAnalyticInfluenceLayer_eq_coefficientRestriction_mass`).
The analytic influence is that of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the
symmetric group*, §6.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
open AnalyticContraction
noncomputable section

/-- `orderedTupleInsertAt r S i` inserts `i` at position `r`, as `Fin.insertNth` does. -/
theorem orderedTupleInsertAt_val_eq_insertNth {k n : ℕ} (r : Fin (k+1))
    (S : OrderedTuple k n) (i : {i : Fin n // i∉univ.image S.1}) :
    (orderedTupleInsertAt r S i).1=r.insertNth i.val S.1 := by
  funext q
  by_cases hq : q=r
  · subst q
    simp [orderedTupleInsertAt,orderedTupleReindex,orderedTupleCons]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hq
    simp [orderedTupleInsertAt,orderedTupleReindex,orderedTupleCons]

/-- If every raw source sum `∑_i rawCoefficient a (update S r i) T` vanishes (with collision
values counted as zero), then `a` satisfies the source normalization relations
`IsSourceNormalized`. -/
theorem isSourceNormalized_of_raw_update_zero {k n : ℕ} (a : CoefficientArray (k+1) n)
    (hzero : ∀ (r : Fin (k+1)) (S T : Fin (k+1) → Fin n),
      (∑ i : Fin n, rawCoefficient a (Function.update S r i) T)=0) :
    IsSourceNormalized a := by
  classical
  intro r S T
  let base : Fin (k+1) → Fin n := r.insertNth (T.1 0) S.1
  have hgood (i : {i : Fin n // i∉univ.image S.1}) :
      rawCoefficient a (Function.update base r i.val) T.1 =
        a (orderedTupleInsertAt r S i) T := by
    have heq : Function.update base r i.val=(orderedTupleInsertAt r S i).1 := by
      rw [orderedTupleInsertAt_val_eq_insertNth]
      simpa only [base] using (Fin.update_insertNth (α := fun _ : Fin (k+1) => Fin n) r (T.1 0) i.val S.1)
    rw [heq]
    simp only [rawCoefficient,dite_eq_left (orderedTupleInsertAt r S i).2,dite_eq_left T.2]
    rfl
  have hbad (i : Fin n) (hi : i∈univ.image S.1) :
      rawCoefficient a (Function.update base r i) T.1=0 := by
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    have hnot : ¬Function.Injective (Function.update base r i) := by
      intro hinj
      apply Fin.succAbove_ne r j
      apply hinj
      simp only [base,Fin.update_insertNth,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      exact hj
    simp only [rawCoefficient,dite_eq_right hnot]
  calc
    _=∑ i : {i : Fin n // i∉univ.image S.1},
        rawCoefficient a (Function.update base r i.val) T.1 :=
      sum_congr rfl (fun i _ => (hgood i).symm)
    _=∑ i∈univ.filter (fun i => i∉univ.image S.1),
        rawCoefficient a (Function.update base r i) T.1 :=
      (sum_subtype (p := fun i : Fin n => i∉univ.image S.1)
        (univ.filter (fun i => i∉univ.image S.1)) (by intro i; simp)
        (fun i => rawCoefficient a (Function.update base r i) T.1)).symm
    _=∑ i : Fin n, rawCoefficient a (Function.update base r i) T.1 := by
      apply sum_subset (filter_subset _ _)
      intro i hi hnot
      exact hbad i (by simpa using hnot)
    _=0 := hzero r base T.1


/-- The increasing enumeration `Fin (n-s) ≃ Fin n \ image R` of the coordinates not used by
`R`. -/
def orderedTupleComplementEquiv {s n : ℕ} (R : OrderedTuple s n) :
    Fin (n-s) ≃ {i : Fin n // i∉univ.image R.1} := by
  let C : Finset (Fin n) := univ \ univ.image R.1
  have hC : C.card=n-s := by
    dsimp only [C]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_image_of_injective _ R.2,card_univ,Fintype.card_fin,Fintype.card_fin]
  let f : Fin (n-s) → {i : Fin n // i∉univ.image R.1} :=
    fun j => ⟨orderedTupleEmbeddingComplement ⟨R.1,R.2⟩ j,
      orderedTupleEmbeddingComplement_mem ⟨R.1,R.2⟩ j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hh : (f i).val=(f j).val := congrArg (fun z : {i : Fin n // i∉univ.image R.1} => z.val) hij
      exact (orderedTupleEmbeddingComplement ⟨R.1,R.2⟩).injective hh
    · intro i
      have hi : i.val ∈ Set.range (C.orderEmbOfFin hC) := by
        rw [range_orderEmbOfFin]
        exact mem_sdiff.mpr ⟨mem_univ _,i.2⟩
      obtain ⟨j,hj⟩ := hi
      refine ⟨j,Subtype.ext ?_⟩
      exact hj
  exact Equiv.ofBijective f hf

/-- The tuple `R ++ P` of length `s + t`, with the tail `P` read in the coordinates not used by
`R`. -/
def coefficientRestrictionTuple {s t n : ℕ} (R : OrderedTuple s n)
    (P : OrderedTuple t (n-s)) : OrderedTuple (s+t) n :=
  orderedTupleAppend R
    ⟨fun j => orderedTupleEmbeddingComplement ⟨R.1,R.2⟩ (P.1 j),
      (orderedTupleEmbeddingComplement ⟨R.1,R.2⟩).injective.comp P.2⟩
    (fun i j hij => orderedTupleEmbeddingComplement_mem ⟨R.1,R.2⟩ (P.1 j)
      (mem_image.mpr ⟨i,mem_univ i,hij⟩))

/-- The restriction `(P, Q) ↦ a(R ++ P, V ++ Q)` of `a` to the prefixes `R`, `V`, an array of
degree `t` on the `n - s` unused coordinates. -/
def coefficientRestriction {s t n : ℕ} (a : CoefficientArray (s+t) n)
    (R V : OrderedTuple s n) : CoefficientArray t (n-s) :=
  fun P Q => a (coefficientRestrictionTuple R P) (coefficientRestrictionTuple V Q)

theorem coefficientRestriction_append_injective_iff {s t n : ℕ}
    (R : OrderedTuple s n) (P : Fin t → Fin (n-s)) :
    Function.Injective (Fin.append R.1 (fun j => ((orderedTupleComplementEquiv R) (P j)).val)) ↔
      Function.Injective P := by
  constructor
  · intro h i j hij
    apply Fin.natAdd_injective
    apply h
    simpa only [Fin.append_right] using congrArg
      (fun v => ((orderedTupleComplementEquiv R) v).val) hij
  · intro h
    apply Fin.append_injective_iff.mpr
    exact ⟨R.2,(Subtype.val_injective.comp (orderedTupleComplementEquiv R).injective).comp h,
      fun i j hij => ((orderedTupleComplementEquiv R) (P j)).2 (mem_image.mpr ⟨i,mem_univ i,hij⟩)⟩

theorem rawCoefficient_coefficientRestriction {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (R V : OrderedTuple s n)
    (P Q : Fin t → Fin (n-s)) :
    rawCoefficient (coefficientRestriction a R V) P Q =
      rawCoefficient a (Fin.append R.1 (fun j => ((orderedTupleComplementEquiv R) (P j)).val))
        (Fin.append V.1 (fun j => ((orderedTupleComplementEquiv V) (Q j)).val)) := by
  by_cases hP : Function.Injective P <;> by_cases hQ : Function.Injective Q
  · simp only [rawCoefficient,dite_eq_left hP,dite_eq_left hQ,
      dite_eq_left ((coefficientRestriction_append_injective_iff R P).mpr hP),
      dite_eq_left ((coefficientRestriction_append_injective_iff V Q).mpr hQ)]
    rfl
  · simp only [rawCoefficient,dite_eq_left hP,dite_eq_right hQ,
      dite_eq_left ((coefficientRestriction_append_injective_iff R P).mpr hP),
      dite_eq_right (fun h => hQ ((coefficientRestriction_append_injective_iff V Q).mp h))]
  · simp only [rawCoefficient,dite_eq_right hP,
      dite_eq_right (fun h => hP ((coefficientRestriction_append_injective_iff R P).mp h))]
  · simp only [rawCoefficient,dite_eq_right hP,
      dite_eq_right (fun h => hP ((coefficientRestriction_append_injective_iff R P).mp h))]


theorem coefficientRestriction_append_update {s t n : ℕ}
    (R : OrderedTuple s n) (P : Fin (t+1) → Fin (n-s)) (r : Fin (t+1)) (i : Fin (n-s)) :
    Fin.append R.1 (fun j => ((orderedTupleComplementEquiv R) (Function.update P r i j)).val) =
      Function.update (Fin.append R.1 (fun j => ((orderedTupleComplementEquiv R) (P j)).val))
        (Fin.natAdd s r) ((orderedTupleComplementEquiv R) i).val := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have hne : Fin.castAdd (t+1) j≠Fin.natAdd s r := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    simp only [Fin.append_left,Function.update_of_ne hne]
  · by_cases hj : j=r
    · subst j
      simp only [Function.update_self,Fin.append_right]
    · have hne : Fin.natAdd s j≠Fin.natAdd s r :=
        fun hh => hj (Fin.natAdd_injective (t+1) s hh)
      simp only [Fin.append_right,Function.update_of_ne hj,Function.update_of_ne hne]

theorem isSourceNormalized_coefficientRestriction {s t n : ℕ}
    (a : CoefficientArray (s+(t+1)) n) (ha : IsSourceNormalized a)
    (R V : OrderedTuple s n) : IsSourceNormalized (coefficientRestriction a R V) := by
  classical
  apply isSourceNormalized_of_raw_update_zero
  intro r P Q
  let U := Fin.append R.1 (fun j => ((orderedTupleComplementEquiv R) (P j)).val)
  let W := Fin.append V.1 (fun j => ((orderedTupleComplementEquiv V) (Q j)).val)
  let g := fun i : Fin n => rawCoefficient a (Function.update U (Fin.natAdd s r) i) W
  have hbad (i : Fin n) (hi : i∈univ.image R.1) : g i=0 := by
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    have hne : Fin.castAdd (t+1) j≠Fin.natAdd s r := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    have hnot : ¬Function.Injective (Function.update U (Fin.natAdd s r) i) := by
      intro hh
      apply hne
      apply hh
      simp only [Function.update_of_ne hne,Function.update_self,U,Fin.append_left]
      exact hj
    simp only [g,rawCoefficient,dite_eq_right hnot]
  simp_rw [rawCoefficient_coefficientRestriction,coefficientRestriction_append_update]
  change (∑ i : Fin (n-s),g ((orderedTupleComplementEquiv R) i).val)=0
  calc
    _=∑ i : {i : Fin n // i∉univ.image R.1},g i.val := by
      apply Fintype.sum_equiv (orderedTupleComplementEquiv R)
      intro i
      rfl
    _=∑ i∈univ.filter (fun i => i∉univ.image R.1),g i :=
      (sum_subtype (p := fun i : Fin n => i∉univ.image R.1)
        (univ.filter (fun i => i∉univ.image R.1)) (by intro i; simp) g).symm
    _=∑ i : Fin n,g i := by
      apply sum_subset (filter_subset _ _)
      intro i hi hnot
      exact hbad i (by simpa using hnot)
    _=0 := sum_rawCoefficient_source_update a ha (Fin.natAdd s r) U W

theorem isTargetNormalized_coefficientRestriction {s t n : ℕ}
    (a : CoefficientArray (s+(t+1)) n) (ha : IsTargetNormalized a)
    (R V : OrderedTuple s n) : IsTargetNormalized (coefficientRestriction a R V) := by
  have htranspose : IsSourceNormalized (fun U W => a W U) := fun r U W => ha r W U
  have hh := isSourceNormalized_coefficientRestriction (fun U W => a W U) htranspose V R
  intro r P Q
  exact hh r Q P


theorem isCoordinateSymmetric_coefficientRestriction {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a)
    (R V : OrderedTuple s n) : IsCoordinateSymmetric (coefficientRestriction a R V) := by
  intro σ P Q
  let τ : Equiv.Perm (Fin (s+t)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin s)) σ).trans finSumFinEquiv)
  have htuple (S : OrderedTuple s n) (U : OrderedTuple t (n-s)) :
      coefficientRestrictionTuple S (orderedTupleReindex σ U) =
        orderedTupleReindex τ (coefficientRestrictionTuple S U) := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [coefficientRestrictionTuple,orderedTupleAppend,orderedTupleReindex,τ]
    · simp [coefficientRestrictionTuple,orderedTupleAppend,orderedTupleReindex,τ]
  dsimp only [coefficientRestriction]
  rw [htuple,htuple]
  exact ha τ _ _

/-- The restriction of a normalized array is a normalized array on `Fin (n-s)`, including in
degree zero. -/
theorem isNormalizedArray_coefficientRestriction {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsNormalizedArray (s+t) a)
    (R V : OrderedTuple s n) : IsNormalizedArray t (coefficientRestriction a R V) := by
  cases t with
  | zero => trivial
  | succ t =>
    have hh : IsNormalizedRepresentation a := ha
    exact ⟨isSourceNormalized_coefficientRestriction a hh.source R V,
      isTargetNormalized_coefficientRestriction a hh.target R V,
      isCoordinateSymmetric_coefficientRestriction a hh.coordinateSymmetric R V⟩


/-- Tails `P` of length `t` on `Fin (n-s)` correspond to the injective tuples of length `t` on
`Fin n` avoiding the image of `R`. -/
def coefficientRestrictionTailEquiv {s t n : ℕ} (R : OrderedTuple s n) :
    OrderedTuple t (n-s) ≃ {P : OrderedTuple t n // ∀ i j, R.1 i≠P.1 j} where
  toFun P :=
    ⟨⟨fun j => ((orderedTupleComplementEquiv R) (P.1 j)).val,
      (Subtype.val_injective.comp (orderedTupleComplementEquiv R).injective).comp P.2⟩,
      fun i j hij => ((orderedTupleComplementEquiv R) (P.1 j)).2
        (mem_image.mpr ⟨i,mem_univ i,hij⟩)⟩
  invFun P :=
    ⟨fun j => (orderedTupleComplementEquiv R).symm ⟨P.1.1 j,by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact P.2 i j hi⟩,by
      intro i j hij
      apply P.1.2
      have hh := congrArg (fun v => ((orderedTupleComplementEquiv R) v).val) hij
      simpa only [Equiv.apply_symm_apply] using hh⟩
  left_inv P := by
    apply Subtype.ext
    funext j
    simp only [Subtype.coe_eta,Equiv.symm_apply_apply]
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp only [Equiv.apply_symm_apply]

/-- Pairs of tails on `Fin (n-s)` correspond to the remainder pairs
`orderedTuplePairRemainder R V` summed over in the analytic influence. -/
def coefficientRestrictionRemainderEquiv {s t n : ℕ} (R V : OrderedTuple s n) :
    (OrderedTuple t (n-s) × OrderedTuple t (n-s)) ≃ orderedTuplePairRemainder (m := t) R V where
  toFun PQ :=
    ⟨((coefficientRestrictionTailEquiv R PQ.1).1,(coefficientRestrictionTailEquiv V PQ.2).1),
      (coefficientRestrictionTailEquiv R PQ.1).2,(coefficientRestrictionTailEquiv V PQ.2).2⟩
  invFun IJ :=
    ((coefficientRestrictionTailEquiv R).symm ⟨IJ.1.1,IJ.2.1⟩,
      (coefficientRestrictionTailEquiv V).symm ⟨IJ.1.2,IJ.2.2⟩)
  left_inv PQ := by
    apply Prod.ext <;> simp only [Subtype.coe_eta,Equiv.symm_apply_apply]
  right_inv IJ := by
    apply Subtype.ext
    apply Prod.ext <;> simp only [Equiv.apply_symm_apply]

theorem coefficientRestrictionRemainderEquiv_append {s t n : ℕ} (R V : OrderedTuple s n)
    (P Q : OrderedTuple t (n-s)) :
    orderedTuplePairRemainderAppend rfl R V (coefficientRestrictionRemainderEquiv R V (P,Q)) =
      (coefficientRestrictionTuple R P,coefficientRestrictionTuple V Q) := by
  rfl

theorem permAnalyticInfluenceLayer_coefficientRestriction_sum {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer (Nat.le_add_right s t) a R V =
      (Nat.factorial (s+t):ℝ)^2/(n:ℝ)^t *
        ∑ P : OrderedTuple t (n-s),∑ Q : OrderedTuple t (n-s),
          (coefficientRestriction a R V P Q)^2 := by
  unfold permAnalyticInfluenceLayer
  simp only [Nat.add_sub_cancel_left]
  have hsum : (∑ P : OrderedTuple t (n-s),∑ Q : OrderedTuple t (n-s),
      (coefficientRestriction a R V P Q)^2) =
      ∑ IJ : orderedTuplePairRemainder (m := t) R V,
        (a (orderedTuplePairRemainderAppend rfl R V IJ).1
          (orderedTuplePairRemainderAppend rfl R V IJ).2)^2 := by
    rw [← Fintype.sum_prod_type
      (fun PQ : OrderedTuple t (n-s) × OrderedTuple t (n-s) =>
        (coefficientRestriction a R V PQ.1 PQ.2)^2)]
    apply Fintype.sum_equiv (coefficientRestrictionRemainderEquiv R V)
    rintro ⟨P,Q⟩
    rw [coefficientRestrictionRemainderEquiv_append]
    rfl
  have htransport (m : ℕ) (hm : m=t) (hkm : s+m=s+t)
      (IJ : orderedTuplePairRemainder (m := m) R V) :
      orderedTuplePairRemainderAppend hkm R V IJ =
        orderedTuplePairRemainderAppend rfl R V
          ((Equiv.cast (congrArg (fun j => orderedTuplePairRemainder (m := j) R V) hm)) IJ) := by
    subst m
    rfl
  have hsumcast :
      (∑ IJ : orderedTuplePairRemainder (m := s+t-s) R V,
        (a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le (Nat.le_add_right s t)) R V IJ).1
          (orderedTuplePairRemainderAppend (Nat.add_sub_of_le (Nat.le_add_right s t)) R V IJ).2)^2) =
        ∑ IJ : orderedTuplePairRemainder (m := t) R V,
          (a (orderedTuplePairRemainderAppend rfl R V IJ).1
            (orderedTuplePairRemainderAppend rfl R V IJ).2)^2 := by
    apply Fintype.sum_equiv (Equiv.cast (congrArg
      (fun j => orderedTuplePairRemainder (m := j) R V) (Nat.add_sub_cancel_left s t)))
    intro IJ
    rw [htransport (s+t-s) (Nat.add_sub_cancel_left s t)
      (Nat.add_sub_of_le (Nat.le_add_right s t)) IJ]
  exact congrArg (fun x : ℝ => (Nat.factorial (s+t):ℝ)^2/(n:ℝ)^t*x) (hsumcast.trans hsum.symm)


/-- For `s < n`, layer `t` of the analytic influence at `(R, V)` equals
`((s+t)!/t!)² · ((n-s)/n)^t · (t!²/(n-s)^t) · ∑_{P,Q} (coefficientRestriction a R V P Q)²`. -/
theorem permAnalyticInfluenceLayer_eq_coefficientRestriction_mass {s t n : ℕ}
    (hn : s<n) (a : CoefficientArray (s+t) n) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer (Nat.le_add_right s t) a R V =
      ((Nat.factorial (s+t):ℝ)/(Nat.factorial t:ℝ))^2 *
        (((n-s:ℕ):ℝ)/(n:ℝ))^t *
          ((Nat.factorial t:ℝ)^2/((n-s:ℕ):ℝ)^t *
            ∑ P : OrderedTuple t (n-s),∑ Q : OrderedTuple t (n-s),
              (coefficientRestriction a R V P Q)^2) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hm0 : ((n-s:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : n-s≠0)
  have hf0 : (Nat.factorial t:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero t
  rw [permAnalyticInfluenceLayer_coefficientRestriction_sum,div_pow,div_pow]
  field_simp

/-- For `s < n`, layer `t` of the analytic influence at `(R, V)` is at most
`((s+t)!/t!)² · (t!²/(n-s)^t) · ∑_{P,Q} (coefficientRestriction a R V P Q)²`, since
`((n-s)/n)^t ≤ 1`. -/
theorem permAnalyticInfluenceLayer_le_coefficientRestriction_mass {s t n : ℕ}
    (hn : s<n) (a : CoefficientArray (s+t) n) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer (Nat.le_add_right s t) a R V ≤
      ((Nat.factorial (s+t):ℝ)/(Nat.factorial t:ℝ))^2 *
        ((Nat.factorial t:ℝ)^2/((n-s:ℕ):ℝ)^t *
          ∑ P : OrderedTuple t (n-s),∑ Q : OrderedTuple t (n-s),
            (coefficientRestriction a R V P Q)^2) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hratio0 : (0:ℝ)≤((n-s:ℕ):ℝ)/(n:ℝ) := by positivity
  have hratio1 : ((n-s:ℕ):ℝ)/(n:ℝ)≤1 := by
    apply (div_le_one hn0).mpr
    exact_mod_cast Nat.sub_le n s
  have hp := pow_le_one₀ hratio0 hratio1 (n := t)
  have hmass : (0:ℝ)≤(Nat.factorial t:ℝ)^2/((n-s:ℕ):ℝ)^t *
      ∑ P : OrderedTuple t (n-s),∑ Q : OrderedTuple t (n-s),
        (coefficientRestriction a R V P Q)^2 := by positivity
  rw [permAnalyticInfluenceLayer_eq_coefficientRestriction_mass hn]
  simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp hmass)
    (sq_nonneg ((Nat.factorial (s+t):ℝ)/(Nat.factorial t:ℝ)))

end
end Slice.SymmetricGroup
