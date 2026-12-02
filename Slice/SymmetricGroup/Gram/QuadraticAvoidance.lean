import Slice.SymmetricGroup.Gram.LinearPrefix
import Slice.SymmetricGroup.DegreeTwo.Conditional

/-!
# The linear layer of a quadratic avoiding array

For a normalized array `a` and a prefix pair `R, V` of size `s`, source and target normalization
turn a sum over one source and one target coordinate on the complements of `R` and `V` into the
corresponding sum over the prefixes themselves (`sum_complement_prefix_eq_neg`,
`normalized_raw_update_prefix_complements`, `coefficientAvoidance_coordinate_marginal`). Since the
resulting coefficients are distinct coefficients of `a`, Cauchy–Schwarz bounds the squared mass of
these marginals by `s²` times the coefficient mass of `a`
(`coefficientAvoidance_coordinate_marginal_mass_le`); this holds for every choice of the source and
target coordinate, including crossed ones.

In degree two this bounds the pairing of the avoiding quadratic function
`coefficientRepresentation (coefficientAvoidance a R V)` with every linear statistic
`π ↦ ∑_i B i (π i)` whose matrix `B` has zero row and column sums
(`coefficientAvoidance_quadratic_linear_pairing_sq_le`). Consequently, when `4 ≤ n - s` and
`s ≤ n - s`, the degree-one layer of a layered normalized representation of the avoiding
quadratic function has second moment at most `256 s²` times that of `coefficientRepresentation a`
(`exists_quadratic_avoidance_linear_layer_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `∑_i f i = 0`, the sum of `f` over the complement of the image of `R` is minus its sum over
that image. -/
theorem sum_complement_prefix_eq_neg {s n : ℕ}
    (R : OrderedTuple s n) (f : Fin n → ℝ) (hf : ∑ i, f i=0) :
    (∑ i : Fin (n-s), f ((orderedTupleComplementEquiv R) i).val) =
      -∑ i : Fin s, f (R.val i) := by
  classical
  have hsub :
      (∑ i : Fin (n-s), f ((orderedTupleComplementEquiv R) i).val) =
        ∑ i ∈ (univ.image R.val)ᶜ, f i := by
    calc
      _ = ∑ i : {i : Fin n // i∉univ.image R.val}, f i.val :=
        (orderedTupleComplementEquiv R).sum_comp (fun i => f i.val)
      _ = _ := (sum_subtype (p := fun i : Fin n => i∉univ.image R.val)
        ((univ.image R.val)ᶜ) (by intro i; simp) f).symm
  rw [hsub]
  have hsum := sum_compl_add_sum (univ.image R.val) f
  rw [hf,sum_image] at hsum
  · linarith
  · intro i hi j hj hij
    exact R.property hij

/-- For normalized `a`, summing `raw a` over the values of source coordinate `r` and target
coordinate `t` in the complements of `R` and `V` gives the same total as summing over the values
in `R` and `V`. -/
theorem normalized_raw_update_prefix_complements {s d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a)
    (r t : Fin d) (S T : Fin d → Fin n) (R V : OrderedTuple s n) :
    (∑ i : Fin (n-s), ∑ j : Fin (n-s),
      rawCoefficient a
        (Function.update S r ((orderedTupleComplementEquiv R) i).val)
        (Function.update T t ((orderedTupleComplementEquiv V) j).val)) =
      ∑ i : Fin s, ∑ j : Fin s,
        rawCoefficient a (Function.update S r (R.val i)) (Function.update T t (V.val j)) := by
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
  simp_rw [sum_complement_prefix_eq_neg R _ (hrow _)]
  rw [sum_neg_distrib,sum_comm]
  have hj (i : Fin s) :
      (∑ j : Fin (n-s), rawCoefficient a (Function.update S r (R.val i))
        (Function.update T t ((orderedTupleComplementEquiv V) j).val)) =
      -∑ j : Fin s, rawCoefficient a (Function.update S r (R.val i)) (Function.update T t (V.val j)) :=
    sum_complement_prefix_eq_neg V _ (hcol _)
  simp_rw [hj]
  rw [sum_neg_distrib,neg_neg]

/-- For normalized `a` of degree `k + 1`, the sum of the raw coefficients of
`coefficientAvoidance a R V` over the values `i, j` of source coordinate `r` and target coordinate
`t` equals the sum, over `i, j : Fin s`, of the raw coefficients of `a` with those coordinates set
to `R i` and `V j` and the others placed on the complements. -/
theorem coefficientAvoidance_coordinate_marginal {s k n : ℕ}
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a)
    (R V : OrderedTuple s n) (r t : Fin (k+1)) (P Q : Fin k → Fin (n-s)) :
    (∑ i : Fin (n-s), ∑ j : Fin (n-s),
      rawCoefficient (coefficientAvoidance a R V) (r.insertNth i P) (t.insertNth j Q)) =
      ∑ i : Fin s, ∑ j : Fin s,
        rawCoefficient a
          (r.insertNth (R.val i) (fun q => ((orderedTupleComplementEquiv R) (P q)).val))
          (t.insertNth (V.val j) (fun q => ((orderedTupleComplementEquiv V) (Q q)).val)) := by
  classical
  by_cases hn : n=0
  · subst n
    have hs : s=0 := by
      have h := Fintype.card_le_of_injective R.val R.property
      simp only [Fintype.card_fin] at h
      omega
    subst s
    simp
  let z : Fin n := ⟨0,by omega⟩
  let U : Fin (k+1) → Fin n := r.insertNth z (fun q => ((orderedTupleComplementEquiv R) (P q)).val)
  let W : Fin (k+1) → Fin n := t.insertNth z (fun q => ((orderedTupleComplementEquiv V) (Q q)).val)
  have hmap (A : OrderedTuple s n) (q0 : Fin (k+1)) (Z : Fin k → Fin (n-s)) (i : Fin (n-s)) :
      (fun q : Fin (k+1) => ((orderedTupleComplementEquiv A) ((q0.insertNth i Z : Fin (k+1) → Fin (n-s)) q)).val) =
        q0.insertNth ((orderedTupleComplementEquiv A) i).val
          (fun q => ((orderedTupleComplementEquiv A) (Z q)).val) := by
    funext q
    refine Fin.succAboveCases q0 ?_ (fun q => ?_) q <;> simp
  have hupdate (q0 : Fin (k+1)) (Z : Fin k → Fin n) (x : Fin n) :
      Function.update (q0.insertNth z Z : Fin (k+1) → Fin n) q0 x = q0.insertNth x Z :=
    Fin.update_insertNth (α := fun _ : Fin (k+1) => Fin n) q0 z x Z
  have h := normalized_raw_update_prefix_complements a ha r t U W R V
  simp_rw [U,W,hupdate] at h
  simp_rw [rawCoefficient_coefficientAvoidance,hmap]
  exact h

/-- For normalized `a` of degree `k + 1` and coordinates `r, t`, the sum over `P, Q` of the squared
marginals `∑_{i,j} raw (coefficientAvoidance a R V) (r.insertNth i P, t.insertNth j Q)` is at most
`s² ‖a‖²`. -/
theorem coefficientAvoidance_coordinate_marginal_mass_le {s k n : ℕ}
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a)
    (R V : OrderedTuple s n) (r t : Fin (k+1)) :
    (∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
      (∑ i : Fin (n-s), ∑ j : Fin (n-s),
        rawCoefficient (coefficientAvoidance a R V) (r.insertNth i P.val) (t.insertNth j Q.val))^2) ≤
      (s : ℝ)^2*∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2 := by
  classical
  let tail (A : OrderedTuple s n) (P : OrderedTuple k (n-s)) : OrderedTuple k n :=
    ⟨fun q => ((orderedTupleComplementEquiv A) (P.val q)).val,
      Subtype.val_injective.comp ((orderedTupleComplementEquiv A).injective.comp P.property)⟩
  have hnot (A : OrderedTuple s n) (P : OrderedTuple k (n-s)) (i : Fin s) :
      A.val i ∉ univ.image (tail A P).val := by
    rintro hi
    obtain ⟨q,hq,heq⟩ := mem_image.mp hi
    exact ((orderedTupleComplementEquiv A) (P.val q)).property
      (mem_image.mpr ⟨i,mem_univ _,heq.symm⟩)
  let lift (A : OrderedTuple s n) (q0 : Fin (k+1)) (P : OrderedTuple k (n-s))
      (i : Fin s) : OrderedTuple (k+1) n := orderedTupleInsertAt q0 (tail A P) ⟨A.val i,hnot A P i⟩
  have hval (A : OrderedTuple s n) (q0 : Fin (k+1)) (P : OrderedTuple k (n-s)) (i : Fin s) :
      (lift A q0 P i).val = q0.insertNth (A.val i) (fun q => ((orderedTupleComplementEquiv A) (P.val q)).val) :=
    orderedTupleInsertAt_val_eq_insertNth q0 (tail A P) ⟨A.val i,hnot A P i⟩
  have hlift (A : OrderedTuple s n) (q0 : Fin (k+1)) :
      Function.Injective (fun x : OrderedTuple k (n-s) × Fin s => lift A q0 x.1 x.2) := by
    intro x y h
    apply Prod.ext
    · apply Subtype.ext
      funext q
      apply (orderedTupleComplementEquiv A).injective
      apply Subtype.ext
      have hh := congrArg (fun Z : OrderedTuple (k+1) n => Z.val (q0.succAbove q)) h
      simpa only [hval,Fin.insertNth_apply_succAbove] using hh
    · apply A.property
      have hh := congrArg (fun Z : OrderedTuple (k+1) n => Z.val q0) h
      simpa only [hval,Fin.insertNth_apply_same] using hh
  have hraw (P Q : OrderedTuple k (n-s)) (i j : Fin s) :
      rawCoefficient a
        (r.insertNth (R.val i) (fun q => ((orderedTupleComplementEquiv R) (P.val q)).val))
        (t.insertNth (V.val j) (fun q => ((orderedTupleComplementEquiv V) (Q.val q)).val)) =
      a (lift R r P i) (lift V t Q j) := by
    rw [← hval,← hval]
    simp only [rawCoefficient,dite_eq_left (lift R r P i).property,dite_eq_left (lift V t Q j).property]
    rfl
  let X := (OrderedTuple k (n-s) × Fin s) × (OrderedTuple k (n-s) × Fin s)
  let Y := OrderedTuple (k+1) n × OrderedTuple (k+1) n
  let f : X → Y := fun x => (lift R r x.1.1 x.1.2,lift V t x.2.1 x.2.2)
  have hinj : Function.Injective f := by
    intro x y h
    exact Prod.ext ((hlift R r) (congrArg Prod.fst h)) ((hlift V t) (congrArg Prod.snd h))
  have hmass : (∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
      ∑ i : Fin s, ∑ j : Fin s, a (lift R r P i) (lift V t Q j)^2) ≤
      ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2 := by
    have hbound : (∑ x : X, a (f x).1 (f x).2^2) ≤ ∑ y : Y, a y.1 y.2^2 :=
      sum_le_sum_of_injOn f (fun x hx y hy hxy => hinj hxy) (subset_univ _)
        (fun x hx => le_rfl) (fun y hy hnot => sq_nonneg _)
    simp only [X,Y,f,Fintype.sum_prod_type] at hbound
    convert hbound using 1
    apply sum_congr rfl
    intro P hP
    rw [sum_comm]
  have hpoint (P Q : OrderedTuple k (n-s)) :
      (∑ i : Fin (n-s), ∑ j : Fin (n-s),
        rawCoefficient (coefficientAvoidance a R V) (r.insertNth i P.val) (t.insertNth j Q.val))^2 ≤
      (s : ℝ)^2*∑ i : Fin s, ∑ j : Fin s, a (lift R r P i) (lift V t Q j)^2 := by
    rw [coefficientAvoidance_coordinate_marginal a ha R V r t P.val Q.val]
    simp_rw [hraw]
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s × Fin s))
      (fun x => a (lift R r P x.1) (lift V t Q x.2)) (fun _ => (1 : ℝ))
    simpa only [mul_one,one_mul,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,Fintype.sum_prod_type,pow_two,mul_comm] using h
  calc
    _ ≤ ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
        (s : ℝ)^2*∑ i : Fin s, ∑ j : Fin s, a (lift R r P i) (lift V t Q j)^2 :=
      sum_le_sum (fun P hP => sum_le_sum (fun Q hQ => hpoint P Q))
    _ = (s : ℝ)^2*(∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
        ∑ i : Fin s, ∑ j : Fin s, a (lift R r P i) (lift V t Q j)^2) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)

/-- A sum over pairs of ordered tuples, weighted by `a`, equals the corresponding sum over all pairs
of maps weighted by `rawCoefficient a`, which vanishes on non-injective maps. -/
theorem raw_coefficient_pair_sum {d n : ℕ} (a : CoefficientArray d n)
    (f : (Fin d → Fin n) → (Fin d → Fin n) → ℝ) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T*f S.val T.val) =
      ∑ S : Fin d → Fin n, ∑ T : Fin d → Fin n, rawCoefficient a S T*f S T := by
  classical
  have htarget (S : OrderedTuple d n) :
      (∑ T : OrderedTuple d n, a S T*f S.val T.val) =
        ∑ T : Fin d → Fin n, rawCoefficient a S.val T*f S.val T := by
    have ht (T : OrderedTuple d n) : a S T*f S.val T.val = rawCoefficient a S.val T.val*f S.val T.val := by
      simp only [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property]
      rfl
    simp_rw [ht]
    change (∑ T : {T : Fin d → Fin n // Function.Injective T}, rawCoefficient a S.val T.val*f S.val T.val) = _
    rw [← sum_subtype (s := (univ : Finset (Fin d → Fin n)).filter Function.Injective)
      (by simp) (fun T => rawCoefficient a S.val T*f S.val T),sum_filter]
    apply sum_congr rfl
    intro T hT
    by_cases hi : Function.Injective T <;> simp [rawCoefficient,hi]
  simp_rw [htarget]
  change (∑ S : {S : Fin d → Fin n // Function.Injective S},
    ∑ T : Fin d → Fin n, rawCoefficient a S.val T*f S.val T) = _
  rw [← sum_subtype (s := (univ : Finset (Fin d → Fin n)).filter Function.Injective)
    (by simp) (fun S => ∑ T : Fin d → Fin n, rawCoefficient a S T*f S T),sum_filter]
  apply sum_congr rfl
  intro S hS
  by_cases hi : Function.Injective S <;> simp [rawCoefficient,hi]

/-- For a degree-two array, the pairing with a test `B` of source coordinate `r.succAbove 0` and
target coordinate `t.succAbove 0` equals the sum over `P, Q` of `B (P 0) (Q 0)` times the marginal
of `raw a` over the values of coordinates `r` and `t`. -/
theorem quadratic_coordinate_marginal_pairing {n : ℕ} (a : CoefficientArray 2 n)
    (r t : Fin 2) (B : Fin n → Fin n → ℝ) :
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
      a S T*B (S.val (r.succAbove 0)) (T.val (t.succAbove 0))) =
      ∑ P : OrderedTuple 1 n, ∑ Q : OrderedTuple 1 n,
        (∑ i : Fin n, ∑ j : Fin n, rawCoefficient a (r.insertNth i P.val) (t.insertNth j Q.val))*
          B (P.val 0) (Q.val 0) := by
  classical
  let E : OrderedTuple 1 n ≃ (Fin 1 → Fin n) :=
    { toFun := Subtype.val
      invFun := fun P => ⟨P,fun i j h => Subsingleton.elim i j⟩
      left_inv := by intro P; rfl
      right_inv := by intro P; rfl }
  rw [raw_coefficient_pair_sum a (fun S T => B (S (r.succAbove 0)) (T (t.succAbove 0)))]
  let hr := Fin.insertNthEquiv (fun _ : Fin 2 => Fin n) r
  let ht := Fin.insertNthEquiv (fun _ : Fin 2 => Fin n) t
  rw [← Equiv.sum_comp hr]
  simp only [hr,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_succAbove]
  conv_lhs => enter [2,i,2,P]; rw [← Equiv.sum_comp ht]
  simp only [ht,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_succAbove]
  rw [sum_comm]
  conv_lhs => enter [2,P,2,i]; rw [sum_comm]
  conv_lhs => enter [2,P]; rw [sum_comm]
  rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro P hP
  rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro Q hQ
  simp only [sum_mul]
  rfl

/-- For normalized `a` of degree two and any coordinates `r, t`, the squared pairing of
`coefficientAvoidance a R V` with a test `B` of the other source and target coordinates is at most
`s² ‖a‖² ‖B‖²`. -/
theorem coefficientAvoidance_quadratic_coordinate_pairing_sq_le {s n : ℕ}
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n)
    (r t : Fin 2) (B : Fin (n-s) → Fin (n-s) → ℝ) :
    (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s),
      coefficientAvoidance a R V S T*B (S.val (r.succAbove 0)) (T.val (t.succAbove 0)))^2 ≤
      (s : ℝ)^2*(∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T^2)*
        ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
  classical
  rw [quadratic_coordinate_marginal_pairing]
  let M (P Q : OrderedTuple 1 (n-s)) : ℝ :=
    ∑ i : Fin (n-s), ∑ j : Fin (n-s),
      rawCoefficient (coefficientAvoidance a R V) (r.insertNth i P.val) (t.insertNth j Q.val)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (OrderedTuple 1 (n-s) × OrderedTuple 1 (n-s)))
    (fun PQ => M PQ.1 PQ.2) (fun PQ => B (PQ.1.val 0) (PQ.2.val 0))
  simp only [Fintype.sum_prod_type] at hcs
  have hmass := coefficientAvoidance_coordinate_marginal_mass_le a ha R V r t
  have hB : (∑ P : OrderedTuple 1 (n-s), ∑ Q : OrderedTuple 1 (n-s), B (P.val 0) (Q.val 0)^2) =
      ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
    simpa only [orderedTupleSingleton] using
      DegreeOneBridge.sum_degreeOne_coefficient_squares (fun P Q => B (P.val 0) (Q.val 0))
  rw [hB] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hmass (by positivity))

/-- For normalized `a` of degree two, `4 ≤ n - s` and a matrix `B` with zero row and column sums,
the squared normalized pairing of the avoiding quadratic function with `π ↦ ∑_i B i (π i)` is at
most `64 s² / ((n-s)² (n-s-1)²) · ‖a‖² ‖B‖²`. -/
theorem coefficientAvoidance_quadratic_linear_pairing_sq_le {s n : ℕ}
    (hn : 4 ≤ n-s) (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
        (∑ i : Fin (n-s), B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (64*(s : ℝ)^2/((n-s : ℕ) : ℝ)^2/((n-s-1 : ℕ) : ℝ)^2)*
        (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T^2)*
          ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
  classical
  let m : ℕ := n-s
  let A : CoefficientArray 2 m := coefficientAvoidance a R V
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i, B i (π i)
  let K (r t : Fin 2) : ℝ :=
    ∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, A S T*B (S.val r) (T.val t)
  let C : ℝ := (s : ℝ)^2*(∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T^2)*
    ∑ i : Fin m, ∑ j : Fin m, B i j^2
  let p : ℝ := (m-2 : ℕ)
  let D : ℝ := (m : ℝ)*(m-1 : ℕ)
  let P : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hp : 1 ≤ p := by dsimp [p,m]; exact_mod_cast (by omega : 1 ≤ n-s-2)
  have hp0 : 0 < p := by linarith
  have hD : 0 < D := by
    dsimp only [D]
    apply mul_pos
    · exact_mod_cast (show 0 < m by dsimp [m]; omega)
    · exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK (r t : Fin 2) : (K r t)^2 ≤ C := by
    let r0 : Fin 2 := if r=0 then 1 else 0
    let t0 : Fin 2 := if t=0 then 1 else 0
    have hr : r0.succAbove 0=r := by fin_cases r <;> decide
    have ht : t0.succAbove 0=t := by fin_cases t <;> decide
    have h := coefficientAvoidance_quadratic_coordinate_pairing_sq_le a ha R V r0 t0 B
    simpa only [hr,ht,K,C,A,m] using h
  have hentry (S T : OrderedTuple 2 m) :
      (∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π) =
        (Nat.factorial (m-2) : ℝ)*(B (S.val 0) (T.val 0)+B (S.val 1) (T.val 1)+
          (B (S.val 0) (T.val 0)+B (S.val 0) (T.val 1)+B (S.val 1) (T.val 0)+B (S.val 1) (T.val 1))/p) := by
    have hs : S.val 0 ≠ S.val 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (S.property h)
    have ht : T.val 0 ≠ T.val 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (T.property h)
    have hiff (π : Equiv.Perm (Fin m)) :
        (∀ q, π (S.val q)=T.val q) ↔ π (S.val 0)=T.val 0 ∧ π (S.val 1)=T.val 1 := by
      constructor
      · intro h; exact ⟨h 0,h 1⟩
      · rintro ⟨h0,h1⟩ q
        fin_cases q <;> assumption
    have h := DegreeTwo.linear_two_edge_conditional_mean (by omega) B hrow hcol
      (S.val 0) (S.val 1) (T.val 0) (T.val 1) hs ht
    apply (div_eq_iff (by positivity : (Nat.factorial (m-2) : ℝ) ≠ 0)).mp at h
    simpa only [permMonomial,hiff,ite_mul,one_mul,zero_mul,mul_comm] using h
  have hexpand : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π) =
      (Nat.factorial (m-2) : ℝ)*(K 0 0+K 1 1+(K 0 0+K 0 1+K 1 0+K 1 1)/p) := by
    calc
      _ = ∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m,
          A S T*∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π := by
        simp only [coefficientRepresentation,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        simp only [mul_assoc,mul_sum]
      _ = _ := by
        simp_rw [hentry]
        calc
          _ = (Nat.factorial (m-2) : ℝ)*(∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m,
              (A S T*B (S.val 0) (T.val 0)+A S T*B (S.val 1) (T.val 1)+
                (A S T*B (S.val 0) (T.val 0)+A S T*B (S.val 0) (T.val 1)+
                  A S T*B (S.val 1) (T.val 0)+A S T*B (S.val 1) (T.val 1))/p)) := by
            simp only [mul_sum]
            apply sum_congr rfl
            intro S hS
            apply sum_congr rfl
            intro T hT
            ring
          _ = _ := by simp only [K,add_div,sum_add_distrib,sum_div]
  have hf : (Nat.factorial m : ℝ) = D*(Nat.factorial (m-2) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 2) (by dsimp [m]; omega)
    simpa only [D,Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.sub_self,
      Nat.sub_add_eq, Nat.mul_one,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using congrArg (fun j : ℕ => (j : ℝ)) h.symm
  have hmoment : D*P = (1+1/p)*(K 0 0+K 1 1)+(1/p)*(K 0 1+K 1 0) := by
    dsimp only [P]
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [hexpand,hf]
    field_simp
    ring
  have hfirst : (K 0 0+K 1 1)^2 ≤ 4*C := by nlinarith [hK 0 0,hK 1 1,sq_nonneg (K 0 0-K 1 1)]
  have hsecond : (K 0 1+K 1 0)^2 ≤ 4*C := by nlinarith [hK 0 1,hK 1 0,sq_nonneg (K 0 1-K 1 0)]
  have hb : 0 ≤ 1/p := le_of_lt (one_div_pos.mpr hp0)
  have hb1 : 1/p ≤ 1 := (div_le_one hp0).mpr hp
  have hα : (1+1/p)^2 ≤ (4 : ℝ) := by nlinarith
  have hβ : (1/p)^2 ≤ (1 : ℝ) := by nlinarith
  have hbound : (D*P)^2 ≤ 64*C := by
    rw [hmoment]
    calc
      _ ≤ 2*(1+1/p)^2*(K 0 0+K 1 1)^2+2*(1/p)^2*(K 0 1+K 1 0)^2 := by
        nlinarith [sq_nonneg ((1+1/p)*(K 0 0+K 1 1)-(1/p)*(K 0 1+K 1 0))]
      _ ≤ 8*(K 0 0+K 1 1)^2+2*(K 0 1+K 1 0)^2 := by
        gcongr <;> linarith only [hα,hβ]
      _ ≤ _ := by linarith only [hfirst,hsecond,hC]
  have hfinal : P^2 ≤ (64*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hbound]
  change P^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring

/-- For normalized `a` of degree two, `4 ≤ n - s` and `s ≤ n - s`, the avoiding quadratic function
has a layered normalized representation `b` whose degree-one layer has second moment at most
`256 s²` times that of `coefficientRepresentation a`. -/
theorem exists_quadratic_avoidance_linear_layer_le {s n : ℕ}
    (hn : 4 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n) :
    ∃ b : ∀ k, CoefficientArray k (n-s),
      IsLayeredNormalizedRepresentation 2 (coefficientRepresentation (coefficientAvoidance a R V)) b ∧
        (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            256*(s : ℝ)^2*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m : ℕ := n-s
  let A := coefficientAvoidance a R V
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M : ℝ := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hm1 : 0 < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm1one : (1 : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m-1 by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoef := coefficient_energy_le_factorial_mean (by omega : 2 ≤ n) a ha
  have hmass : M ≤ (n : ℝ)^2*E := by
    have h : (4*M)/(n : ℝ)^2 ≤ 2*E := by
      norm_num at hcoef
      convert hcoef using 1
      dsimp only [M,E]
      ring
    have hh := (div_le_iff₀ (sq_pos_of_pos hn0)).mp h
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hE]
  have hn2 : (n : ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  have hmass' : M ≤ 4*(m : ℝ)^2*E := by
    calc
      _ ≤ (n : ℝ)^2*E := hmass
      _ ≤ (2*(m : ℝ))^2*E := by gcongr
      _ = _ := by ring
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 2 (coefficientRepresentation A)
    (coefficientRepresentation_mem_permDegreeLE A)
  refine ⟨b,hrep,?_⟩
  let B : Fin m → Fin m → ℝ := DegreeOneBridge.degreeOneMatrix (b 1)
  let E1 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 1) π^2) /
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hrow (i : Fin m) : ∑ j, B i j=0 := target_sum_zero_degreeOne (b 1) (hrep.1 1) i
  have hcol (j : Fin m) : ∑ i, B i j=0 := source_sum_zero_degreeOne (b 1) (hrep.1 1) j
  have hL (π : Equiv.Perm (Fin m)) : (∑ i : Fin m, B i (π i)) = coefficientRepresentation (b 1) π :=
    (coefficientRepresentation_degreeOne m (b 1) π).symm
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h01 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<1) (b 0) (b 1) (hrep.1 1)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i))) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = E1 := by
    simp_rw [hL,hrepF,add_mul]
    simp only [sum_add_distrib]
    have h21 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π*coefficientRepresentation (b 1) π)=0 := by
      simpa only [mul_comm] using h12
    simp only [h21,add_zero,← pow_two]
    rw [h01,zero_add]
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula (by omega)
    (coefficientRepresentation (b 1)) 0 B (by intro π; simp only [zero_add]; exact (hL π).symm) hrow hcol
  have hBmass : (∑ i : Fin m, ∑ j : Fin m, B i j^2) = ((m-1 : ℕ) : ℝ)*E1 := by
    change E1 = 0^2+(1/((m-1 : ℕ) : ℝ))*(∑ i : Fin m, ∑ j : Fin m, B i j^2) at hformula
    norm_num at hformula
    rw [hformula]
    field_simp
  have hpair := coefficientAvoidance_quadratic_linear_pairing_sq_le hn a ha R V B hrow hcol
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i))) /
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ))^2 ≤ _ at hpair
  rw [hdual,hBmass] at hpair
  have hsimple : E1^2 ≤ (64*(s : ℝ)^2*M*E1)/((m : ℝ)^2*((m-1 : ℕ) : ℝ)) := by
    convert hpair using 1
    dsimp only [M,m]
    field_simp
  have hclear := (le_div_iff₀ (mul_pos (sq_pos_of_pos hm) hm1)).mp hsimple
  have hupper : 64*(s : ℝ)^2*M*E1 ≤ (m : ℝ)^2*(256*(s : ℝ)^2*E*E1) := by
    calc
      _ ≤ 64*(s : ℝ)^2*(4*(m : ℝ)^2*E)*E1 := by gcongr
      _ = _ := by ring
  have hcmp : ((m-1 : ℕ) : ℝ)*E1^2 ≤ 256*(s : ℝ)^2*E*E1 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    convert hclear.trans hupper using 1 <;> ring
  have hmon : E1^2 ≤ ((m-1 : ℕ) : ℝ)*E1^2 := by nlinarith [sq_nonneg E1]
  change E1 ≤ 256*(s : ℝ)^2*E
  by_cases hz : E1=0
  · rw [hz]
    positivity
  · have hpos : 0 < E1 := lt_of_le_of_ne hE1 (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hmon,hcmp]

end
end Slice.SymmetricGroup
