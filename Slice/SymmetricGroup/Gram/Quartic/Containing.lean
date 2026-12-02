import Slice.SymmetricGroup.Gram.Quartic.Prefix
import Slice.SymmetricGroup.Gram.CubicContaining

/-!
# The quadratic layer of the containing cubic part of a quartic layer

For a normalized quartic array `a` and a prefix pair `R, V` of size `s`, the fixed-head part
`coefficientPrefixPart a R V` with head size one is a cubic array on `n - s` points: the part of the
restriction of `coefficientRepresentation a` in which one coordinate is matched on the prefix.
Normalization moves one further source and one further target coordinate onto the prefix
(`quartic_containing_cubic_marginal`), and Cauchy–Schwarz bounds the resulting marginals by
`16 s³ ‖a‖²` (`quartic_containing_cubic_marginal_mass_le`,
`quartic_containing_cubic_coordinate_sq_le`). This bounds the pairing of the cubic part with any
normalized quadratic test (`quartic_containing_cubic_quadratic_pairing_sq_le`) and the second moment
of the quadratic layer of any layered normalized representation of the cubic part by `2^27 s³` times
that of `coefficientRepresentation a` (`quartic_containing_cubic_quadratic_layer_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For normalized quartic `a`, summing the raw coefficients of the head-one fixed-head part over
the values `x, y` of source coordinate `r` and target coordinate `t` gives `4` times the sum over
`i, j, k : Fin s` of the raw coefficients of `a` with head `R i, V i`, coordinate `r` at `R j`,
coordinate `t` at `V k`, and the remaining coordinates on the complements. -/
theorem quartic_containing_cubic_marginal {s n : ℕ}
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (r t : Fin 3) (P Q : Fin 2 → Fin (n-s)) :
    (∑ x : Fin (n-s), ∑ y : Fin (n-s),
      rawCoefficient (coefficientPrefixPart (h := 1) (k := 3) a R V)
        (r.insertNth x P) (t.insertNth y Q)) =
      4*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        rawCoefficient a
          (Fin.cons (R.val i) (r.insertNth (R.val j)
            (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P q))))
          (Fin.cons (V.val i) (t.insertNth (V.val k)
            (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q q)))) := by
  classical
  have hmap (A : OrderedTuple s n) (q0 : Fin 3) (Z : Fin 2 → Fin (n-s)) (x : Fin (n-s)) :
      (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ ((q0.insertNth x Z : Fin 3 → Fin (n-s)) q)) =
        q0.insertNth (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x)
          (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q)) := by
    funext q
    refine Fin.succAboveCases q0 ?_ (fun j => ?_) q <;> simp
  have hupdate (A : OrderedTuple s n) (i : Fin s) (q0 : Fin 3)
      (Z : Fin 2 → Fin (n-s)) (x : Fin n) :
      Function.update (Fin.cons (A.val i) (q0.insertNth (A.val i)
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q))) : Fin 4 → Fin n) q0.succ x =
        Fin.cons (A.val i) (q0.insertNth x
          (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q))) := by
    funext q
    fin_cases q0 <;> fin_cases q <;> rfl
  have hraw (X Y : Fin 3 → Fin (n-s)) :
      rawCoefficient (coefficientPrefixPart (h := 1) (k := 3) a R V) X Y =
        4*∑ i : Fin s, rawCoefficient a
          (Fin.cons (R.val i) (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (X q)))
          (Fin.cons (V.val i) (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Y q))) := by
    rw [rawCoefficient_coefficientPrefixPart (h := 1) (k := 3)]
    norm_num only [show (4 : ℕ).choose 1=4 by decide,Nat.cast_ofNat]
    let E : (Fin 1 → Fin s) ≃ Fin s :=
      { toFun := fun I => I 0
        invFun := fun i _ => i
        left_inv := by intro I; funext q; fin_cases q; rfl
        right_inv := by intro i; rfl }
    rw [← Equiv.sum_comp E.symm]
    apply congrArg (fun z : ℝ => 4*z)
    apply sum_congr rfl
    intro i hi
    congr 1 <;> funext q <;> fin_cases q <;> rfl
  have hnorm (i : Fin s) := normalized_raw_update_prefix_complements a ha r.succ t.succ
    (Fin.cons (R.val i) (r.insertNth (R.val i)
      (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P q))))
    (Fin.cons (V.val i) (t.insertNth (V.val i)
      (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q q)))) R V
  simp_rw [hupdate] at hnorm
  simp_rw [hraw,hmap]
  simp only [← mul_sum]
  apply congrArg (fun x : ℝ => 4*x)
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun i hi => hnorm i)

/-- For normalized quartic `a`, the sum over `P, Q` of the squared marginals of the head-one
fixed-head part over source coordinate `r` and target coordinate `t` is at most `16 s³ ‖a‖²`. -/
theorem quartic_containing_cubic_marginal_mass_le {s n : ℕ}
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (r t : Fin 3) :
    (∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s),
      (∑ x : Fin (n-s), ∑ y : Fin (n-s),
        rawCoefficient (coefficientPrefixPart (h := 1) (k := 3) a R V)
          (r.insertNth x P.val) (t.insertNth y Q.val))^2) ≤
      16*(s : ℝ)^3*∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2 := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let H (i j k : Fin s) (P Q : OrderedTuple 2 (n-s)) : ℝ := rawCoefficient a
    (Fin.cons (R.val i) (r.insertNth (R.val j) (fun q => U (P.val q))))
    (Fin.cons (V.val i) (t.insertNth (V.val k) (fun q => W (Q.val q))))
  let X := (Fin s × Fin s × Fin s) × (OrderedTuple 2 (n-s) × OrderedTuple 2 (n-s))
  let Y := (Fin 4 → Fin n) × (Fin 4 → Fin n)
  let f : X → Y := fun z =>
    (Fin.cons (R.val z.1.1) (r.insertNth (R.val z.1.2.1) (fun q => U (z.2.1.val q))),
      Fin.cons (V.val z.1.1) (t.insertNth (V.val z.1.2.2) (fun q => W (z.2.2.val q))))
  have hf : Function.Injective f := by
    intro z z' h
    have hi : z.1.1=z'.1.1 := R.property (congrArg (fun v : Y => v.1 0) h)
    have hj : z.1.2.1=z'.1.2.1 := by
      apply R.property
      have hh := congrArg (fun v : Y => v.1 r.succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_same] using hh
    have hk : z.1.2.2=z'.1.2.2 := by
      apply V.property
      have hh := congrArg (fun v : Y => v.2 t.succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_same] using hh
    have hP : z.2.1=z'.2.1 := by
      apply Subtype.ext
      funext q
      apply (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
      have hh := congrArg (fun v : Y => v.1 (r.succAbove q).succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_succAbove] using hh
    have hQ : z.2.2=z'.2.2 := by
      apply Subtype.ext
      funext q
      apply (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective
      have hh := congrArg (fun v : Y => v.2 (t.succAbove q).succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_succAbove] using hh
    exact Prod.ext (Prod.ext hi (Prod.ext hj hk)) (Prod.ext hP hQ)
  have hmass : (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), H i j k P Q^2) ≤
      ∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2 := by
    have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
      (f := fun z => H z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2^2)
      (g := fun v => rawCoefficient a v.1 v.2^2) f
      (fun x hx y hy hxy => hf hxy) (subset_univ _)
      (by intro z hz; exact le_rfl) (by intro v hv hnot; positivity)
    simp only [X,Y,Fintype.sum_prod_type] at h
    exact h.trans_eq (raw_coefficient_square_sum a)
  have hpoint (P Q : OrderedTuple 2 (n-s)) :
      (4*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k P Q)^2 ≤
        16*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k P Q^2) := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s × Fin s × Fin s))
      (fun z => H z.1 z.2.1 z.2.2 P Q) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    nlinarith only [h]
  simp_rw [quartic_containing_cubic_marginal a ha R V]
  change (∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s),
    (4*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k P Q)^2) ≤ _
  calc
    _ ≤ ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s),
        16*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k P Q^2) :=
      sum_le_sum (fun P hP => sum_le_sum (fun Q hQ => hpoint P Q))
    _ = 16*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), H i j k P Q^2) := by
      simp only [mul_sum]
      conv_lhs => enter [2,P]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      conv_lhs => enter [2,P]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      conv_lhs => enter [2,P]; rw [sum_comm]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- For normalized quartic `a`, the squared pairing of the head-one fixed-head part with a
quadratic array `b` read along coordinate maps `I J : Fin 2 → Fin 3` is at most
`16 s³ ‖a‖² ‖b‖²`. -/
theorem quartic_containing_cubic_coordinate_sq_le {s n : ℕ}
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) (b : CoefficientArray 2 (n-s))
    (I J : Fin 2 → Fin 3) :
    (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s),
      coefficientPrefixPart (h := 1) (k := 3) a R V S T*rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q)))^2 ≤
      16*(s : ℝ)^3*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
        ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by
  classical
  have hbound (r t : Fin 3)
      (B : (Fin 2 → Fin (n-s)) → (Fin 2 → Fin (n-s)) → ℝ) :
      (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s),
        coefficientPrefixPart (h := 1) (k := 3) a R V S T*
          B (fun q => S.val (r.succAbove q)) (fun q => T.val (t.succAbove q)))^2 ≤
        16*(s : ℝ)^3*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
          ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), B P.val Q.val^2 := by
    rw [coordinate_marginal_pairing]
    let M (P Q : OrderedTuple 2 (n-s)) : ℝ :=
      ∑ i : Fin (n-s), ∑ j : Fin (n-s),
        rawCoefficient (coefficientPrefixPart (h := 1) (k := 3) a R V)
          (r.insertNth i P.val) (t.insertNth j Q.val)
    have hcs := sum_mul_sq_le_sq_mul_sq
      (univ : Finset (OrderedTuple 2 (n-s) × OrderedTuple 2 (n-s)))
      (fun PQ => M PQ.1 PQ.2) (fun PQ => B PQ.1.val PQ.2.val)
    simp only [Fintype.sum_prod_type] at hcs
    have hm := quartic_containing_cubic_marginal_mass_le a ha R V r t
    exact hcs.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨r,σ,hσ⟩ := coordinate_injection_eq_succAbove I hI
      obtain ⟨t,τ,hτ⟩ := coordinate_injection_eq_succAbove J hJ
      let B (P Q : Fin 2 → Fin (n-s)) : ℝ :=
        rawCoefficient b (fun q => P (σ q)) (fun q => Q (τ q))
      have hS (S : OrderedTuple 3 (n-s)) :
          (fun q => S.val (r.succAbove (σ q)))=(fun q => S.val (I q)) := by
        funext q
        rw [hσ]
      have hT (T : OrderedTuple 3 (n-s)) :
          (fun q => T.val (t.succAbove (τ q)))=(fun q => T.val (J q)) := by
        funext q
        rw [hτ]
      have hB (P Q : OrderedTuple 2 (n-s)) :
          B P.val Q.val=b (orderedTupleReindex σ P) (orderedTupleReindex τ Q) := by
        change rawCoefficient b (orderedTupleReindex σ P).val (orderedTupleReindex τ Q).val = _
        simp only [rawCoefficient,dite_eq_left (orderedTupleReindex σ P).property,
          dite_eq_left (orderedTupleReindex τ Q).property]
        rfl
      have hmass : (∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), B P.val Q.val^2) =
          ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by
        simp_rw [hB]
        change (∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s),
          b (orderedTupleReindexEquiv σ P) (orderedTupleReindexEquiv τ Q)^2) = _
        calc
          _ = ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s),
              b P (orderedTupleReindexEquiv τ Q)^2 :=
            Equiv.sum_comp (orderedTupleReindexEquiv σ)
              (fun P : OrderedTuple 2 (n-s) => ∑ Q : OrderedTuple 2 (n-s), b P (orderedTupleReindexEquiv τ Q)^2)
          _ = _ := sum_congr rfl (fun P hP => Equiv.sum_comp (orderedTupleReindexEquiv τ) (fun Q => b P Q^2))
      have h := hbound r t B
      dsimp only [B] at h
      simp_rw [hS,hT] at h
      change _ ≤ 16*(s : ℝ)^3*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
        ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), B P.val Q.val^2 at h
      rw [hmass] at h
      exact h
    · have hbad (T : OrderedTuple 3 (n-s)) :
          ¬Function.Injective (fun q => T.val (J q)) := fun h => hJ (by intro i j hij; exact h (congrArg T.val hij))
      have hz (S T : OrderedTuple 3 (n-s)) :
          rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))=0 := by
        by_cases hS : Function.Injective (fun q => S.val (I q)) <;>
          simp only [rawCoefficient,hS,hbad T,dite_true,dite_false]
      simp only [hz,mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · have hbad (S : OrderedTuple 3 (n-s)) :
        ¬Function.Injective (fun q => S.val (I q)) := fun h => hI (by intro i j hij; exact h (congrArg S.val hij))
    simp only [rawCoefficient,dite_eq_right (hbad _),mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- For normalized quartic `a`, normalized quadratic `b` and `6 ≤ n - s`, the squared normalized
pairing of the representation of the head-one fixed-head part with `coefficientRepresentation b`
is at most `2^19 s³ / ((n-s)(n-s-1)(n-s-2))² · ‖a‖² ‖b‖²`. -/
theorem quartic_containing_cubic_quadratic_pairing_sq_le {s n : ℕ}
    (hn : 6 ≤ n-s) (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) (b : CoefficientArray 2 (n-s)) (hb : IsNormalizedArray 2 b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (524288*(s : ℝ)^3/(((n-s : ℕ) : ℝ)*((n-s-1 : ℕ) : ℝ)*((n-s-2 : ℕ) : ℝ))^2)*
        (∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
          ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by
  classical
  let m := n-s
  let A := coefficientPrefixPart (h := 1) (k := 3) a R V
  let K (i j k l : Fin 3) : ℝ := ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
    A S T*rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l]
  let C : ℝ := 16*(s : ℝ)^3*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
    ∑ P : OrderedTuple 2 m, ∑ Q : OrderedTuple 2 m, b P Q^2
  let p : ℝ := (m-3 : ℕ)
  let q : ℝ := (m-4 : ℕ)
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : (2 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast (show 2 ≤ m-3 by dsimp [m]; omega)
  have hq : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (show 1 ≤ m-4 by dsimp [m]; omega)
  have hD : 0 < D := by
    dsimp [D]
    apply mul_pos
    · apply mul_pos
      · exact_mod_cast (show 0 < m by dsimp [m]; omega)
      · exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
    · exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hK (i j k l : Fin 3) : (K i j k l)^2 ≤ C :=
    by
      have h := quartic_containing_cubic_coordinate_sq_le a ha R V b ![i,j] ![k,l]
      have hvec (X : Fin 3 → Fin m) (r t : Fin 3) :
          (fun q => X ((![r,t] : Fin 2 → Fin 3) q))=![X r,X t] := by
        funext q
        fin_cases q <;> rfl
      simpa only [hvec] using h
  have hentry (S T : OrderedTuple 3 m) :
      (∑ π : Equiv.Perm (Fin m), permMonomial S T π*coefficientRepresentation b π) =
        (Nat.factorial (m-3) : ℝ)*
          ((∑ i : Fin 3, ∑ j : Fin 3, rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val j])+
          (2/p)*(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val k])+
          (1/(p*q))*(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l])) := by
    have h := normalized_quadratic_prefix_mean (n := m) (by dsimp [m]; omega : 2 ≤ m-3) b hb S T
    rw [← permConditionalMeanArray_eq_prefix_mean] at h
    dsimp only [permConditionalMeanArray] at h
    simp only [quadraticFixedPart,Nat.sub_sub,show 3+1=4 by decide] at h
    have h' := (div_eq_iff (by positivity : (Nat.factorial (m-3) : ℝ) ≠ 0)).mp h
    exact h'.trans (mul_comm _ _)
  let U : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, K i j i j
  let V0 : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, K i j i k
  let W0 : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, K i j k l
  have hexpand : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π) =
      (Nat.factorial (m-3) : ℝ)*(U+(2/p)*V0+(1/(p*q))*W0) := by
    calc
      _ = ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
          A S T*∑ π : Equiv.Perm (Fin m), permMonomial S T π*coefficientRepresentation b π := by
        change (∑ π : Equiv.Perm (Fin m),
          (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*permMonomial S T π)*coefficientRepresentation b π) = _
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        simp only [mul_assoc,mul_sum]
      _ = _ := by
        let X (S T : OrderedTuple 3 m) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
          rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val j]
        let Y (S T : OrderedTuple 3 m) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          rawCoefficient b ![S.val i,S.val j] ![T.val i,T.val k]
        let Z (S T : OrderedTuple 3 m) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l]
        have hswap {ι : Type} [Fintype ι] (f : ι → OrderedTuple 3 m → OrderedTuple 3 m → ℝ) :
            (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*∑ z : ι, f z S T) =
              ∑ z : ι, ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*f z S T := by
          simp only [mul_sum]
          conv_lhs => enter [2,S]; rw [sum_comm]
          rw [sum_comm]
        have hX : (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*X S T)=U := by
          have h := hswap (fun (z : Fin 3 × Fin 3) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2] ![T.val z.1,T.val z.2])
          simpa only [Fintype.sum_prod_type,X,U,K] using h
        have hY : (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*Y S T)=V0 := by
          have h := hswap (fun (z : Fin 3 × Fin 3 × Fin 3) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2.1] ![T.val z.1,T.val z.2.2])
          simpa only [Fintype.sum_prod_type,Y,V0,K] using h
        have hZ : (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*Z S T)=W0 := by
          have h := hswap (fun (z : Fin 3 × Fin 3 × Fin 3 × Fin 3) S T =>
            rawCoefficient b ![S.val z.1,S.val z.2.1] ![T.val z.2.2.1,T.val z.2.2.2])
          simpa only [Fintype.sum_prod_type,Z,W0,K] using h
        have hpoint (S T : OrderedTuple 3 m) :
            A S T*((Nat.factorial (m-3) : ℝ)*(X S T+(2/p)*Y S T+(1/(p*q))*Z S T)) =
              (Nat.factorial (m-3) : ℝ)*(A S T*X S T)+
                ((Nat.factorial (m-3) : ℝ)*(2/p))*(A S T*Y S T)+
                  ((Nat.factorial (m-3) : ℝ)*(1/(p*q)))*(A S T*Z S T) := by ring
        simp_rw [hentry]
        change (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
          A S T*((Nat.factorial (m-3) : ℝ)*(X S T+(2/p)*Y S T+(1/(p*q))*Z S T))) = _
        simp_rw [hpoint]
        simp only [sum_add_distrib,← mul_sum]
        rw [hX,hY,hZ]
        ring
  have hf : (Nat.factorial m : ℝ)=D*(Nat.factorial (m-3) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 3) (by dsimp [m]; omega)
    have hnat : m.factorial=m*(m-1)*(m-2)*(m-3).factorial := by
      simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm
    dsimp only [D]
    exact_mod_cast hnat
  have hmoment : D*H=U+(2/p)*V0+(1/(p*q))*W0 := by
    dsimp only [H]
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [hexpand,hf]
    field_simp
  have hU : U^2 ≤ 81*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3))
      (fun x => K x.1 x.2 x.1 x.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 3))) => hK i j i j))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change U^2 ≤ _ at h
    linarith only [h,hb]
  have hV : V0^2 ≤ 729*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3 × Fin 3))
      (fun x => K x.1 x.2.1 x.1 x.2.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 3))) =>
        sum_le_sum (fun k (hk : k ∈ (univ : Finset (Fin 3))) => hK i j i k)))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change V0^2 ≤ _ at h
    linarith only [h,hb]
  have hW : W0^2 ≤ 6561*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3))
      (fun x => K x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 3))) =>
        sum_le_sum (fun k (hk : k ∈ (univ : Finset (Fin 3))) =>
          sum_le_sum (fun l (hl : l ∈ (univ : Finset (Fin 3))) => hK i j k l))))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change W0^2 ≤ _ at h
    linarith only [h,hb]
  have hβ : 0 ≤ 2/p ∧ 2/p ≤ 1 := ⟨by positivity,(div_le_one (by linarith)).mpr hp⟩
  have hpq : 1 ≤ p*q := by nlinarith
  have hγ : 0 ≤ 1/(p*q) ∧ 1/(p*q) ≤ 1 := ⟨by positivity,(div_le_one (by linarith)).mpr hpq⟩
  have hβsq : (2/p)^2 ≤ (1 : ℝ) := by nlinarith only [hβ.1,hβ.2]
  have hγsq : (1/(p*q))^2 ≤ (1 : ℝ) := by nlinarith only [hγ.1,hγ.2]
  have hcombined : (D*H)^2 ≤ 32768*C := by
    rw [hmoment]
    calc
      _ ≤ 3*U^2+3*(2/p)^2*V0^2+3*(1/(p*q))^2*W0^2 := by
        nlinarith only [sq_nonneg (U-(2/p)*V0), sq_nonneg (U-(1/(p*q))*W0),
          sq_nonneg ((2/p)*V0-(1/(p*q))*W0)]
      _ ≤ 3*U^2+3*V0^2+3*W0^2 := by gcongr <;> linarith only [hβsq,hγsq]
      _ ≤ _ := by linarith only [hU,hV,hW,hC]
  have hfinal : H^2 ≤ (32768*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring

/-- For normalized quartic `a`, `12 ≤ n - s` and `s ≤ n - s`, the quadratic layer of a layered
normalized representation `b` of the head-one fixed-head part has second moment at most
`2^27 s³` times that of `coefficientRepresentation a`. -/
theorem quartic_containing_cubic_quadratic_layer_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 3 (coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 2) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        ((2 : ℝ)^27*(s : ℝ)^3)*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M4 : ℝ := ∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2
  let A := coefficientPrefixPart (h := 1) (k := 3) a R V
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm2 : (0 : ℝ) < ((m-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hcoef := coefficient_energy_le_factorial_mean (by omega : 4 ≤ n) a ha
  have hM4 : M4 ≤ (n : ℝ)^4*E := by
    have h : (576*M4)/(n : ℝ)^4 ≤ 24*E := by
      norm_num at hcoef
      convert hcoef using 1
      dsimp only [M4,E]
      ring
    have hh := (div_le_iff₀ (pow_pos hn0 4)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hn0.le 4) hE]
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  have hM4' : M4 ≤ 16*(m : ℝ)^4*E := by
    calc
      _ ≤ (n : ℝ)^4*E := hM4
      _ ≤ (2*(m : ℝ))^4*E := by gcongr
      _ = _ := by ring
  let E2 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π^2)/N
  let M2 : ℝ := ∑ P : OrderedTuple 2 m, ∑ Q : OrderedTuple 2 m, b 2 P Q^2
  have hE2 : 0 ≤ E2 := by dsimp [E2]; positivity
  have hM2 : M2 ≤ (m : ℝ)^2*E2 := by
    have hc := coefficient_energy_le_factorial_mean (by dsimp [m]; omega : 2 ≤ m) (b 2) (hrep.1 2)
    have h : (4*M2)/(m : ℝ)^2 ≤ 2*E2 := by
      norm_num at hc
      convert hc using 1
      dsimp only [M2,E2,N]
      ring
    have hh := (div_le_iff₀ (pow_pos hm 2)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hm.le 2) hE2]
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h02 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<2) (b 0) (b 2) (hrep.1 2)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have h32 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π*coefficientRepresentation (b 2) π)=0 := by
    simpa only [mul_comm] using h23
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)/N=E2 := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h02,h12,h32,zero_add,zero_add,add_zero]
  have hpair := quartic_containing_cubic_quadratic_pairing_sq_le
    (by omega : 6 ≤ n-s) a ha R V (b 2) (hrep.1 2)
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : E2^2 ≤ ((2 : ℝ)^19*(s : ℝ)^3*M4*M2)/D^2 := by
    convert hpair using 1
    dsimp only [M4,M2,D,m]
    ring
  have hclear := (le_div_iff₀ (sq_pos_of_pos hD)).mp hpair'
  have h1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have h2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
  have hDlow : (m : ℝ)^3 ≤ 4*D := by
    calc
      _ = (m : ℝ)*(m : ℝ)*(m : ℝ) := by ring
      _ ≤ (m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ)) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hDsq : (m : ℝ)^6 ≤ 16*D^2 := by
    have h := pow_le_pow_left₀ (pow_nonneg hm.le 3) hDlow 2
    convert h using 1 <;> ring
  have hupper : (m : ℝ)^6*E2^2 ≤ (2 : ℝ)^27*(s : ℝ)^3*(m : ℝ)^6*E*E2 := by
    calc
      _ ≤ (16*D^2)*E2^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg E2)
      _ ≤ 16*((2 : ℝ)^19*(s : ℝ)^3*M4*M2) := by nlinarith only [hclear]
      _ ≤ 16*((2 : ℝ)^19*(s : ℝ)^3*(16*(m : ℝ)^4*E)*((m : ℝ)^2*E2)) := by gcongr
      _ = _ := by ring
  have hcmp : E2^2 ≤ (2 : ℝ)^27*(s : ℝ)^3*E*E2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hm 6)).mp
    convert hupper using 1 <;> ring
  change E2 ≤ (2 : ℝ)^27*(s : ℝ)^3*E
  by_cases hz : E2=0
  · rw [hz]
    positivity
  · have hpos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hcmp]

end
end Slice.SymmetricGroup
