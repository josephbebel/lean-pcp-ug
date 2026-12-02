import Slice.SymmetricGroup.Gram.CubicLinear
/-!
# The containing part of a restricted cubic: variance bound

For a normalized degree-3 coefficient array `a` on `S_n` and a prefix matching `π(R) = V`,
`cubicContainingQuadratic a R V` is the degree-2 array on `S_{n-s}` formed by the coefficients
of `a` with exactly one coordinate in the prefix, a pair `(R i, V i)`. This file bounds its
degree-1 layer by `9216 s³` times the mean square of `coefficientRepresentation a`
(`cubic_containing_quadratic_linear_layer_le`) and, together with the degree-2 bound
`exists_cubic_containing_quadratic_top_le`, bounds its variance by that term plus
`8s` times the singleton analytic influences of `a` along the prefix pairs
(`cubic_containing_quadratic_centered_secondMoment_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For a normalized degree-3 array, the marginal of the containing array over one free source and
one free target coordinate equals `3 ∑_{i,j,k}` of coefficients of `a` whose tuples start with the
matched pair `(R i, V i)` and carry `R j`, `V k` in the omitted positions. -/
theorem cubic_containing_quadratic_marginal {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (r t : Fin 2) (P Q : Fin 1 → Fin (n-s)) :
    (∑ x : Fin (n-s), ∑ y : Fin (n-s),
      rawCoefficient (cubicContainingQuadratic a R V) (r.insertNth x P) (t.insertNth y Q)) =
      3*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        rawCoefficient a
          (Fin.cons (R.val i) (r.insertNth (R.val j)
            (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P q))))
          (Fin.cons (V.val i) (t.insertNth (V.val k)
            (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q q)))) := by
  classical
  have hmap (A : OrderedTuple s n) (q0 : Fin 2) (Z : Fin 1 → Fin (n-s)) (x : Fin (n-s)) :
      (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ ((q0.insertNth x Z : Fin 2 → Fin (n-s)) q)) =
        q0.insertNth (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x)
          (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q)) := by
    funext q
    refine Fin.succAboveCases q0 ?_ (fun j => ?_) q <;> simp
  have hupdate (A : OrderedTuple s n) (i : Fin s) (q0 : Fin 2)
      (Z : Fin 1 → Fin (n-s)) (x : Fin n) :
      Function.update (Fin.cons (A.val i) (q0.insertNth (A.val i)
        (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q))) : Fin 3 → Fin n) q0.succ x =
        Fin.cons (A.val i) (q0.insertNth x
          (fun q => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (Z q))) := by
    funext q
    fin_cases q0 <;> fin_cases q <;> rfl
  have hnorm (i : Fin s) := normalized_raw_update_prefix_complements a ha r.succ t.succ
    (Fin.cons (R.val i) (r.insertNth (R.val i)
      (fun q => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P q))))
    (Fin.cons (V.val i) (t.insertNth (V.val i)
      (fun q => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q q)))) R V
  simp_rw [hupdate] at hnorm
  simp_rw [rawCoefficient_cubicContainingQuadratic,hmap]
  simp only [← mul_sum]
  apply congrArg (fun x : ℝ => 3*x)
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun i hi => hnorm i)

/-- The sum of squares of `rawCoefficient a` over all maps equals the sum of squares of `a` over
injective tuples. -/
theorem raw_coefficient_square_sum {d n : ℕ} (a : CoefficientArray d n) :
    (∑ S : Fin d → Fin n, ∑ T : Fin d → Fin n, rawCoefficient a S T^2) =
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2 := by
  have h := raw_coefficient_pair_sum a (fun S T => rawCoefficient a S T)
  have hraw (S T : OrderedTuple d n) : rawCoefficient a S.val T.val=a S T := by
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property]
    rfl
  simp only [hraw,← pow_two] at h
  exact h.symm

/-- The squared marginals of the containing array over one free source and one free target
coordinate sum to at most `9 s³ · ∑ a²`. -/
theorem cubic_containing_quadratic_marginal_mass_le {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (r t : Fin 2) :
    (∑ P : OrderedTuple 1 (n-s), ∑ Q : OrderedTuple 1 (n-s),
      (∑ x : Fin (n-s), ∑ y : Fin (n-s),
        rawCoefficient (cubicContainingQuadratic a R V) (r.insertNth x P.val) (t.insertNth y Q.val))^2) ≤
      9*(s : ℝ)^3*∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2 := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let H (i j k : Fin s) (x y : Fin (n-s)) : ℝ := rawCoefficient a
    (Fin.cons (R.val i) (r.insertNth (R.val j) (fun _ => U x)))
    (Fin.cons (V.val i) (t.insertNth (V.val k) (fun _ => W y)))
  let X := (Fin s × Fin s × Fin s) × (Fin (n-s) × Fin (n-s))
  let Y := (Fin 3 → Fin n) × (Fin 3 → Fin n)
  let f : X → Y := fun z =>
    (Fin.cons (R.val z.1.1) (r.insertNth (R.val z.1.2.1) (fun _ => U z.2.1)),
      Fin.cons (V.val z.1.1) (t.insertNth (V.val z.1.2.2) (fun _ => W z.2.2)))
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
    have hx : z.2.1=z'.2.1 := by
      apply (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
      have hh := congrArg (fun v : Y => v.1 (r.succAbove 0).succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_succAbove] using hh
    have hy : z.2.2=z'.2.2 := by
      apply (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective
      have hh := congrArg (fun v : Y => v.2 (t.succAbove 0).succ) h
      simpa only [f,Fin.cons_succ,Fin.insertNth_apply_succAbove] using hh
    exact Prod.ext (Prod.ext hi (Prod.ext hj hk)) (Prod.ext hx hy)
  have hmass : (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), H i j k x y^2) ≤
      ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2 := by
    have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
      (f := fun z => H z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2^2)
      (g := fun v => rawCoefficient a v.1 v.2^2) f
      (fun x hx y hy hxy => hf hxy) (subset_univ _)
      (by intro z hz; exact le_rfl) (by intro v hv hnot; positivity)
    simp only [X,Y,Fintype.sum_prod_type] at h
    exact h.trans_eq (raw_coefficient_square_sum a)
  have hpoint (x y : Fin (n-s)) : (3*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k x y)^2 ≤
      9*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k x y^2) := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s × Fin s × Fin s))
      (fun z => H z.1 z.2.1 z.2.2 x y) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    nlinarith only [h]
  have hcoeff (P Q : OrderedTuple 1 (n-s)) :
      (∑ x : Fin (n-s), ∑ y : Fin (n-s),
        rawCoefficient (cubicContainingQuadratic a R V) (r.insertNth x P.val) (t.insertNth y Q.val)) =
      3*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k (P.val 0) (Q.val 0) := by
    rw [cubic_containing_quadratic_marginal a ha R V]
    have hP : P.val=(fun _ => P.val 0) := by funext q; fin_cases q; rfl
    have hQ : Q.val=(fun _ => Q.val 0) := by funext q; fin_cases q; rfl
    rw [hP,hQ]
  simp_rw [hcoeff]
  have heq := DegreeOneBridge.sum_degreeOne_coefficient_squares
    (fun P Q : OrderedTuple 1 (n-s) => 3*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k (P.val 0) (Q.val 0))
  rw [heq]
  calc
    _ ≤ ∑ x : Fin (n-s), ∑ y : Fin (n-s),
        9*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, H i j k x y^2) :=
      sum_le_sum (fun x hx => sum_le_sum (fun y hy => hpoint x y))
    _ = 9*(s : ℝ)^3*(∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), H i j k x y^2) := by
      simp only [mul_sum]
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- The squared pairing of the containing array with a test `B` that reads one source coordinate
and one target coordinate is at most `9 s³ · ∑ a² · ∑ B²`. -/
theorem cubic_containing_quadratic_coordinate_pairing_sq_le {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (r t : Fin 2) (B : Fin (n-s) → Fin (n-s) → ℝ) :
    (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s),
      cubicContainingQuadratic a R V S T*B (S.val (r.succAbove 0)) (T.val (t.succAbove 0)))^2 ≤
      9*(s : ℝ)^3*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
        ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
  classical
  rw [quadratic_coordinate_marginal_pairing]
  let M (P Q : OrderedTuple 1 (n-s)) : ℝ :=
    ∑ i : Fin (n-s), ∑ j : Fin (n-s),
      rawCoefficient (cubicContainingQuadratic a R V) (r.insertNth i P.val) (t.insertNth j Q.val)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (OrderedTuple 1 (n-s) × OrderedTuple 1 (n-s)))
    (fun PQ => M PQ.1 PQ.2) (fun PQ => B (PQ.1.val 0) (PQ.2.val 0))
  simp only [Fintype.sum_prod_type] at hcs
  have hmass := cubic_containing_quadratic_marginal_mass_le a ha R V r t
  have hB : (∑ P : OrderedTuple 1 (n-s), ∑ Q : OrderedTuple 1 (n-s), B (P.val 0) (Q.val 0)^2) =
      ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
    simpa only [orderedTupleSingleton] using
      DegreeOneBridge.sum_degreeOne_coefficient_squares (fun P Q => B (P.val 0) (Q.val 0))
  rw [hB] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hmass (by positivity))

/-- For `4 ≤ n - s` and a matrix `B` with zero row and column sums, the squared correlation of the
containing function with the linear statistic `π ↦ ∑_i B(i, π i)` is at most
`576 s³ / ((n-s)²(n-s-1)²) · ∑ a² · ∑ B²`. -/
theorem cubic_containing_quadratic_linear_pairing_sq_le {s n : ℕ}
    (hn : 4 ≤ n-s) (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (cubicContainingQuadratic a R V) π*
        (∑ i : Fin (n-s), B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (576*(s : ℝ)^3/((n-s : ℕ) : ℝ)^2/((n-s-1 : ℕ) : ℝ)^2)*
        (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
          ∑ i : Fin (n-s), ∑ j : Fin (n-s), B i j^2 := by
  classical
  let m : ℕ := n-s
  let A : CoefficientArray 2 m := cubicContainingQuadratic a R V
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i, B i (π i)
  let K (r t : Fin 2) : ℝ :=
    ∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, A S T*B (S.val r) (T.val t)
  let C : ℝ := 9*(s : ℝ)^3*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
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
    have h := cubic_containing_quadratic_coordinate_pairing_sq_le a ha R V r0 t0 B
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

/-- In any layered normalized representation `b` of the containing function, the degree-1 layer
satisfies `E[(b 1)²] ≤ 9216 s³ · E[(coefficientRepresentation a)²]`, for `4 ≤ n - s` and
`s ≤ n - s`. -/
theorem cubic_containing_quadratic_linear_layer_le {s n : ℕ}
    (hn : 4 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 2 (coefficientRepresentation (cubicContainingQuadratic a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        9216*(s : ℝ)^3*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M3 : ℝ := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2
  let A := cubicContainingQuadratic a R V
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoef := coefficient_energy_le_factorial_mean (by omega : 3 ≤ n) a ha
  have hM3 : M3 ≤ (n : ℝ)^3*E := by
    have h : (36*M3)/(n : ℝ)^3 ≤ 6*E := by
      norm_num at hcoef
      convert hcoef using 1
      dsimp only [M3,E]
      ring
    have hh := (div_le_iff₀ (pow_pos hn0 3)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hn0.le 3) hE]
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  have hM3' : M3 ≤ 8*(m : ℝ)^3*E := by
    calc
      _ ≤ (n : ℝ)^3*E := hM3
      _ ≤ (2*(m : ℝ))^3*E := by gcongr
      _ = _ := by ring
  let B : Fin m → Fin m → ℝ := DegreeOneBridge.degreeOneMatrix (b 1)
  let E1 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 1) π^2)/N
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hrow (i : Fin m) : ∑ j, B i j=0 := target_sum_zero_degreeOne (b 1) (hrep.1 1) i
  have hcol (j : Fin m) : ∑ i, B i j=0 := source_sum_zero_degreeOne (b 1) (hrep.1 1) j
  have hL (π : Equiv.Perm (Fin m)) : (∑ i : Fin m, B i (π i))=coefficientRepresentation (b 1) π :=
    (coefficientRepresentation_degreeOne m (b 1) π).symm
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h01 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<1) (b 0) (b 1) (hrep.1 1)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have h21 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π*coefficientRepresentation (b 1) π)=0 := by
    simpa only [mul_comm] using h12
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N=E1 := by
    simp_rw [hL,hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h01,h21,zero_add,add_zero]
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula (by omega)
    (coefficientRepresentation (b 1)) 0 B (by intro π; simp only [zero_add]; exact (hL π).symm) hrow hcol
  have hBmass : (∑ i : Fin m, ∑ j : Fin m, B i j^2)=((m-1 : ℕ) : ℝ)*E1 := by
    change E1=0^2+(1/((m-1 : ℕ) : ℝ))*(∑ i : Fin m, ∑ j : Fin m, B i j^2) at hformula
    norm_num at hformula
    rw [hformula]
    have hm1 : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by dsimp [m]; omega)
    field_simp
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hpair := cubic_containing_quadratic_linear_pairing_sq_le hn a ha R V B hrow hcol
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N)^2 ≤ _ at hpair
  rw [hdual,hBmass] at hpair
  have hsimple : E1^2 ≤ (576*(s : ℝ)^3*M3*E1)/((m : ℝ)^2*((m-1 : ℕ) : ℝ)) := by
    convert hpair using 1
    dsimp only [M3,m]
    field_simp
  have hclear := (le_div_iff₀ (mul_pos (sq_pos_of_pos hm) hm1)).mp hsimple
  have hupper : 576*(s : ℝ)^3*M3*E1 ≤ (m : ℝ)^2*(4608*(s : ℝ)^3*(m : ℝ)*E*E1) := by
    calc
      _ ≤ 576*(s : ℝ)^3*(8*(m : ℝ)^3*E)*E1 := by gcongr
      _ = _ := by ring
  have hcmp : ((m-1 : ℕ) : ℝ)*E1^2 ≤ 4608*(s : ℝ)^3*(m : ℝ)*E*E1 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm)).mp
    convert hclear.trans hupper using 1
    ring
  have hratio : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have hlast : ((m-1 : ℕ) : ℝ)*E1^2 ≤ ((m-1 : ℕ) : ℝ)*(9216*(s : ℝ)^3*E*E1) := by
    calc
      _ ≤ 4608*(s : ℝ)^3*(m : ℝ)*E*E1 := hcmp
      _ ≤ 4608*(s : ℝ)^3*(2*((m-1 : ℕ) : ℝ))*E*E1 := by gcongr
      _ = _ := by ring
  have hcmp' := (mul_le_mul_iff_right₀ hm1).mp hlast
  change E1 ≤ 9216*(s : ℝ)^3*E
  by_cases hz : E1=0
  · rw [hz]; positivity
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hE1 (Ne.symm hz))).mp
    convert hcmp' using 1 <;> ring

/-- The variance of the containing function on `S_{n-s}` is at most
`9216 s³ · E[(coefficientRepresentation a)²] + 8s ∑_i I_{R i, V i}`, where `I_{R i, V i}` is
`permAnalyticInfluenceLayer` of the degree-3 array `a` at the one-pair prefix `(R i, V i)`.
The degree-1 layer is bounded by `cubic_containing_quadratic_linear_layer_le` and the degree-2
layer by `exists_cubic_containing_quadratic_top_le`. -/
theorem cubic_containing_quadratic_centered_secondMoment_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)),
      (coefficientRepresentation (cubicContainingQuadratic a R V) π-
        (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation (cubicContainingQuadratic a R V) ρ) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        9216*(s : ℝ)^3*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
        8*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let C := cubicContainingQuadratic a R V
  let F : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation C
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 2 F (coefficientRepresentation_mem_permDegreeLE C)
  have hb1 := cubic_containing_quadratic_linear_layer_le (by omega : 4 ≤ n-s) hs a ha R V b hrep
  obtain ⟨q,H,hq,hH,hC,hq2⟩ := exists_cubic_containing_quadratic_top_le hn (by omega : n ≤ 2*(n-s))
    a ha.coordinateSymmetric R V
  have hrepF (π : Equiv.Perm (Fin m)) : F π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h02 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<2) (b 0) (b 2) (hrep.1 2)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  let S2 : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π^2
  have hS2 : 0 ≤ S2 := by dsimp [S2]; positivity
  have hdual : (∑ π : Equiv.Perm (Fin m), F π*coefficientRepresentation (b 2) π)=S2 := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h02,h12,zero_add,zero_add]
  have horth := normalized_representation_orthogonal_lower (by decide : 1<2) (b 2) (hrep.1 2) H hH
  have htop (π : Equiv.Perm (Fin m)) : F π=coefficientRepresentation q π+H π := congrFun hC π
  have hreplace : (∑ π : Equiv.Perm (Fin m), F π*coefficientRepresentation (b 2) π)=
      ∑ π, coefficientRepresentation q π*coefficientRepresentation (b 2) π := by
    simp_rw [htop,add_mul]
    rw [sum_add_distrib,horth,add_zero]
  rw [hreplace] at hdual
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m)))
    (coefficientRepresentation q) (coefficientRepresentation (b 2))
  rw [hdual] at hcs
  have hcompare : S2 ≤ ∑ π : Equiv.Perm (Fin m), coefficientRepresentation q π^2 := by
    by_cases hz : S2=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hS2 (Ne.symm hz))).mp
      convert hcs using 1 <;> ring
  have hb2 : S2/N ≤ 8*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) :=
    (div_le_div_of_nonneg_right hcompare hN.le).trans hq2
  let c : ℝ := coefficientRepresentation (b 0) (Equiv.refl (Fin m))
  let μ : ℝ := (∑ π : Equiv.Perm (Fin m), F π)/N
  have hc (π : Equiv.Perm (Fin m)) : coefficientRepresentation (b 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hcentered (π : Equiv.Perm (Fin m)) : F π-c=
      coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π := by
    rw [hrepF,hc]
    ring
  have henergy : (∑ π : Equiv.Perm (Fin m), (F π-c)^2) =
      (∑ π, coefficientRepresentation (b 1) π^2)+S2 := by
    have hsquare (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp_rw [hcentered,hsquare]
    simp only [sum_add_distrib,← mul_sum]
    rw [h12]
    dsimp only [S2]
    ring
  have hcenter : (∑ π : Equiv.Perm (Fin m), (F π-μ)^2)/N ≤ (∑ π, (F π-c)^2)/N := by
    have hidentity : (∑ π : Equiv.Perm (Fin m), (F π-c)^2)/N =
        (∑ π, (F π-μ)^2)/N+(c-μ)^2 := by
      dsimp only [μ]
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      change ((∑ π, F π^2)-(2*∑ π, F π)*c+N*c^2)/N =
        ((∑ π, F π^2)-(2*∑ π, F π)*((∑ π, F π)/N)+N*((∑ π, F π)/N)^2)/N+
          (c^2-2*c*((∑ π, F π)/N)+((∑ π, F π)/N)^2)
      field_simp
      ring
    nlinarith only [hidentity,sq_nonneg (c-μ)]
  rw [henergy,add_div] at hcenter
  change _/N ≤ _ at hb1 ⊢
  change (∑ π, (F π-μ)^2)/N ≤ _
  linarith only [hcenter,hb1,hb2]

end
end Slice.SymmetricGroup
