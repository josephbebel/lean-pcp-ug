import Slice.SymmetricGroup.Gram.QuadraticGlobal

/-!
# The degree-two layer of a restricted cubic: avoiding part

Let `a` be a normalized degree-3 coefficient array on `S_n` (Definition 6.1 of
Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*) and fix a prefix
matching `π(R) = V` of `s` pairs. The avoiding part `coefficientAvoidance a R V` keeps the
coefficients whose source tuple avoids `R` and whose target tuple avoids `V`; it is a function on
`S_{n-s}`. The main result, `exists_cubic_avoidance_quadratic_layer_le`, bounds the energy of the
degree-2 layer of its layered normalized representation by
`2²² s² / (n-s)` times the mean square of `coefficientRepresentation a`.

## Main results

* `normalized_quadratic_prefix_mean`: the exact mean of a normalized quadratic function on the
  fiber `π(R) = V`, as the fixed part plus the crossed prefix sums with weight `2/(n-s)` plus the
  full prefix sums with weight `1/((n-s)(n-s-1))`.
* `coordinate_marginal_pairing`, `coefficientAvoidance_marginal_pairing_sq_le`: a pairing of the
  avoiding part with a test depending on all but one source and one target coordinate regroups
  into marginals over the omitted coordinates, and Cauchy–Schwarz bounds it by
  `s² · ∑ a² · ∑ B²`.
* `coefficientAvoidance_cubic_quadratic_pairing_sq_le`: the correlation of the avoiding part with
  a normalized quadratic function `b` on `S_{n-s}`.

The degree-3 layer of the avoiding part is bounded in `Slice.SymmetricGroup.Gram.CubicPrefix`
and its degree-1 layer in `Slice.SymmetricGroup.Gram.CubicLinear`; the containing part of the
restriction is bounded in `Slice.SymmetricGroup.Gram.CubicContaining`, and
`Slice.SymmetricGroup.Gram.CubicFull` combines the parts into a bound on the conditional second
moment.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- `∑_π (coefficientRepresentation a)(π) = (n-d)! · ∑_{S,T} a S T`: each monomial is `1` on
exactly `(n-d)!` permutations. -/
theorem coefficientRepresentation_sum {d n : ℕ} (a : CoefficientArray d n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π) =
      (Nat.factorial (n-d) : ℝ)*∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T := by
  classical
  simp only [coefficientRepresentation]
  rw [sum_comm]
  apply Eq.trans _ (by simp only [mul_sum]; congr 1)
  apply sum_congr rfl
  intro S hS
  rw [sum_comm]
  simp_rw [← mul_sum,sum_permMonomial_eq_factorial]
  rw [← sum_mul]
  ring

/-- `∑_π ∑_i B(i, π i) = (n-1)! · ∑_{i,j} B(i, j)` for every `B : Fin n → Fin n → ℝ`. -/
theorem linear_permutation_sum {n : ℕ} (B : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, B i (π i)) =
      (Nat.factorial (n-1) : ℝ)*∑ i : Fin n, ∑ j : Fin n, B i j := by
  classical
  let b : CoefficientArray 1 n := fun S T => B (S.val 0) (T.val 0)
  have hrepr (π : Equiv.Perm (Fin n)) : coefficientRepresentation b π = ∑ i, B i (π i) :=
    coefficientRepresentation_degreeOne n b π
  have h := coefficientRepresentation_sum b
  simp_rw [hrepr] at h
  have hmass : (∑ S : OrderedTuple 1 n, ∑ T : OrderedTuple 1 n, b S T) =
      ∑ i : Fin n, ∑ j : Fin n, B i j := by
    rw [← Equiv.sum_comp degreeOneSingletonEquiv]
    apply sum_congr rfl
    intro i hi
    exact (Equiv.sum_comp degreeOneSingletonEquiv (fun T => b (orderedTupleSingleton i) T)).symm
  rw [hmass] at h
  exact h

/-- For a normalized degree-2 array, the total sum of the avoiding coefficients equals
`∑_{i,j,k,l} a((R i, R j), (V k, V l))`, a sum over prefix coordinates only. -/
theorem quadratic_avoiding_coefficient_sum {s n : ℕ}
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple 2 (n-s), ∑ T : OrderedTuple 2 (n-s), coefficientAvoidance a R V S T) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
        rawCoefficient a ![R.val i,R.val j] ![V.val k,V.val l] := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  have hm := quadratic_coordinate_marginal_pairing (coefficientAvoidance a R V) 0 0 (fun _ _ => (1 : ℝ))
  simp only [mul_one] at hm
  rw [hm]
  simp_rw [coefficientAvoidance_coordinate_marginal a ha R V]
  have hval (i j : Fin s) (x y : Fin (n-s)) :
      rawCoefficient a (Fin.insertNth 0 (R.val i) (fun _ : Fin 1 => U x))
        (Fin.insertNth 0 (V.val j) (fun _ : Fin 1 => W y)) =
      rawCoefficient a ![R.val i,U x] ![V.val j,W y] := by
    congr 1 <;> funext q <;> fin_cases q <;> simp
  rw [← Equiv.sum_comp degreeOneSingletonEquiv]
  conv_lhs => enter [2,x]; rw [← Equiv.sum_comp degreeOneSingletonEquiv]
  change (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ i : Fin s, ∑ j : Fin s,
    rawCoefficient a (Fin.insertNth (0 : Fin 2) (R.val i) (fun _ : Fin 1 => U x))
      (Fin.insertNth (0 : Fin 2) (V.val j) (fun _ : Fin 1 => W y))) = _
  simp_rw [hval]
  change (∑ x : Fin (n-s), ∑ y : Fin (n-s), ∑ i : Fin s, ∑ j : Fin s,
    rawCoefficient a ![R.val i,U x] ![V.val j,W y]) = _
  have hboundary (i j : Fin s) :
      (∑ x : Fin (n-s), ∑ y : Fin (n-s), rawCoefficient a ![R.val i,U x] ![V.val j,W y]) =
        ∑ k : Fin s, ∑ l : Fin s, rawCoefficient a ![R.val i,R.val k] ![V.val j,V.val l] := by
    have h := normalized_raw_update_prefix_complements a ha 1 1 ![R.val i,R.val i] ![V.val j,V.val j] R V
    convert h using 1 <;> apply sum_congr rfl <;> intro x hx <;> apply sum_congr rfl <;> intro y hy <;>
      congr 1 <;> funext q <;> fin_cases q <;> simp [U,W,Function.update] <;> rfl
  calc
    _ = ∑ i : Fin s, ∑ j : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s),
        rawCoefficient a ![R.val i,U x] ![V.val j,W y] := by
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
    _ = ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
        rawCoefficient a ![R.val i,R.val k] ![V.val j,V.val l] := by simp_rw [hboundary]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]

/-- For a normalized degree-2 array, the total sum of `quadraticContainingMatrix a R V` equals
`2 ∑_{i,j,k} a((R i, R j), (V i, V k))`. -/
theorem quadratic_containing_matrix_sum {s n : ℕ}
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n) :
    (∑ x : Fin (n-s), ∑ y : Fin (n-s), quadraticContainingMatrix a R V x y) =
      2*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        rawCoefficient a ![R.val i,R.val j] ![V.val i,V.val k] := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  have hboundary (i : Fin s) :
      (∑ x : Fin (n-s), ∑ y : Fin (n-s), rawCoefficient a ![R.val i,U x] ![V.val i,W y]) =
        ∑ j : Fin s, ∑ k : Fin s, rawCoefficient a ![R.val i,R.val j] ![V.val i,V.val k] := by
    have h := normalized_raw_update_prefix_complements a ha 1 1 ![R.val i,R.val i] ![V.val i,V.val i] R V
    convert h using 1 <;> apply sum_congr rfl <;> intro x hx <;> apply sum_congr rfl <;> intro y hy <;>
      congr 1 <;> funext q <;> fin_cases q <;> simp [U,W,Function.update] <;> rfl
  dsimp only [quadraticContainingMatrix]
  simp only [← mul_sum]
  congr 1
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl (fun i hi => hboundary i)

/-- The mean of a normalized quadratic function on the fiber `π(R) = V`, for `2 ≤ n - s`: the fixed
part `quadraticFixedPart a R V`, plus `2/(n-s)` times the crossed sums
`∑ a((R i, R j), (V i, V k))`, plus `1/((n-s)(n-s-1))` times the full sums
`∑ a((R i, R j), (V k, V l))`. -/
theorem normalized_quadratic_prefix_mean {s n : ℕ} (hn : 2 ≤ n-s)
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) =
      quadraticFixedPart a R V+
        (2/((n-s : ℕ) : ℝ))*∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          rawCoefficient a ![R.val i,R.val j] ![V.val i,V.val k]+
        (1/(((n-s : ℕ) : ℝ)*((n-s-1 : ℕ) : ℝ)))*
          ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
            rawCoefficient a ![R.val i,R.val j] ![V.val k,V.val l] := by
  classical
  let m := n-s
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  have hm1 : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by dsimp [m]; omega)
  have hfact2 : (Nat.factorial m : ℝ) = (m : ℝ)*((m-1 : ℕ) : ℝ)*(Nat.factorial (m-2) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 2) (by dsimp [m]; omega)
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  simp_rw [quadratic_prefix_restriction_eq a ha.coordinateSymmetric R V]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    coefficientRepresentation_sum,linear_permutation_sum]
  rw [quadratic_avoiding_coefficient_sum a ha R V,quadratic_containing_matrix_sum a ha R V]
  simp only [Fintype.card_perm,Fintype.card_fin]
  change ((Nat.factorial (m-2) : ℝ)*_+(Nat.factorial (m-1) : ℝ)*(2*_)+
    (Nat.factorial m : ℝ)*_)/(Nat.factorial m : ℝ) = quadraticFixedPart a R V+
      (2/(m : ℝ))*_+(1/((m : ℝ)*((m-1 : ℕ) : ℝ)))*_
  field_simp
  rw [hfact2]
  have hpred : (Nat.factorial (m-1) : ℝ) = ((m-1 : ℕ) : ℝ)*(Nat.factorial (m-2) : ℝ) := by
    exact_mod_cast (by simpa [Nat.sub_sub] using (Nat.mul_factorial_pred (by dsimp [m]; omega : m-1 ≠ 0)).symm)
  rw [hpred]
  ring

/-- Regrouping by omitted coordinates: pairing `a` with a test `B` that ignores source coordinate
`r` and target coordinate `t` equals pairing `B` with the marginals
`∑_{i,j} a(insert i at r into P, insert j at t into Q)`. -/
theorem coordinate_marginal_pairing {k n : ℕ} (a : CoefficientArray (k+1) n)
    (r t : Fin (k+1)) (B : (Fin k → Fin n) → (Fin k → Fin n) → ℝ) :
    (∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n,
      a S T*B (fun q => S.val (r.succAbove q)) (fun q => T.val (t.succAbove q))) =
      ∑ P : OrderedTuple k n, ∑ Q : OrderedTuple k n,
        (∑ i : Fin n, ∑ j : Fin n, rawCoefficient a (r.insertNth i P.val) (t.insertNth j Q.val))*
          B P.val Q.val := by
  classical
  let M (P Q : Fin k → Fin n) : ℝ :=
    (∑ i : Fin n, ∑ j : Fin n, rawCoefficient a (r.insertNth i P) (t.insertNth j Q))*B P Q
  have hnoninj (q0 : Fin (k+1)) (P : Fin k → Fin n) (hP : ¬Function.Injective P) (i : Fin n) :
      ¬Function.Injective (q0.insertNth i P : Fin (k+1) → Fin n) := by
    intro h
    apply hP
    intro x y hxy
    apply Fin.succAbove_right_injective (p := q0)
    apply h
    simpa only [Fin.insertNth_apply_succAbove] using hxy
  have hleft (P Q : Fin k → Fin n) (hP : ¬Function.Injective P) : M P Q=0 := by
    simp only [M,rawCoefficient,dite_eq_right (hnoninj r P hP _),sum_const_zero,zero_mul]
  have hright (P Q : Fin k → Fin n) (hQ : ¬Function.Injective Q) : M P Q=0 := by
    dsimp only [M]
    suffices (∑ i : Fin n, ∑ j : Fin n, rawCoefficient a (r.insertNth i P) (t.insertNth j Q))=0 by rw [this,zero_mul]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    by_cases hP : Function.Injective (r.insertNth i P : Fin (k+1) → Fin n) <;>
      simp only [rawCoefficient,hP,hnoninj t Q hQ j,dite_false,dite_true]
  have hordered : (∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n, M P Q) =
      ∑ P : OrderedTuple k n, ∑ Q : OrderedTuple k n, M P.val Q.val := by
    have hQ (P : Fin k → Fin n) : (∑ Q : Fin k → Fin n, M P Q) =
        ∑ Q : OrderedTuple k n, M P Q.val := by
      change _ = ∑ Q : {Q : Fin k → Fin n // Function.Injective Q}, M P Q.val
      rw [← sum_subtype (s := (univ : Finset (Fin k → Fin n)).filter Function.Injective)
        (by simp) (M P),sum_filter]
      apply sum_congr rfl
      intro Q hQ
      by_cases h : Function.Injective Q
      · simp [h]
      · simp [h,hright P Q h]
    simp_rw [hQ]
    change _ = ∑ P : {P : Fin k → Fin n // Function.Injective P}, ∑ Q : OrderedTuple k n, M P.val Q.val
    rw [← sum_subtype (s := (univ : Finset (Fin k → Fin n)).filter Function.Injective)
      (by simp) (fun P => ∑ Q : OrderedTuple k n, M P Q.val),sum_filter]
    apply sum_congr rfl
    intro P hP
    by_cases h : Function.Injective P
    · simp [h]
    · simp [h,hleft P _ h]
  rw [raw_coefficient_pair_sum a (fun S T => B (fun q => S (r.succAbove q)) (fun q => T (t.succAbove q)))]
  let hr := Fin.insertNthEquiv (fun _ : Fin (k+1) => Fin n) r
  let ht := Fin.insertNthEquiv (fun _ : Fin (k+1) => Fin n) t
  rw [← Equiv.sum_comp hr]
  simp only [hr,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_succAbove]
  conv_lhs => enter [2,i,2,P]; rw [← Equiv.sum_comp ht]
  simp only [ht,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,Fin.insertNth_apply_succAbove]
  rw [sum_comm]
  conv_lhs => enter [2,P,2,i]; rw [sum_comm]
  conv_lhs => enter [2,P]; rw [sum_comm]
  have hM : (∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n,
      ∑ i : Fin n, ∑ j : Fin n,
        rawCoefficient a (r.insertNth i P) (t.insertNth j Q)*B P Q) =
      ∑ P : Fin k → Fin n, ∑ Q : Fin k → Fin n, M P Q := by
    simp only [M,sum_mul]
  rw [hM,hordered]

/-- The squared pairing of the avoiding part of a normalized degree-`(k+1)` array with a test `B`
that ignores one source and one target coordinate is at most `s² · ∑ a² · ∑ B²`. -/
theorem coefficientAvoidance_marginal_pairing_sq_le {s k n : ℕ}
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a) (R V : OrderedTuple s n)
    (r t : Fin (k+1)) (B : (Fin k → Fin (n-s)) → (Fin k → Fin (n-s)) → ℝ) :
    (∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s),
      coefficientAvoidance a R V S T*
        B (fun q => S.val (r.succAbove q)) (fun q => T.val (t.succAbove q)))^2 ≤
      (s : ℝ)^2*(∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2)*
        ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), B P.val Q.val^2 := by
  classical
  rw [coordinate_marginal_pairing]
  let M (P Q : OrderedTuple k (n-s)) : ℝ :=
    ∑ i : Fin (n-s), ∑ j : Fin (n-s),
      rawCoefficient (coefficientAvoidance a R V) (r.insertNth i P.val) (t.insertNth j Q.val)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (OrderedTuple k (n-s) × OrderedTuple k (n-s)))
    (fun PQ => M PQ.1 PQ.2) (fun PQ => B PQ.1.val PQ.2.val)
  simp only [Fintype.sum_prod_type] at hcs
  have hmass := coefficientAvoidance_coordinate_marginal_mass_le a ha R V r t
  exact hcs.trans (mul_le_mul_of_nonneg_right hmass (by positivity))

/-- An injection `Fin k → Fin (k+1)` is `r.succAbove ∘ σ` for some omitted point `r` and some
permutation `σ` of `Fin k`. -/
theorem coordinate_injection_eq_succAbove {k : ℕ} (I : Fin k → Fin (k+1))
    (hI : Function.Injective I) :
    ∃ r : Fin (k+1), ∃ σ : Equiv.Perm (Fin k), ∀ q, I q=r.succAbove (σ q) := by
  classical
  have hnot : ¬Function.Surjective I := by
    intro h
    have hc := Fintype.card_le_of_surjective I h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨r,hr⟩ := not_forall.mp hnot
  have hpre (q : Fin k) : ∃ z : Fin k, r.succAbove z=I q :=
    Fin.exists_succAbove_eq (by intro h; exact hr ⟨q,h⟩)
  let f : Fin k → Fin k := fun q => (hpre q).choose
  have hf (q : Fin k) : r.succAbove (f q)=I q := (hpre q).choose_spec
  have hinj : Function.Injective f := by
    intro q p h
    apply hI
    rw [← hf q,← hf p,h]
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  exact ⟨r,σ,fun q => (hf q).symm⟩

/-- The bound of `coefficientAvoidance_marginal_pairing_sq_le` for a test `b` read off along
arbitrary coordinate maps `I J : Fin k → Fin (k+1)` (trivially when one of them is not injective).
-/
theorem coefficientAvoidance_coordinate_test_sq_le {s k n : ℕ}
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a)
    (R V : OrderedTuple s n) (b : CoefficientArray k (n-s))
    (I J : Fin k → Fin (k+1)) :
    (∑ S : OrderedTuple (k+1) (n-s), ∑ T : OrderedTuple (k+1) (n-s),
      coefficientAvoidance a R V S T*rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q)))^2 ≤
      (s : ℝ)^2*(∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2)*
        ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), b P Q^2 := by
  classical
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨r,σ,hσ⟩ := coordinate_injection_eq_succAbove I hI
      obtain ⟨t,τ,hτ⟩ := coordinate_injection_eq_succAbove J hJ
      let B (P Q : Fin k → Fin (n-s)) : ℝ :=
        rawCoefficient b (fun q => P (σ q)) (fun q => Q (τ q))
      have hS (S : OrderedTuple (k+1) (n-s)) :
          (fun q => S.val (r.succAbove (σ q)))=(fun q => S.val (I q)) := by
        funext q
        rw [hσ]
      have hT (T : OrderedTuple (k+1) (n-s)) :
          (fun q => T.val (t.succAbove (τ q)))=(fun q => T.val (J q)) := by
        funext q
        rw [hτ]
      have hB (P Q : OrderedTuple k (n-s)) :
          B P.val Q.val=b (orderedTupleReindex σ P) (orderedTupleReindex τ Q) := by
        change rawCoefficient b (orderedTupleReindex σ P).val (orderedTupleReindex τ Q).val = _
        simp only [rawCoefficient,dite_eq_left (orderedTupleReindex σ P).property,
          dite_eq_left (orderedTupleReindex τ Q).property]
        rfl
      have hmass : (∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), B P.val Q.val^2) =
          ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), b P Q^2 := by
        simp_rw [hB]
        change (∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
          b (orderedTupleReindexEquiv σ P) (orderedTupleReindexEquiv τ Q)^2) = _
        calc
          _ = ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s),
              b P (orderedTupleReindexEquiv τ Q)^2 :=
            Equiv.sum_comp (orderedTupleReindexEquiv σ)
              (fun P : OrderedTuple k (n-s) => ∑ Q : OrderedTuple k (n-s), b P (orderedTupleReindexEquiv τ Q)^2)
          _ = _ := sum_congr rfl (fun P hP => Equiv.sum_comp (orderedTupleReindexEquiv τ) (fun Q => b P Q^2))
      have h := coefficientAvoidance_marginal_pairing_sq_le a ha R V r t B
      dsimp only [B] at h
      simp_rw [hS,hT] at h
      change _ ≤ (s : ℝ)^2*(∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2)*
        ∑ P : OrderedTuple k (n-s), ∑ Q : OrderedTuple k (n-s), B P.val Q.val^2 at h
      rw [hmass] at h
      exact h
    · have hbad (T : OrderedTuple (k+1) (n-s)) :
          ¬Function.Injective (fun q => T.val (J q)) := fun h => hJ (by intro i j hij; exact h (congrArg T.val hij))
      have hz (S T : OrderedTuple (k+1) (n-s)) :
          rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))=0 := by
        by_cases hS : Function.Injective (fun q => S.val (I q)) <;>
          simp only [rawCoefficient,hS,hbad T,dite_true,dite_false]
      simp only [hz,mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · have hbad (S : OrderedTuple (k+1) (n-s)) :
        ¬Function.Injective (fun q => S.val (I q)) := fun h => hI (by intro i j hij; exact h (congrArg S.val hij))
    simp only [rawCoefficient,dite_eq_right (hbad _),mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- The case `k = 2` of `coefficientAvoidance_coordinate_test_sq_le`, with the quadratic test
read at source positions `(i, j)` and target positions `(k, l)` in either order. -/
theorem coefficientAvoidance_cubic_quadratic_coordinate_sq_le {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (b : CoefficientArray 2 (n-s)) (i j k l : Fin 3) :
    (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s),
      coefficientAvoidance a R V S T*rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l])^2 ≤
      (s : ℝ)^2*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
        ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by

  have h := coefficientAvoidance_coordinate_test_sq_le a ha R V b ![i,j] ![k,l]
  have hvec (X : Fin 3 → Fin (n-s)) (r t : Fin 3) :
      (fun q => X ((![r,t] : Fin 2 → Fin 3) q))=![X r,X t] := by
    funext q
    fin_cases q <;> rfl
  simpa only [hvec] using h

/-- For `6 ≤ n - s` and normalized `a` (degree 3) and `b` (degree 2 on `S_{n-s}`), the squared mean
of `coefficientRepresentation (coefficientAvoidance a R V) · coefficientRepresentation b` is at most
`2¹⁵ s² / ((n-s)(n-s-1)(n-s-2))² · ∑ a² · ∑ b²`. -/
theorem coefficientAvoidance_cubic_quadratic_pairing_sq_le {s n : ℕ}
    (hn : 6 ≤ n-s) (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a)
    (R V : OrderedTuple s n) (b : CoefficientArray 2 (n-s)) (hb : IsNormalizedArray 2 b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (32768*(s : ℝ)^2/(((n-s : ℕ) : ℝ)*((n-s-1 : ℕ) : ℝ)*((n-s-2 : ℕ) : ℝ))^2)*
        (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
          ∑ P : OrderedTuple 2 (n-s), ∑ Q : OrderedTuple 2 (n-s), b P Q^2 := by
  classical
  let m := n-s
  let A := coefficientAvoidance a R V
  let K (i j k l : Fin 3) : ℝ := ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
    A S T*rawCoefficient b ![S.val i,S.val j] ![T.val k,T.val l]
  let C : ℝ := (s : ℝ)^2*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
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
    coefficientAvoidance_cubic_quadratic_coordinate_sq_le a ha R V b i j k l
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

/-- For `8 ≤ n - s` and `s ≤ n - s`, the avoiding part of a normalized degree-3 array has a layered
normalized representation `b` whose degree-2 layer satisfies
`E[(b 2)²] ≤ (2²² s² / (n-s)) · E[(coefficientRepresentation a)²]`. The layer is tested against the
avoiding part with `coefficientAvoidance_cubic_quadratic_pairing_sq_le`; the other layers are
orthogonal to it. -/
theorem exists_cubic_avoidance_quadratic_layer_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    ∃ b : ∀ k, CoefficientArray k (n-s),
      IsLayeredNormalizedRepresentation 3 (coefficientRepresentation (coefficientAvoidance a R V)) b ∧
        (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 2) π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            ((4194304*(s : ℝ)^2)/((n-s : ℕ) : ℝ))*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M3 : ℝ := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2
  let A := coefficientAvoidance a R V
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm2 : (0 : ℝ) < ((m-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hD : 0 < D := by dsimp [D]; positivity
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
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 3 (coefficientRepresentation A)
    (coefficientRepresentation_mem_permDegreeLE A)
  refine ⟨b,hrep,?_⟩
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
    have hh := (div_le_iff₀ (sq_pos_of_pos hm)).mp h
    nlinarith only [hh,mul_nonneg (sq_nonneg (m : ℝ)) hE2]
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
  have hpair := coefficientAvoidance_cubic_quadratic_pairing_sq_le (by omega : 6 ≤ n-s) a ha R V (b 2) (hrep.1 2)
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : E2^2 ≤ (32768*(s : ℝ)^2*M3*M2)/D^2 := by
    convert hpair using 1
    dsimp only [M3,M2,D,m]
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
  have hupper : (m : ℝ)^6*E2^2 ≤ 4194304*(s : ℝ)^2*(m : ℝ)^5*E*E2 := by
    calc
      _ ≤ (16*D^2)*E2^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg E2)
      _ ≤ 16*(32768*(s : ℝ)^2*M3*M2) := by nlinarith only [hclear]
      _ ≤ 16*(32768*(s : ℝ)^2*(8*(m : ℝ)^3*E)*((m : ℝ)^2*E2)) := by gcongr
      _ = _ := by ring
  have hcmp : (m : ℝ)*E2^2 ≤ 4194304*(s : ℝ)^2*E*E2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hm 5)).mp
    convert hupper using 1 <;> ring
  change E2 ≤ ((4194304*(s : ℝ)^2)/(m : ℝ))*E
  by_cases hz : E2=0
  · rw [hz]
    positivity
  · have hpos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hz)
    have hlast : (m : ℝ)*E2 ≤ 4194304*(s : ℝ)^2*E := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      convert hcmp using 1 <;> ring
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hm).mpr (by linarith only [hlast])

end
end Slice.SymmetricGroup
