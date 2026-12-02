import Slice.SymmetricGroup.Gram.QuadraticAvoidance

/-!
# Restrictions of a degree-two layer to a fixed prefix

For a degree-two coefficient array `a` and ordered `s`-tuples `R`, `V`, the restriction of
`f = coefficientRepresentation a` to the permutations sending `R` to `V` splits into three parts
(`quadratic_prefix_restriction_eq`): the degree-two layer on `S_{n-s}` of the coefficients
avoiding the prefix (`coefficientAvoidance`), a linear statistic whose matrix
`quadraticContainingMatrix` collects the coefficients with exactly one source in `R` (with
factor two for the two placements), and the constant `quadraticFixedPart`. The centred second
moment of the linear part is bounded by the singleton analytic influences of `a` at the pairs
`(R i, V i)`, which gives a bound on the conditional second moment of `f` on `π(R) = V`
(`quadratic_restriction_secondMoment_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- The linear part of the restriction of a degree-two layer to `π(R) = V`: entry `(x, y)` is
`2 ∑_i a((R i, x'), (V i, y'))`, where `x'`, `y'` are the `x`-th and `y`-th points outside `R`
and outside `V`. -/
def quadraticContainingMatrix {s n : ℕ} (a : CoefficientArray 2 n) (R V : OrderedTuple s n) :
    Fin (n-s) → Fin (n-s) → ℝ := fun x y =>
  2*∑ i : Fin s, rawCoefficient a
    ![R.val i,orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ x]
    ![V.val i,orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ y]

/-- The constant part of the restriction of a degree-two layer to `π(R) = V`:
`∑_{i,j} a((R i, R j), (V i, V j))`. -/
def quadraticFixedPart {s n : ℕ} (a : CoefficientArray 2 n) (R V : OrderedTuple s n) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, rawCoefficient a ![R.val i,R.val j] ![V.val i,V.val j]

/-- For a coordinate-symmetric degree-two array, the restriction of `f` to `π(R) = V`, with `π`
acting as `ρ` on the remaining points, is the avoiding layer at `ρ` plus the linear statistic
`∑_x quadraticContainingMatrix a R V x (ρ x)` plus `quadraticFixedPart a R V`. -/
theorem quadratic_prefix_restriction_eq {s n : ℕ} (a : CoefficientArray 2 n)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) (ρ : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation a (prefixExtendPermutation R V ρ) =
      coefficientRepresentation (coefficientAvoidance a R V) ρ+
        (∑ x : Fin (n-s), quadraticContainingMatrix a R V x (ρ x))+quadraticFixedPart a R V := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  have hsplit (f : Fin n → ℝ) :
      (∑ x : Fin n, f x) = (∑ i : Fin s, f (R.val i))+(∑ x : Fin (n-s), f (U x)) := by
    have h := Equiv.sum_comp (orderedTupleSumEquiv R) f
    simpa only [Fintype.sum_sum_type,orderedTupleSumEquiv_inl,orderedTupleSumEquiv_inr,U] using h.symm
  have hsym (x y z w : Fin n) : rawCoefficient a ![x,y] ![z,w] = rawCoefficient a ![y,x] ![w,z] := by
    let σ := Equiv.swap (0 : Fin 2) 1
    have hS : (fun q => (![x,y] : Fin 2 → Fin n) (σ q)) = ![y,x] := by
      funext q
      fin_cases q <;> simp [σ]
    have hT : (fun q => (![z,w] : Fin 2 → Fin n) (σ q)) = ![w,z] := by
      funext q
      fin_cases q <;> simp [σ]
    have h := rawCoefficient_reindex a ha σ ![x,y] ![z,w]
    rw [hS,hT] at h
    exact h.symm
  have hcross :
      (∑ x : Fin (n-s), ∑ i : Fin s, rawCoefficient a ![U x,R.val i] ![W (ρ x),V.val i]) =
      ∑ i : Fin s, ∑ x : Fin (n-s), rawCoefficient a ![R.val i,U x] ![V.val i,W (ρ x)] := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro x hx
    exact hsym _ _ _ _
  have havoid : coefficientRepresentation (coefficientAvoidance a R V) ρ =
      ∑ x : Fin (n-s), ∑ y : Fin (n-s), rawCoefficient a ![U x,U y] ![W (ρ x),W (ρ y)] := by
    rw [DegreeTwo.degreeTwo_representation_raw_sum]
    simp_rw [rawCoefficient_coefficientAvoidance]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    congr 1 <;> funext q <;> fin_cases q <;> rfl
  have hlinear : (∑ x : Fin (n-s), quadraticContainingMatrix a R V x (ρ x)) =
      2*∑ i : Fin s, ∑ x : Fin (n-s), rawCoefficient a ![R.val i,U x] ![V.val i,W (ρ x)] := by
    dsimp only [quadraticContainingMatrix]
    rw [← mul_sum,sum_comm]
  rw [DegreeTwo.degreeTwo_representation_raw_sum,hsplit]
  have hR (i : Fin s) : prefixExtendPermutation R V ρ (R.val i)=V.val i :=
    prefixExtendPermutation_prefix R V ρ i
  have hU (x : Fin (n-s)) : prefixExtendPermutation R V ρ (U x)=W (ρ x) :=
    prefixExtendPermutation_complement R V ρ x
  simp_rw [hsplit,hR,hU]
  simp only [sum_add_distrib]
  change _ = coefficientRepresentation (coefficientAvoidance a R V) ρ+_+_
  rw [havoid,hlinear]
  dsimp only [quadraticFixedPart]
  rw [hcross]
  ring

theorem quadratic_containing_matrix_mass_le {s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray 2 n) (R V : OrderedTuple s n) :
    (∑ x : Fin (n-s), ∑ y : Fin (n-s), quadraticContainingMatrix a R V x y^2) ≤
      (s : ℝ)*(n : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let H (i : Fin s) (x y : Fin (n-s)) : ℝ := rawCoefficient a ![R.val i,U x] ![V.val i,W y]
  have hne (A : OrderedTuple s n) (i : Fin s) (x : Fin (n-s)) :
      A.val i ≠ orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x := by
    intro h
    exact orderedTupleEmbeddingComplement_mem ⟨A.val,A.property⟩ x (mem_image.mpr ⟨i,mem_univ _,h⟩)
  let tuple (A : OrderedTuple s n) (i : Fin s) (x : Fin (n-s)) : OrderedTuple 2 n :=
    ⟨![A.val i,orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ x],injectiveTwo_vector (hne A i x)⟩
  have htuple (A : OrderedTuple s n) (i : Fin s) : Function.Injective (tuple A i) := by
    intro x y h
    exact (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      (congrArg (fun S : OrderedTuple 2 n => S.val 1) h)
  have hguard (A : OrderedTuple s n) (i : Fin s) (x : Fin (n-s)) :
      orderedTuplePrefixPart (by decide : 1 ≤ 2) (tuple A i x)=orderedTupleSingleton (A.val i) := by
    apply Subtype.ext
    funext q
    fin_cases q
    rfl
  have hraw (i : Fin s) (x y : Fin (n-s)) : H i x y = a (tuple R i x) (tuple V i y) := by
    change rawCoefficient a (tuple R i x).val (tuple V i y).val = _
    simp only [rawCoefficient,dite_eq_left (tuple R i x).property,dite_eq_left (tuple V i y).property]
    rfl
  have hselect (i : Fin s) : 4*(∑ x : Fin (n-s), ∑ y : Fin (n-s), H i x y^2) ≤
      (n : ℝ)*permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    let X := Fin (n-s) × Fin (n-s)
    let Y := OrderedTuple 2 n × OrderedTuple 2 n
    let f : X → Y := fun xy => (tuple R i xy.1,tuple V i xy.2)
    let G : Y → ℝ := fun ST =>
      if orderedTuplePrefixPart (by decide : 1 ≤ 2) ST.1=orderedTupleSingleton (R.val i) ∧
          orderedTuplePrefixPart (by decide : 1 ≤ 2) ST.2=orderedTupleSingleton (V.val i)
      then a ST.1 ST.2^2 else 0
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (htuple R i (congrArg Prod.fst h)) (htuple V i (congrArg Prod.snd h))
    have hmass : (∑ x : Fin (n-s), ∑ y : Fin (n-s), H i x y^2) ≤ ∑ ST : Y, G ST := by
      have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
        (f := fun xy => H i xy.1 xy.2^2) (g := G) f
        (fun x hx y hy hxy => hf hxy) (subset_univ _)
        (by intro xy hxy; simp only [G,f,hguard,eq_self,true_and,ite_true,hraw]; exact le_rfl)
        (by intro ST hST hnot; dsimp only [G]; split_ifs <;> positivity)
      simpa only [X,Fintype.sum_prod_type] using h
    have hI := influence_eq_prefix_sum (by decide : 1 ≤ 2) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hI' : (n : ℝ)*permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) = 4*∑ ST : Y, G ST := by
      rw [hI]
      simp only [Y,G,Fintype.sum_prod_type]
      norm_num
      field_simp
    rw [hI']
    exact mul_le_mul_of_nonneg_left hmass (by norm_num)
  have hpoint (x y : Fin (n-s)) : quadraticContainingMatrix a R V x y^2 ≤
      4*(s : ℝ)*∑ i : Fin s, H i x y^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s)) (fun i => H i x y) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    change (2*∑ i : Fin s, H i x y)^2 ≤ _
    nlinarith only [h]
  have hsum : (∑ x : Fin (n-s), ∑ y : Fin (n-s), quadraticContainingMatrix a R V x y^2) ≤
      4*(s : ℝ)*∑ i : Fin s, ∑ x : Fin (n-s), ∑ y : Fin (n-s), H i x y^2 := by
    calc
      _ ≤ ∑ x : Fin (n-s), ∑ y : Fin (n-s), 4*(s : ℝ)*∑ i : Fin s, H i x y^2 :=
        sum_le_sum (fun x hx => sum_le_sum (fun y hy => hpoint x y))
      _ = _ := by
        simp only [mul_sum]
        conv_lhs => enter [2,x]; rw [sum_comm]
        rw [sum_comm]
  have hselected := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin s))) => hselect i)
  simp only [← mul_sum] at hselected
  have hscaled := mul_le_mul_of_nonneg_left hselected (by positivity : (0 : ℝ) ≤ s)
  exact hsum.trans (by convert hscaled using 1 <;> ring)

/-- The variance of the linear part of the restriction is at most
`2s ∑_i I^A_{(R i),(V i)}` (degree-two layers), when `n - s ≥ 2` and `n ≤ 2(n - s - 1)`. -/
theorem quadratic_containing_centered_square_le {s n : ℕ}
    (hn : 2 ≤ n-s) (hbalance : n ≤ 2*(n-s-1))
    (a : CoefficientArray 2 n) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)),
      ((∑ x : Fin (n-s), quadraticContainingMatrix a R V x (π x))-
        (∑ x : Fin (n-s), ∑ y : Fin (n-s), quadraticContainingMatrix a R V x y)/((n-s : ℕ) : ℝ))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        2*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  have h := DegreeTwo.linear_permutation_centered_square_le hn (quadraticContainingMatrix a R V)
  have hmass := quadratic_containing_matrix_mass_le (by omega : 0 < n) a R V
  have hp : (0 : ℝ) < ((n-s-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-s-1)
  have hratio : (n : ℝ)/((n-s-1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast hbalance
  have henergy : 0 ≤ ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  calc
    _ ≤ (1/((n-s-1 : ℕ) : ℝ))*(s*(n : ℝ)*∑ i : Fin s,
        permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) :=
      h.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = ((n : ℝ)/((n-s-1 : ℕ) : ℝ))*(s*∑ i : Fin s,
        permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
          (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) := by ring
    _ ≤ 2*(s*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

/-- The conditional second moment of a normalized degree-two layer `f` on `π(R) = V` is at most
the square of its conditional mean, plus `(48 + 768 s²) E[f²]`, plus
`6s ∑_i I^A_{(R i),(V i)}`, the degree-two layers of the singleton analytic influences at the
pairs `(R i, V i)`. The hypotheses are `n - s ≥ 8` and `n ≤ 2(n - s - 1)`. -/
theorem quadratic_restriction_secondMoment_le {s n : ℕ}
    (hn : 8 ≤ n-s) (hbalance : n ≤ 2*(n-s-1))
    (a : CoefficientArray 2 n) (ha : IsNormalizedArray 2 a) (R V : OrderedTuple s n) :
    permCondSq (coefficientRepresentation a) R V ≤
      ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2+
      (48+768*(s : ℝ)^2)*
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
      6*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let A := coefficientAvoidance a R V
  let M : ℝ := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM : M ≤ (n : ℝ)^2*E := by
    have h := coefficient_energy_le_factorial_mean (by omega : 2 ≤ n) a ha
    have h' : (4*M)/(n : ℝ)^2 ≤ 2*E := by
      norm_num at h
      convert h using 1
      dsimp only [M,E]
      ring
    have hh := (div_le_iff₀ (sq_pos_of_pos hn0)).mp h'
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hE]
  have hm1 : 0 < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hmn : ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hn2 : (n : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast hbalance
  have hM' : M ≤ 4*(m : ℝ)*((m-1 : ℕ) : ℝ)*E := by
    calc
      _ ≤ (n : ℝ)^2*E := hM
      _ ≤ (2*((m-1 : ℕ) : ℝ))^2*E := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hmn) (mul_nonneg hm1.le hE)]
  obtain ⟨b,hrep,hb1⟩ := exists_quadratic_avoidance_linear_layer_le (by omega : 4 ≤ n-s)
    (by omega : s ≤ n-s) a ha R V
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  let S2 : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π^2
  have hS2 : 0 ≤ S2 := by dsimp [S2]; positivity
  have h02 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<2) (b 0) (b 2) (hrep.1 2)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 2) π)=S2 := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two,S2]
    rw [h02,h12,zero_add,zero_add]
  have hb2 : S2/N ≤ 16*E := by
    have hpair := normalized_bilinear_moment_sq_le (by dsimp [m]; omega : 4*2 ≤ m) A (b 2)
      (isCoordinateSymmetric_coefficientAvoidance a ha.coordinateSymmetric R V) (hrep.1 2)
    rw [hdual] at hpair
    have hS : S2 ≤ 4*(Nat.factorial (m-2) : ℝ)*M := by
      have hA := coefficientAvoidance_mass_le a R V
      change (∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, A S T^2) ≤ M at hA
      have hu : S2^2 ≤ (4*(Nat.factorial (m-2) : ℝ)*M)*S2 := by
        norm_num at hpair
        exact hpair.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA (by positivity)) hS2)
      by_cases hz : S2=0
      · rw [hz]; positivity
      · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne hS2 (Ne.symm hz))).mp (by simpa only [pow_two,mul_comm] using hu)
    have hfact : N = (m : ℝ)*((m-1 : ℕ) : ℝ)*(Nat.factorial (m-2) : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (n := m) (k := 2) (by dsimp [m]; omega)
      dsimp only [N]
      simp only [Fintype.card_perm,Fintype.card_fin]
      exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
    have hbound : S2 ≤ N*(16*E) := by
      calc
        _ ≤ 4*(Nat.factorial (m-2) : ℝ)*M := hS
        _ ≤ 4*(Nat.factorial (m-2) : ℝ)*(4*(m : ℝ)*((m-1 : ℕ) : ℝ)*E) := by gcongr
        _ = _ := by rw [hfact]; ring
    exact (div_le_iff₀ hN).mpr (by linarith only [hbound])
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ x : Fin m, quadraticContainingMatrix a R V x (π x)
  let K : ℝ := (∑ x : Fin m, ∑ y : Fin m, quadraticContainingMatrix a R V x y)/(m : ℝ)
  let c : ℝ := coefficientRepresentation (b 0) (Equiv.refl (Fin m))
  have hc (π : Equiv.Perm (Fin m)) : coefficientRepresentation (b 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  let D := c+K+quadraticFixedPart a R V
  let G : Equiv.Perm (Fin m) → ℝ := fun π => coefficientRepresentation a (prefixExtendPermutation R V π)
  have hpoint (π : Equiv.Perm (Fin m)) : (G π-D)^2 ≤
      3*coefficientRepresentation (b 1) π^2+3*coefficientRepresentation (b 2) π^2+3*(L π-K)^2 := by
    have h := quadratic_prefix_restriction_eq a ha.coordinateSymmetric R V π
    rw [hrepF,hc] at h
    change G π = c+coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π+L π+quadraticFixedPart a R V at h
    dsimp only [D]
    rw [h]
    nlinarith [sq_nonneg (coefficientRepresentation (b 1) π-coefficientRepresentation (b 2) π),
      sq_nonneg (coefficientRepresentation (b 1) π-(L π-K)),
      sq_nonneg (coefficientRepresentation (b 2) π-(L π-K))]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hpoint π)
  simp only [sum_add_distrib,← mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN.le
  have hcenter := quadratic_containing_centered_square_le (by omega : 2 ≤ n-s) hbalance a R V
  change _/N ≤ 256*(s : ℝ)^2*E at hb1
  change (∑ π, (L π-K)^2)/N ≤ _ at hcenter
  have hvar : (∑ π, (G π-D)^2)/N ≤ (48+768*(s : ℝ)^2)*E+
      6*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
    rw [add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc] at hdiv
    change _ ≤ 3*((∑ π, coefficientRepresentation (b 1) π^2)/N)+3*(S2/N)+3*((∑ π, (L π-K)^2)/N) at hdiv
    linarith only [hdiv,hb1,hb2,hcenter]
  have hidentity : (∑ π, G π^2)/N = (∑ π, (G π-D)^2)/N+
      ((∑ π, G π)/N)^2-(D-(∑ π, G π)/N)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change (∑ π, G π^2)/N =
      ((∑ π, G π^2)-(2*∑ π, G π)*D+N*D^2)/N+
        ((∑ π, G π)/N)^2-(D^2-2*D*((∑ π, G π)/N)+((∑ π, G π)/N)^2)
    field_simp
    ring
  rw [permCondSq_eq_prefix_complement_mean]
  change (∑ π, G π^2)/N ≤ _
  rw [hidentity]
  change _ ≤ ((∑ π, G π)/N)^2+_+_
  nlinarith only [hvar,sq_nonneg (D-(∑ π, G π)/N)]

end
end Slice.SymmetricGroup
