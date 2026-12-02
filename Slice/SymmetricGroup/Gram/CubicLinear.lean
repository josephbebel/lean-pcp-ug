import Slice.SymmetricGroup.Gram.CubicPrefix

/-!
# The degree-one layer and variance of the avoiding part of a cubic restriction

For a normalized degree-3 coefficient array `a` on `S_n` and a prefix matching `π(R) = V`, this
file bounds the degree-1 layer of the avoiding part `coefficientAvoidance a R V`, a function on
`S_{n-s}`, by `2¹⁵ s²` times the mean square of `coefficientRepresentation a`
(`cubic_avoidance_linear_layer_le`). Combined with the degree-2 bound
`exists_cubic_avoidance_quadratic_layer_le` and the degree-3 bound `cubic_avoidance_top_layer_le`,
this bounds the variance of the avoiding part (`cubic_avoidance_centered_secondMoment_le`). The
proof tests the avoiding part against linear statistics `π ↦ ∑_i B(i, π i)` with zero row and
column sums, whose conditional means are computed exactly in `normalized_linear_prefix_mean`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For `B` with zero row and column sums and `1 ≤ n - s`, the mean of `π ↦ ∑_x B(x, π x)` on the
fiber `π(R) = V` is `∑_i B(R i, V i) + (1/(n-s)) ∑_{i,j} B(R i, V j)`. -/
theorem normalized_linear_prefix_mean {s n : ℕ} (hn : 1 ≤ n-s)
    (B : Fin n → Fin n → ℝ) (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0)
    (R V : OrderedTuple s n) :
    ((∑ π : Equiv.Perm (Fin (n-s)), ∑ x : Fin n, B x (prefixExtendPermutation R V π x)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)) =
        (∑ i : Fin s, B (R.val i) (V.val i))+
          (1/((n-s : ℕ) : ℝ))*(∑ i : Fin s, ∑ j : Fin s, B (R.val i) (V.val j)) := by
  classical
  let m := n-s
  let U : Fin m → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin m → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  have hpoint (π : Equiv.Perm (Fin m)) :
      (∑ x : Fin n, B x (prefixExtendPermutation R V π x)) =
        (∑ i : Fin s, B (R.val i) (V.val i))+(∑ x : Fin m, B (U x) (W (π x))) := by
    have h := (orderedTupleSumEquiv R).sum_comp (fun x => B x (prefixExtendPermutation R V π x))
    simpa only [Fintype.sum_sum_type,orderedTupleSumEquiv_inl,orderedTupleSumEquiv_inr,
      prefixExtendPermutation_prefix,prefixExtendPermutation_complement,U,W,m] using h.symm
  have hmass : (∑ x : Fin m, ∑ y : Fin m, B (U x) (W y)) =
      ∑ i : Fin s, ∑ j : Fin s, B (R.val i) (V.val j) := by
    have h1 (x : Fin m) := sum_complement_prefix_eq_neg V (B (U x)) (hrow (U x))
    change ∀ x : Fin m, (∑ y : Fin m, B (U x) (W y))= -∑ j : Fin s, B (U x) (V.val j) at h1
    simp_rw [h1]
    rw [sum_neg_distrib,sum_comm]
    have h2 (j : Fin s) := sum_complement_prefix_eq_neg R (fun x => B x (V.val j)) (hcol (V.val j))
    change ∀ j : Fin s, (∑ x : Fin m, B (U x) (V.val j))= -∑ i : Fin s, B (R.val i) (V.val j) at h2
    simp_rw [h2]
    rw [sum_neg_distrib,neg_neg,sum_comm]
  have hsum := linear_permutation_sum (fun x y : Fin m => B (U x) (W y))
  have hfact : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
      (m : ℝ)*(Nat.factorial (m-1) : ℝ) := by
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (Nat.mul_factorial_pred (by dsimp [m]; omega : m ≠ 0)).symm
  simp_rw [hpoint]
  rw [sum_add_distrib,hsum,hmass]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [hfact]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  field_simp
  dsimp only [m]
  ring

/-- Reading `B` at one coordinate of each ordered pair: `∑_{S,T} B(S r, T t)² ≤ n² ∑_{x,y} B(x,y)²`.
-/
theorem quadratic_coordinate_test_mass_le {n : ℕ} (r t : Fin 2) (B : Fin n → Fin n → ℝ) :
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, B (S.val r) (T.val t)^2) ≤
      (n : ℝ)^2*∑ x : Fin n, ∑ y : Fin n, B x y^2 := by
  classical
  let other (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
  let X := OrderedTuple 2 n × OrderedTuple 2 n
  let Y := (Fin n × Fin n) × (Fin n × Fin n)
  let f : X → Y := fun ST => ((ST.1.val r,ST.1.val (other r)),(ST.2.val t,ST.2.val (other t)))
  have htuple (q : Fin 2) (P Q : OrderedTuple 2 n)
      (h0 : P.val q=Q.val q) (h1 : P.val (other q)=Q.val (other q)) : P=Q := by
    apply Subtype.ext
    funext i
    fin_cases q <;> fin_cases i <;> first | exact h0 | exact h1
  have hf : Function.Injective f := by
    intro S T h
    exact Prod.ext
      (htuple r S.1 T.1 (congrArg (fun y : Y => y.1.1) h) (congrArg (fun y : Y => y.1.2) h))
      (htuple t S.2 T.2 (congrArg (fun y : Y => y.2.1) h) (congrArg (fun y : Y => y.2.2) h))
  have h := sum_le_sum_of_injOn (s := (univ : Finset X)) (t := (univ : Finset Y))
    (f := fun ST => B (ST.1.val r) (ST.2.val t)^2) (g := fun y => B y.1.1 y.2.1^2) f
    (fun x hx y hy hxy => hf hxy) (subset_univ _)
    (by intro ST hST; exact le_rfl) (by intro y hy hnot; positivity)
  simp only [X,Y,Fintype.sum_prod_type] at h
  have hsum : (∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n, ∑ w : Fin n, B x y^2) =
      (n : ℝ)^2*∑ x : Fin n, ∑ y : Fin n, B x y^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    ring
  exact h.trans_eq hsum

/-- The squared pairing of the avoiding part of a normalized degree-3 array with `B` read at source
position `r` and target position `t` is at most `s² (n-s)² · ∑ a² · ∑ B²`. -/
theorem coefficientAvoidance_cubic_linear_coordinate_sq_le {s n : ℕ}
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (r t : Fin 3) (B : Fin (n-s) → Fin (n-s) → ℝ) :
    (∑ S : OrderedTuple 3 (n-s), ∑ T : OrderedTuple 3 (n-s),
      coefficientAvoidance a R V S T*B (S.val r) (T.val t))^2 ≤
      (s : ℝ)^2*((n-s : ℕ) : ℝ)^2*
        (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
          ∑ x : Fin (n-s), ∑ y : Fin (n-s), B x y^2 := by
  classical
  have horder (i : Fin 3) : ∃ q : Fin 3, ∃ j : Fin 2, q.succAbove j=i := by
    fin_cases i
    · exact ⟨2,0,by decide⟩
    · exact ⟨0,0,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨r0,i,hi⟩ := horder r
  obtain ⟨t0,j,hj⟩ := horder t
  have h := coefficientAvoidance_marginal_pairing_sq_le a ha R V r0 t0
    (fun P Q => B (P i) (Q j))
  simp only [hi,hj] at h
  have hm := quadratic_coordinate_test_mass_le i j B
  have hb := h.trans (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (s : ℝ)^2*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)))
  convert hb using 1
  ring

/-- For `4 ≤ n - s` and `B` with zero row and column sums, the squared correlation of the avoiding
part with the linear statistic `π ↦ ∑_i B(i, π i)` is at most
`256 s² (n-s)² / ((n-s)(n-s-1)(n-s-2))² · ∑ a² · ∑ B²`. -/
theorem coefficientAvoidance_cubic_linear_pairing_sq_le {s n : ℕ}
    (hn : 4 ≤ n-s) (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      (∑ i : Fin (n-s), B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (256*(s : ℝ)^2*((n-s : ℕ) : ℝ)^2/
        (((n-s : ℕ) : ℝ)*((n-s-1 : ℕ) : ℝ)*((n-s-2 : ℕ) : ℝ))^2)*
        (∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
          ∑ x : Fin (n-s), ∑ y : Fin (n-s), B x y^2 := by
  classical
  let m := n-s
  let A := coefficientAvoidance a R V
  let L : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i : Fin m, B i (π i)
  let K (r t : Fin 3) : ℝ := ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*B (S.val r) (T.val t)
  let C : ℝ := (s : ℝ)^2*(m : ℝ)^2*(∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2)*
    ∑ x : Fin m, ∑ y : Fin m, B x y^2
  let p : ℝ := (m-3 : ℕ)
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : 1 ≤ p := by dsimp only [p]; exact_mod_cast (show 1 ≤ m-3 by dsimp [m]; omega)
  have hp0 : 0 < p := by linarith
  have hD : 0 < D := by
    dsimp [D]
    apply mul_pos
    · apply mul_pos
      · exact_mod_cast (show 0 < m by dsimp [m]; omega)
      · exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
    · exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hK (r t : Fin 3) : K r t^2 ≤ C := coefficientAvoidance_cubic_linear_coordinate_sq_le a ha R V r t B
  have hentry (S T : OrderedTuple 3 m) :
      (∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π) =
        (Nat.factorial (m-3) : ℝ)*((∑ i : Fin 3, B (S.val i) (T.val i))+
          (1/p)*(∑ i : Fin 3, ∑ j : Fin 3, B (S.val i) (T.val j))) := by
    have h := normalized_linear_prefix_mean (by dsimp [m]; omega : 1 ≤ m-3) B hrow hcol S T
    change (∑ π : Equiv.Perm (Fin (m-3)), L (prefixExtendPermutation S T π)) /
      (Fintype.card (Equiv.Perm (Fin (m-3))) : ℝ)=_ at h
    rw [← permConditionalMeanArray_eq_prefix_mean] at h
    dsimp only [permConditionalMeanArray] at h
    have h' := (div_eq_iff (by positivity : (Nat.factorial (m-3) : ℝ) ≠ 0)).mp h
    exact h'.trans (mul_comm _ _)
  let U : ℝ := ∑ i : Fin 3, K i i
  let W : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, K i j
  have hexpand : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*L π) =
      (Nat.factorial (m-3) : ℝ)*(U+(1/p)*W) := by
    have hswap {ι : Type} [Fintype ι] (f : ι → OrderedTuple 3 m → OrderedTuple 3 m → ℝ) :
        (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*∑ z : ι, f z S T) =
          ∑ z : ι, ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*f z S T := by
      simp only [mul_sum]
      conv_lhs => enter [2,S]; rw [sum_comm]
      rw [sum_comm]
    have hU := hswap (fun (i : Fin 3) S T => B (S.val i) (T.val i))
    have hW := hswap (fun (z : Fin 3 × Fin 3) S T => B (S.val z.1) (T.val z.2))
    change (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*∑ i : Fin 3, B (S.val i) (T.val i))=U at hU
    simp only [Fintype.sum_prod_type] at hW
    change (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*(∑ i : Fin 3, ∑ j : Fin 3, B (S.val i) (T.val j)))=W at hW
    calc
      _ = ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
          A S T*∑ π : Equiv.Perm (Fin m), permMonomial S T π*L π := by
        change (∑ π : Equiv.Perm (Fin m),
          (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T*permMonomial S T π)*L π)=_
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro S hS
        rw [sum_comm]
        simp only [mul_assoc,mul_sum]
      _ = _ := by
        simp_rw [hentry]
        have hpoint (x y z : ℝ) : x*((Nat.factorial (m-3) : ℝ)*(y+(1/p)*z)) =
            (Nat.factorial (m-3) : ℝ)*(x*y)+((Nat.factorial (m-3) : ℝ)*(1/p))*(x*z) := by ring
        simp_rw [hpoint]
        simp only [sum_add_distrib,← mul_sum]
        rw [hU,hW]
        ring
  have hf : (Nat.factorial m : ℝ)=D*(Nat.factorial (m-3) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 3) (by dsimp [m]; omega)
    have hnat : m.factorial=m*(m-1)*(m-2)*(m-3).factorial := by
      simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm
    dsimp only [D]
    exact_mod_cast hnat
  have hmoment : D*H=U+(1/p)*W := by
    dsimp only [H]
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [hexpand,hf]
    field_simp
  have hU : U^2 ≤ 9*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3)) (fun i => K i i) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) => hK i i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change U^2 ≤ _ at h
    linarith only [h,hb]
  have hW : W^2 ≤ 81*C := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3))
      (fun x => K x.1 x.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.sum_prod_type] at h
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      sum_le_sum (fun j (hj : j ∈ (univ : Finset (Fin 3))) => hK i j))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    norm_num at h hb
    change W^2 ≤ _ at h
    linarith only [h,hb]
  have hβ : 0 ≤ 1/p ∧ 1/p ≤ 1 := ⟨by positivity,(div_le_one hp0).mpr hp⟩
  have hβsq : (1/p)^2 ≤ (1 : ℝ) := by nlinarith only [hβ.1,hβ.2]
  have hcombined : (D*H)^2 ≤ 256*C := by
    rw [hmoment]
    calc
      _ ≤ 2*U^2+2*(1/p)^2*W^2 := by nlinarith [sq_nonneg (U-(1/p)*W)]
      _ ≤ 2*U^2+2*W^2 := by gcongr; linarith only [hβsq]
      _ ≤ _ := by linarith only [hU,hW,hC]
  have hfinal : H^2 ≤ (256*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring

/-- For `4 ≤ n - s` and `s ≤ n - s`, in any layered normalized representation `b` of the avoiding
part, the degree-1 layer satisfies `E[(b 1)²] ≤ 2¹⁵ s² · E[(coefficientRepresentation a)²]`. -/
theorem cubic_avoidance_linear_layer_le {s n : ℕ}
    (hn : 4 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 3 (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        32768*(s : ℝ)^2*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M3 : ℝ := ∑ S : OrderedTuple 3 n, ∑ T : OrderedTuple 3 n, a S T^2
  let A := coefficientAvoidance a R V
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hD : 0 < D := by
    dsimp [D]
    apply mul_pos
    · apply mul_pos
      · exact hm
      · exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
    · exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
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
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h01 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<1) (b 0) (b 1) (hrep.1 1)
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have h13 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (b 1) (b 3) (hrep.1 3)
  have h21 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π*coefficientRepresentation (b 1) π)=0 := by
    simpa only [mul_comm] using h12
  have h31 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π*coefficientRepresentation (b 1) π)=0 := by
    simpa only [mul_comm] using h13
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N=E1 := by
    simp_rw [hL,hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h01,h21,h31,zero_add,add_zero,add_zero]
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula (by omega)
    (coefficientRepresentation (b 1)) 0 B (by intro π; simp only [zero_add]; exact (hL π).symm) hrow hcol
  have hBmass : (∑ i : Fin m, ∑ j : Fin m, B i j^2)=((m-1 : ℕ) : ℝ)*E1 := by
    change E1=0^2+(1/((m-1 : ℕ) : ℝ))*(∑ i : Fin m, ∑ j : Fin m, B i j^2) at hformula
    norm_num at hformula
    rw [hformula]
    have hm1 : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by dsimp [m]; omega)
    field_simp
  have hBmass' : (∑ i : Fin m, ∑ j : Fin m, B i j^2) ≤ (m : ℝ)*E1 := by
    rw [hBmass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) hE1
  have hpair := coefficientAvoidance_cubic_linear_pairing_sq_le hn a ha R V B hrow hcol
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*(∑ i, B i (π i)))/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : E1^2 ≤ (256*(s : ℝ)^2*(m : ℝ)^2*M3*(∑ i : Fin m, ∑ j : Fin m, B i j^2))/D^2 := by
    convert hpair using 1
    dsimp only [M3,D,m]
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
  have hupper : (m : ℝ)^6*E1^2 ≤ (m : ℝ)^6*(32768*(s : ℝ)^2*E*E1) := by
    calc
      _ ≤ (16*D^2)*E1^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg E1)
      _ ≤ 16*(256*(s : ℝ)^2*(m : ℝ)^2*M3*(∑ i : Fin m, ∑ j : Fin m, B i j^2)) := by nlinarith only [hclear]
      _ ≤ 16*(256*(s : ℝ)^2*(m : ℝ)^2*(8*(m : ℝ)^3*E)*((m : ℝ)*E1)) := by gcongr
      _ = _ := by ring
  have hcmp : E1^2 ≤ 32768*(s : ℝ)^2*E*E1 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hm 6)).mp
    exact hupper
  change E1 ≤ 32768*(s : ℝ)^2*E
  by_cases hz : E1=0
  · rw [hz]; positivity
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hE1 (Ne.symm hz))).mp
    convert hcmp using 1 <;> ring

/-- For `12 ≤ n - s` and `s ≤ n - s`, the variance of the avoiding part on `S_{n-s}` is at most
`(2¹⁵ s² + 2²² s²/(n-s) + 384) · E[(coefficientRepresentation a)²]`, the sum of the bounds for
its layers of degree 1, 2 and 3. -/
theorem cubic_avoidance_centered_secondMoment_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)),
      (coefficientRepresentation (coefficientAvoidance a R V) π-
        (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) ρ) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        (32768*(s : ℝ)^2+4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ)+384)*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let A := coefficientAvoidance a R V
  let F : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation A
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨b,hrep,hb2⟩ := exists_cubic_avoidance_quadratic_layer_le (by omega : 8 ≤ n-s) hs a ha R V
  have hb1 := cubic_avoidance_linear_layer_le (by omega : 4 ≤ n-s) hs a ha R V b hrep
  have hb3 := cubic_avoidance_top_layer_le hn (by omega : n ≤ 2*(n-s)) a ha R V b hrep
  let c : ℝ := coefficientRepresentation (b 0) (Equiv.refl (Fin m))
  let μ : ℝ := (∑ π : Equiv.Perm (Fin m), F π)/N
  have hc (π : Equiv.Perm (Fin m)) : coefficientRepresentation (b 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hrepF (π : Equiv.Perm (Fin m)) : F π-c =
      coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π := by
    have h := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add,hc] at h
    change F π=c+coefficientRepresentation (b 1) π+coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π at h
    linarith only [h]
  have h12 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2)
  have h13 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (b 1) (b 3) (hrep.1 3)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have henergy : (∑ π : Equiv.Perm (Fin m), (F π-c)^2) =
      (∑ π, coefficientRepresentation (b 1) π^2)+(∑ π, coefficientRepresentation (b 2) π^2)+
        (∑ π, coefficientRepresentation (b 3) π^2) := by
    have hsquare (x y z : ℝ) : (x+y+z)^2=x^2+y^2+z^2+2*(x*y)+2*(x*z)+2*(y*z) := by ring
    simp_rw [hrepF,hsquare]
    simp only [sum_add_distrib,← mul_sum]
    rw [h12,h13,h23]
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
  rw [henergy,add_div,add_div] at hcenter
  change _/N ≤ _ at hb1 hb2 hb3 ⊢
  change (∑ π, (F π-μ)^2)/N ≤ _
  nlinarith only [hcenter,hb1,hb2,hb3]

end
end Slice.SymmetricGroup
