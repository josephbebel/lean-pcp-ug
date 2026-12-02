import Slice.SymmetricGroup.Gram.Quartic.LinearPairing
import ForMathlib.Data.Nat.DescFactorialBound

/-!
# The linear layer of a degree-four restriction

For a normalized degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s ≤ 5`, this
file bounds the mean square of the degree-1 layer of the restriction of
`F_a = coefficientRepresentation a` to the fiber `π(R) = V` by the analytic influence layers of `a`
on sub-prefixes of `(R, V)` (`quartic_restriction_linear_layer_le`). The linear layer is a
statistic `π ↦ ∑ᵢ B i (π i)` with zero row and column sums, and its energy is its correlation with
the restriction, which is the sum of the correlations with the fixed-head parts
`coefficientPrefixPart`; `quartic_prefixPart_linear_pairing_le` bounds each of these.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section


/-- For `h + (k+1) = 4`, `s ≤ 5`, `m ≥ 10^6` and `n ≤ 2m`, the factor
`4(k+1)^4 / (m^{(k+1)})² · C(4, h)² s^(h+2k) n^(k+1) / (4!)² · (m - 1)` (with
`m^{(k+1)} = m.descFactorial (k+1)`) is at most `1`, except for `k = 0` (three heads), where it is
at most `s³/4`. -/
theorem quartic_linear_factor_le {h k s m n : ℕ}
    (hd : h+(k+1)=4) (hs : s ≤ 5) (hm : 1000000 ≤ m) (hn : n ≤ 2*m) :
    (4*((k+1 : ℕ) : ℝ)^4/(m.descFactorial (k+1) : ℝ)^2)*
      (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*((m-1 : ℕ) : ℝ) ≤
      if k=0 then (s : ℝ)^3/4 else 1 := by
  let C : ℝ := 4*((k+1 : ℕ) : ℝ)^4*((h+(k+1)).choose h : ℝ)^2/
    (Nat.factorial (h+(k+1)) : ℝ)^2*(s : ℝ)^(h+2*k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hform : (4*((k+1 : ℕ) : ℝ)^4/(m.descFactorial (k+1) : ℝ)^2)*
      (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*((m-1 : ℕ) : ℝ) =
      C*(((n : ℝ)^(k+1)*((m-1 : ℕ) : ℝ))/(m.descFactorial (k+1) : ℝ)^2) := by
    dsimp only [C]
    ring
  have hmR : (1000000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hsR : (s : ℝ) ≤ 5 := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hk : k ≤ 3 := by omega
  rw [hform]
  by_cases hk0 : k=0
  · subst k
    have hh : h=3 := by omega
    subst h
    simp only [ite_true]
    have hnR : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hn
    have hm1 : ((m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have hr : (n : ℝ)*((m-1 : ℕ) : ℝ)/(m : ℝ)^2 ≤ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
      calc
        _ ≤ (2*(m : ℝ))*(m : ℝ) := by gcongr
        _ = _ := by ring
    norm_num only [Nat.descFactorial_one,Nat.add_zero,Nat.zero_mul,pow_one]
    have heq : C=(s : ℝ)^3/9 := by norm_num [C]; ring
    rw [heq]
    calc
      _ ≤ ((s : ℝ)^3/9)*2 := mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ _ := by nlinarith only [pow_nonneg hs0 3]
  · rw [ite_eq_right hk0]
    have hr := ForMathlib.pow_mul_pred_div_descFactorial_sq_le (q := k+1) (by omega)
      (by omega : 2*(k+1) ≤ m) hn
    have heq : k+1-1=k := by omega
    rw [heq] at hr
    calc
      _ ≤ C*((2 : ℝ)^(3*(k+1))/(m : ℝ)^k) := mul_le_mul_of_nonneg_left hr hC
      _ ≤ 1 := by
        rw [← mul_div_assoc]
        apply (div_le_one (pow_pos hm0 k)).mpr
        dsimp only [C]
        interval_cases k
        · contradiction
        · have hh : h=2 := by omega
          subst h
          have hs4 := pow_le_pow_left₀ hs0 hsR 4
          norm_num [show (4 : ℕ).choose 2=6 by decide] at hs4 ⊢
          nlinarith only [hs4,hmR]
        · have hh : h=1 := by omega
          subst h
          have hs5 := pow_le_pow_left₀ hs0 hsR 5
          have hm2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hmR 2
          norm_num at hs5 hm2 ⊢
          nlinarith only [hs5,hm2]
        · have hh : h=0 := by omega
          subst h
          have hs6 := pow_le_pow_left₀ hs0 hsR 6
          have hm3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hmR 3
          norm_num at hs6 hm3 ⊢
          nlinarith only [hs6,hm3]

/-- For `h + (k+1) = 4`, `s ≤ 5`, `n - s ≥ 10^6`, `n ≤ 2(n - s)` and a matrix `B` with zero row and
column sums, the squared correlation over `S_{n-s}` of the `h`-head part
`coefficientPrefixPart (h := h) (k := k+1) a R V` with `π ↦ ∑ᵢ B i (π i)` is at most
`c · (∑_{|H| = h} I^A_{R_H,V_H}) · E[(∑ᵢ B i (π i))²]`, where the sum runs over the `h`-element
sub-prefixes of `(R, V)`, `c = s³/4` if `k = 0` and `c = 1` otherwise. -/
theorem quartic_prefixPart_linear_pairing_le {h k s n : ℕ}
    (hd : h+(k+1)=4) (hs : s ≤ 5) (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k+1) a R V) π*
        (∑ i, B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (if k=0 then (s : ℝ)^3/4 else 1)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
        ((∑ π : Equiv.Perm (Fin (n-s)), (∑ i, B i (π i))^2)/
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin m), (∑ i, B i (π i))^2)/N
  let I : ℝ := ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (by omega : h ≤ h+(k+1)) a
    ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  have hI : 0 ≤ I := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hformula := DegreeOneBridge.degreeOne_global_sq_formula
    (by dsimp [m]; omega : 2 ≤ m) (fun π : Equiv.Perm (Fin m) => ∑ i, B i (π i)) 0 B
    (by intro π; dsimp only [m]; simp only [zero_add]) hrow hcol
  have hmass : (∑ i : Fin m, ∑ j : Fin m, B i j^2)=((m-1 : ℕ) : ℝ)*E := by
    change E=0^2+(1/((m-1 : ℕ) : ℝ))*(∑ i : Fin m, ∑ j : Fin m, B i j^2) at hformula
    norm_num at hformula
    rw [hformula]
    have hm1 : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by dsimp [m]; omega)
    field_simp
  have hpair := coefficientPrefixPart_linear_pairing_sq_le (by omega : k+2 ≤ n-s)
    (by omega : 0 < n) a ha R V B hrow hcol
  rw [hmass] at hpair
  have hfactor := quartic_linear_factor_le hd hs hn hbalance
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfactor hI) hE
  refine hpair.trans ?_
  change _ ≤ (if k=0 then (s : ℝ)^3/4 else 1)*I*E
  convert hscaled using 1
  dsimp only [I,m]
  ring

/-- If `s ≤ 5`, `n - s ≥ 10^6`, `n ≤ 2(n - s)` and `b` is a layered normalized representation of
the restriction of `F_a` to the fiber `π(R) = V` (for a normalized degree-4 array `a`), then the
mean square of the linear layer `b 1` is at most `4(I₀ + I₁ + I₂ + (s³/4) I₃)`, where `I_h` is the
sum of the analytic influence layers of `a` over the `h`-element sub-prefixes of `(R, V)`. The
energy of `b 1` equals its correlation with the restriction, which splits over the parts with
`0, …, 3` heads (`quartic_prefixPart_linear_pairing_le`); the four-head part is constant and
orthogonal to `b 1`. -/
theorem quartic_restriction_linear_layer_le {s n : ℕ}
    (hs : s ≤ 5) (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4
      (fun π => coefficientRepresentation a (prefixExtendPermutation R V π)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
      4*((∑ H : OrderedTuple 0 s, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
        (∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
        (∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
        ((s : ℝ)^3/4)*(∑ H : OrderedTuple 3 s, permAnalyticInfluenceLayer (by decide : 3 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let B : Fin m → Fin m → ℝ := DegreeOneBridge.degreeOneMatrix (b 1)
  let E : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 1) π^2)/N
  let I (j : Fin 4) : ℝ := ∑ H : OrderedTuple j.val s,
    permAnalyticInfluenceLayer (by have hj := j.isLt; omega : j.val ≤ 4) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  let A0 := coefficientPrefixPart (h := 0) (k := 4) a R V
  let A1 := coefficientPrefixPart (h := 1) (k := 3) a R V
  let A2 := coefficientPrefixPart (h := 2) (k := 2) a R V
  let A3 := coefficientPrefixPart (h := 3) (k := 1) a R V
  let A4 := coefficientPrefixPart (h := 4) (k := 0) a R V
  let X0 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A0 π*coefficientRepresentation (b 1) π)/N
  let X1 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A1 π*coefficientRepresentation (b 1) π)/N
  let X2 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A2 π*coefficientRepresentation (b 1) π)/N
  let X3 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A3 π*coefficientRepresentation (b 1) π)/N
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrow (i : Fin m) : ∑ j, B i j=0 := target_sum_zero_degreeOne (b 1) (hrep.1 1) i
  have hcol (j : Fin m) : ∑ i, B i j=0 := source_sum_zero_degreeOne (b 1) (hrep.1 1) j
  have hL (π : Equiv.Perm (Fin m)) : (∑ i : Fin m, B i (π i))=coefficientRepresentation (b 1) π :=
    (coefficientRepresentation_degreeOne m (b 1) π).symm
  have hp0 := quartic_prefixPart_linear_pairing_le (h := 0) (k := 3)
    (by decide) hs hn hbalance a ha R V B hrow hcol
  have hp1 := quartic_prefixPart_linear_pairing_le (h := 1) (k := 2)
    (by decide) hs hn hbalance a ha R V B hrow hcol
  have hp2 := quartic_prefixPart_linear_pairing_le (h := 2) (k := 1)
    (by decide) hs hn hbalance a ha R V B hrow hcol
  have hp3 := quartic_prefixPart_linear_pairing_le (h := 3) (k := 0)
    (by decide) hs hn hbalance a ha R V B hrow hcol
  dsimp only [m] at hL
  simp_rw [hL] at hp0 hp1 hp2 hp3
  norm_num at hp0 hp1 hp2 hp3
  change X0^2 ≤ I 0*E at hp0
  change X1^2 ≤ I 1*E at hp1
  change X2^2 ≤ I 2*E at hp2
  change X3^2 ≤ ((s : ℝ)^3/4)*I 3*E at hp3
  have hzero : A0=coefficientAvoidance a R V := by
    funext S T
    have hh := rawCoefficient_coefficientPrefixPart (h := 0) (k := 4) a R V S.val T.val
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at hh
    norm_num only [show (4 : ℕ).choose 0=1 by decide,Nat.cast_one,one_mul,Fintype.sum_unique] at hh
    have happend (X : Fin 0 → Fin n) (Y : Fin 4 → Fin n) : Fin.append X Y=Y := by
      funext q
      fin_cases q <;> rfl
    rw [happend,happend] at hh
    have hav := rawCoefficient_coefficientAvoidance a R V S.val T.val
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at hav
    exact hh.trans hav.symm
  have horth := normalized_representation_orthogonal_lower (by decide : 0<1) (b 1) (hrep.1 1)
    (coefficientRepresentation A4) (coefficientRepresentation_mem_permDegreeLE A4)
  have hdual := layered_representation_pairing_layer_eq (by decide : 1 ≤ 4)
    (fun π => coefficientRepresentation a (prefixExtendPermutation R V π)) b hrep
  have hsum : E=X0+X1+X2+X3 := by
    simp_rw [quartic_prefix_restriction_eq a ha.coordinateSymmetric R V,add_mul] at hdual
    simp only [sum_add_distrib] at hdual
    rw [← hzero] at hdual
    change _+_+_+_+(∑ π : Equiv.Perm (Fin m), coefficientRepresentation A4 π*coefficientRepresentation (b 1) π)=_ at hdual
    rw [horth,add_zero] at hdual
    have hh := congrArg (fun z : ℝ => z/N) hdual
    simp only [add_div] at hh
    exact hh.symm
  have hbound : E^2 ≤ (4*(I 0+I 1+I 2+((s : ℝ)^3/4)*I 3))*E := by
    rw [hsum] at hp0 hp1 hp2 hp3 ⊢
    nlinarith [sq_nonneg (X0-X1),sq_nonneg (X0-X2),sq_nonneg (X0-X3),
      sq_nonneg (X1-X2),sq_nonneg (X1-X3),sq_nonneg (X2-X3)]
  change E ≤ 4*(I 0+I 1+I 2+((s : ℝ)^3/4)*I 3)
  by_cases hz : E=0
  · rw [hz]
    have hI (j : Fin 4) : 0 ≤ I j := by
      apply sum_nonneg
      intro H hH
      unfold permAnalyticInfluenceLayer
      positivity
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (hI 0) (hI 1)) (hI 2))
      (mul_nonneg (by positivity) (hI 3)))
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hE (Ne.symm hz))).mp
    nlinarith only [hbound]

end
end Slice.SymmetricGroup
