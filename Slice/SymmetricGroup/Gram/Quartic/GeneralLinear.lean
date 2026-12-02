import Slice.SymmetricGroup.Gram.Quartic.Linear
import Slice.SymmetricGroup.Gram.Quartic.Means

/-!
# The linear layer of a restricted quartic layer

For a normalized quartic array `a` and a prefix pair `R, V` of size `s` with `n - s ≥ 10⁶` and
`n ≤ 2(n - s)`, the restriction of `coefficientRepresentation a` to the extensions of `R ↦ V` splits
into fixed-head parts with head sizes `h = 0, …, 3` (and a constant). Each part pairs with a linear
statistic `π ↦ ∑_i B i (π i)` (zero row and column sums) with a bound in terms of the analytic
influences of `a` at the sub-prefixes of size `h` (`quartic_prefixPart_linear_pairing_general_le`,
using the numerical bound `quartic_linear_factor_general_le`). Testing against the linear layer of a
layered normalized representation of the restriction bounds its second moment by
`4 (s⁶ I₀ + s⁵ I₁ + s⁴ I₂ + s³ I₃ / 4)`, where `I_h` is the sum of the influences at sub-prefixes of
size `h` (`quartic_restriction_linear_layer_general_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For `h + (k + 1) = 4`, `m ≥ 10⁶` and `n ≤ 2m`, the constant
`4 (k+1)⁴ / (m^{(k+1)})² · C(4, h)² s^(h+2k) n^(k+1) / (4!)² · (m - 1)` is at most `s³ / 4` when
`k = 0` and at most `s^(h+2k)` otherwise. -/
theorem quartic_linear_factor_general_le {h k s m n : ℕ}
    (hd : h+(k+1)=4) (hm : 1000000 ≤ m) (hn : n ≤ 2*m) :
    (4*((k+1 : ℕ) : ℝ)^4/(m.descFactorial (k+1) : ℝ)^2)*
      (((h+(k+1)).choose h : ℝ)^2*(s : ℝ)^(h+2*k)*(n : ℝ)^(k+1)/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*((m-1 : ℕ) : ℝ) ≤
      if k=0 then (s : ℝ)^3/4 else (s : ℝ)^(h+2*k) := by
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
    have hc : (4*((k+1 : ℕ) : ℝ)^4*((h+(k+1)).choose h : ℝ)^2/
        (Nat.factorial (h+(k+1)) : ℝ)^2)*(2 : ℝ)^(3*(k+1))/(m : ℝ)^k ≤ 1 := by
      apply (div_le_one (pow_pos hm0 k)).mpr
      interval_cases k
      · contradiction
      · have hh : h=2 := by omega
        subst h
        norm_num [show (4 : ℕ).choose 2=6 by decide]
        omega
      · have hh : h=1 := by omega
        subst h
        have hm2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hmR 2
        norm_num at hm2 ⊢
        linarith only [hm2]
      · have hh : h=0 := by omega
        subst h
        have hm3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) hmR 3
        norm_num at hm3 ⊢
        linarith only [hm3]
    calc
      _ ≤ C*((2 : ℝ)^(3*(k+1))/(m : ℝ)^k) := mul_le_mul_of_nonneg_left hr hC
      _ = (s : ℝ)^(h+2*k)*((4*((k+1 : ℕ) : ℝ)^4*((h+(k+1)).choose h : ℝ)^2/
          (Nat.factorial (h+(k+1)) : ℝ)^2)*(2 : ℝ)^(3*(k+1))/(m : ℝ)^k) := by
        dsimp only [C]
        ring
      _ ≤ (s : ℝ)^(h+2*k)*1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := mul_one _

/-- For normalized `a` of degree `h + (k + 1) = 4`, `n - s ≥ 10⁶`, `n ≤ 2(n - s)` and a matrix `B`
with zero row and column sums, the squared normalized pairing of the fixed-head part
`coefficientPrefixPart a R V` with `π ↦ ∑_i B i (π i)` is at most `s³ / 4` (if `k = 0`) or
`s^(h+2k)` (otherwise) times `∑_H permAnalyticInfluenceLayer a (R ∘ H) (V ∘ H)` times the second
moment of the statistic. -/
theorem quartic_prefixPart_linear_pairing_general_le {h k s n : ℕ}
    (hd : h+(k+1)=4) (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray (h+(k+1)) n) (ha : IsNormalizedArray (h+(k+1)) a)
    (R V : OrderedTuple s n) (B : Fin (n-s) → Fin (n-s) → ℝ)
    (hrow : ∀ i, ∑ j, B i j=0) (hcol : ∀ j, ∑ i, B i j=0) :
    ((∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k+1) a R V) π*
        (∑ i, B i (π i)))/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (if k=0 then (s : ℝ)^3/4 else (s : ℝ)^(h+2*k))*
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
  have hfactor := quartic_linear_factor_general_le (s := s) hd hn hbalance
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfactor hI) hE
  refine hpair.trans ?_
  change _ ≤ (if k=0 then (s : ℝ)^3/4 else (s : ℝ)^(h+2*k))*I*E
  convert hscaled using 1
  dsimp only [I,m]
  ring

/-- For normalized quartic `a`, `n - s ≥ 10⁶` and `n ≤ 2(n - s)`, the linear layer of a layered
normalized representation `b` of the restriction of `coefficientRepresentation a` to the extensions
of `R ↦ V` has second moment at most `4 (s⁶ I₀ + s⁵ I₁ + s⁴ I₂ + (s³/4) I₃)`, where `I_h` is the sum
of `permAnalyticInfluenceLayer a` over the sub-prefix pairs of `R, V` of size `h`. -/
theorem quartic_restriction_linear_layer_general_le {s n : ℕ}
    (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4
      (fun π => coefficientRepresentation a (prefixExtendPermutation R V π)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 1) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
      4*((s : ℝ)^6*(∑ H : OrderedTuple 0 s, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
        (s : ℝ)^5*(∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
        (s : ℝ)^4*(∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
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
  have hp0 := quartic_prefixPart_linear_pairing_general_le (h := 0) (k := 3)
    (by decide) hn hbalance a ha R V B hrow hcol
  have hp1 := quartic_prefixPart_linear_pairing_general_le (h := 1) (k := 2)
    (by decide) hn hbalance a ha R V B hrow hcol
  have hp2 := quartic_prefixPart_linear_pairing_general_le (h := 2) (k := 1)
    (by decide) hn hbalance a ha R V B hrow hcol
  have hp3 := quartic_prefixPart_linear_pairing_general_le (h := 3) (k := 0)
    (by decide) hn hbalance a ha R V B hrow hcol
  dsimp only [m] at hL
  simp_rw [hL] at hp0 hp1 hp2 hp3
  norm_num at hp0 hp1 hp2 hp3
  change X0^2 ≤ (s : ℝ)^6*I 0*E at hp0
  change X1^2 ≤ (s : ℝ)^5*I 1*E at hp1
  change X2^2 ≤ (s : ℝ)^4*I 2*E at hp2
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
  have hbound : E^2 ≤ (4*((s : ℝ)^6*I 0+(s : ℝ)^5*I 1+(s : ℝ)^4*I 2+((s : ℝ)^3/4)*I 3))*E := by
    rw [hsum] at hp0 hp1 hp2 hp3 ⊢
    nlinarith [sq_nonneg (X0-X1),sq_nonneg (X0-X2),sq_nonneg (X0-X3),
      sq_nonneg (X1-X2),sq_nonneg (X1-X3),sq_nonneg (X2-X3)]
  change E ≤ 4*((s : ℝ)^6*I 0+(s : ℝ)^5*I 1+(s : ℝ)^4*I 2+((s : ℝ)^3/4)*I 3)
  by_cases hz : E=0
  · rw [hz]
    have hI (j : Fin 4) : 0 ≤ I j := by
      apply sum_nonneg
      intro H hH
      unfold permAnalyticInfluenceLayer
      positivity
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (by positivity) (hI 0)) (mul_nonneg (by positivity) (hI 1)))
      (mul_nonneg (by positivity) (hI 2)))
      (mul_nonneg (by positivity) (hI 3)))
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hE (Ne.symm hz))).mp
    nlinarith only [hbound]

end
end Slice.SymmetricGroup
