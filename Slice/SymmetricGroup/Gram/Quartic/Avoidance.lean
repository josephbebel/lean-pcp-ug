import Slice.SymmetricGroup.Gram.Prefix.Pairing

/-!
# The cubic layer of quartic avoidance

For a normalized quartic array `a` and a prefix pair of size `s`, the pairing of the avoiding
quartic function `coefficientRepresentation (coefficientAvoidance a R V)` with a normalized cubic
array is bounded by expanding the cubic test through its conditional means and moving the omitted
coordinate onto the prefix by normalization before Cauchy–Schwarz
(`coefficientAvoidance_quartic_cubic_pairing_sq_le`). Testing against the cubic layer of a layered
normalized representation of the avoiding function bounds that layer's second moment by
`2^37 s² / (n - s)` times that of `coefficientRepresentation a`
(`quartic_avoidance_cubic_layer_le`). The general-degree versions are
`coefficientAvoidance_pairing_sq_le` and `coefficientAvoidance_layer_le`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For normalized `a` of degree four, normalized `b` of degree three and `12 ≤ n - s`, the squared
normalized pairing of `coefficientRepresentation (coefficientAvoidance a R V)` with
`coefficientRepresentation b` is at most `2^27 s² / ((n-s)^{(4)})² · ‖a‖² ‖b‖²`. -/
theorem coefficientAvoidance_quartic_cubic_pairing_sq_le {s n : ℕ}
    (hn : 12 ≤ n-s) (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) (b : CoefficientArray 3 (n-s)) (hb : IsNormalizedArray 3 b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      ((2 : ℝ)^27*(s : ℝ)^2/((n-s).descFactorial 4 : ℝ)^2)*
        (∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
          ∑ P : OrderedTuple 3 (n-s), ∑ Q : OrderedTuple 3 (n-s), b P Q^2 := by
  classical
  let m := n-s
  let A := coefficientAvoidance a R V
  let K (I J : Fin 3 → Fin 4) : ℝ := ∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m,
    A S T*rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))
  let C : ℝ := (s : ℝ)^2*(∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2)*
    ∑ P : OrderedTuple 3 m, ∑ Q : OrderedTuple 3 m, b P Q^2
  let p : ℕ := m-4
  let α : ℝ := 3/(p : ℝ)
  let β : ℝ := 3/(p.descFactorial 2 : ℝ)
  let γ : ℝ := 1/(p.descFactorial 3 : ℝ)
  let D : ℝ := m.descFactorial 4
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK (I J : Fin 3 → Fin 4) : (K I J)^2 ≤ C :=
    coefficientAvoidance_coordinate_test_sq_le a ha R V b I J
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.descFactorial_pos.mpr (show 4 ≤ m by dsimp [m]; omega)
  have hp : 8 ≤ p := by dsimp [p,m]; omega
  have hpR : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p-1 by omega)
  have hp2 : (1 : ℝ) ≤ ((p-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p-2 by omega)
  have hD2 : (3 : ℝ) ≤ p.descFactorial 2 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    nlinarith only [hpR,hp1]
  have hD3 : (1 : ℝ) ≤ p.descFactorial 3 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    have hprod : 1 ≤ ((p-2 : ℕ) : ℝ)*((p-1 : ℕ) : ℝ) := by nlinarith only [hp1,hp2,mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp2)]
    nlinarith only [hprod,hpR]
  have hα : 0 ≤ α ∧ α ≤ 1 := by
    have hpos : (0 : ℝ) < p := by linarith only [hpR]
    exact ⟨div_nonneg (by norm_num) hpos.le,(div_le_one hpos).mpr (by linarith only [hpR])⟩
  have hβ : 0 ≤ β ∧ β ≤ 1 := by
    have hpos : (0 : ℝ) < p.descFactorial 2 := by linarith only [hD2]
    exact ⟨div_nonneg (by norm_num) hpos.le,(div_le_one hpos).mpr hD2⟩
  have hγ : 0 ≤ γ ∧ γ ≤ 1 := by
    have hpos : (0 : ℝ) < p.descFactorial 3 := by linarith only [hD3]
    exact ⟨div_nonneg (by norm_num) hpos.le,(div_le_one hpos).mpr hD3⟩
  let U0 : ℝ := ∑ I : Fin 3 → Fin 4, K I I
  let U1 : ℝ := ∑ I : Fin 2 → Fin 4, ∑ P : Fin 1 → Fin 4, ∑ Q : Fin 1 → Fin 4,
    K (Fin.append I P) (Fin.append I Q)
  let U2 : ℝ := ∑ I : Fin 1 → Fin 4, ∑ P : Fin 2 → Fin 4, ∑ Q : Fin 2 → Fin 4,
    K (Fin.append I P) (Fin.append I Q)
  let U3 : ℝ := ∑ P : Fin 3 → Fin 4, ∑ Q : Fin 3 → Fin 4, K P Q
  have hmoment : D*H=U0+α*U1+β*U2+γ*U3 := by
    have hh := coefficient_pairing_prefix_parts (d := 4) (k := 3)
      (by dsimp only [m]; omega : 4+3 ≤ m) A b hb
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
    have hleft (I : Fin 0 → Fin 4) (P : Fin 3 → Fin 4) : Fin.append I P=P := by
      funext q
      fin_cases q <;> rfl
    have hright (I : Fin 3 → Fin 4) (P : Fin 0 → Fin 4) : Fin.append I P=I := by
      funext q
      fin_cases q <;> rfl
    norm_num only [Fin.val_zero,Fin.val_succ,Nat.descFactorial_zero,Nat.descFactorial_one,
      div_one,Fintype.sum_unique] at hh
    simp_rw [hleft,hright] at hh
    simp only [Fin.cast_refl,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,one_mul,Nat.choose_zero_right,Nat.choose_self,
      Nat.choose_one_right,show (3 : ℕ).choose 2=3 by decide,Nat.cast_one] at hh
    norm_num only [Fin.val_zero,Fin.val_succ,pow_zero,Nat.cast_one,one_mul,id_eq] at hh
    change D*H = γ*U3+(β*U2+(α*U1+U0)) at hh
    linarith only [hh]
  have hsum_bound {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i^2 ≤ C) :
      (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ)^2*C := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1 : ℝ))
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset ι)) => hf i)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs hb
    have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ Fintype.card ι)
    nlinarith only [hcs,hmul]
  have hU0 : U0^2 ≤ (4 : ℝ)^6*C := by
    have h := hsum_bound (fun I : Fin 3 → Fin 4 => K I I) (fun I => hK I I)
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
    norm_num at h ⊢
    exact h
  have hU1 : U1^2 ≤ (4 : ℝ)^8*C := by
    have h := hsum_bound (fun z : (Fin 2 → Fin 4) × (Fin 1 → Fin 4) × (Fin 1 → Fin 4) =>
      K (Fin.append z.1 z.2.1) (Fin.append z.1 z.2.2)) (fun z => hK _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    norm_num at h ⊢
    exact h
  have hU2 : U2^2 ≤ (4 : ℝ)^10*C := by
    have h := hsum_bound (fun z : (Fin 1 → Fin 4) × (Fin 2 → Fin 4) × (Fin 2 → Fin 4) =>
      K (Fin.append z.1 z.2.1) (Fin.append z.1 z.2.2)) (fun z => hK _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    norm_num at h ⊢
    exact h
  have hU3 : U3^2 ≤ (4 : ℝ)^12*C := by
    have h := hsum_bound (fun z : (Fin 3 → Fin 4) × (Fin 3 → Fin 4) => K z.1 z.2) (fun z => hK _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    norm_num at h ⊢
    exact h
  have hαsq : α^2 ≤ (1 : ℝ) := by nlinarith only [hα.1,hα.2]
  have hβsq : β^2 ≤ (1 : ℝ) := by nlinarith only [hβ.1,hβ.2]
  have hγsq : γ^2 ≤ (1 : ℝ) := by nlinarith only [hγ.1,hγ.2]
  have hcombined : (D*H)^2 ≤ (2 : ℝ)^27*C := by
    rw [hmoment]
    have hfour (x y z w : ℝ) : (x+y+z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
      nlinarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-w),
        sq_nonneg (y-z), sq_nonneg (y-w), sq_nonneg (z-w)]
    calc
      _ ≤ 4*(U0^2+α^2*U1^2+β^2*U2^2+γ^2*U3^2) := by
        convert hfour U0 (α*U1) (β*U2) (γ*U3) using 1
        ring
      _ ≤ 4*(U0^2+U1^2+U2^2+U3^2) := by
        have hαU := mul_le_mul_of_nonneg_right hαsq (sq_nonneg U1)
        have hβU := mul_le_mul_of_nonneg_right hβsq (sq_nonneg U2)
        have hγU := mul_le_mul_of_nonneg_right hγsq (sq_nonneg U3)
        linarith only [hαU,hβU,hγU]
      _ ≤ _ := by norm_num at hU0 hU1 hU2 hU3 ⊢; linarith only [hU0,hU1,hU2,hU3,hC]
  have hfinal : H^2 ≤ ((2 : ℝ)^27*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring

/-- For normalized `a` of degree four, `12 ≤ n - s` and `s ≤ n - s`, the cubic layer of a layered
normalized representation `b` of the avoiding quartic function has second moment at most
`2^37 s² / (n - s)` times that of `coefficientRepresentation a`. -/
theorem quartic_avoidance_cubic_layer_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4 (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 3) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        (((2 : ℝ)^37*(s : ℝ)^2)/((n-s : ℕ) : ℝ))*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M4 : ℝ := ∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2
  let A := coefficientAvoidance a R V
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)*((m-3 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (0 : ℝ) < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by dsimp [m]; omega)
  have hm2 : (0 : ℝ) < ((m-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-2 by dsimp [m]; omega)
  have hm3 : (0 : ℝ) < ((m-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-3 by dsimp [m]; omega)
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
  let E3 : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π^2)/N
  let M3 : ℝ := ∑ P : OrderedTuple 3 m, ∑ Q : OrderedTuple 3 m, b 3 P Q^2
  have hE3 : 0 ≤ E3 := by dsimp [E3]; positivity
  have hM3 : M3 ≤ (m : ℝ)^3*E3 := by
    have hc := coefficient_energy_le_factorial_mean (by dsimp [m]; omega : 3 ≤ m) (b 3) (hrep.1 3)
    have h : (36*M3)/(m : ℝ)^3 ≤ 6*E3 := by
      norm_num at hc
      convert hc using 1
      dsimp only [M3,E3,N]
      ring
    have hh := (div_le_iff₀ (pow_pos hm 3)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hm.le 3) hE3]
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π+
          coefficientRepresentation (b 4) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h03 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<3) (b 0) (b 3) (hrep.1 3)
  have h13 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (b 1) (b 3) (hrep.1 3)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have h34 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 3<4) (b 3) (b 4) (hrep.1 4)
  have h43 : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π*coefficientRepresentation (b 3) π)=0 := by
    simpa only [mul_comm] using h34
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 3) π)/N=E3 := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h03,h13,h23,h43,zero_add,zero_add,zero_add,add_zero]
  have hpair := coefficientAvoidance_quartic_cubic_pairing_sq_le hn a ha R V (b 3) (hrep.1 3)
  change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 3) π)/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : E3^2 ≤ ((2 : ℝ)^27*(s : ℝ)^2*M4*M3)/D^2 := by
    convert hpair using 1
    dsimp only [M4,M3,D,m]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    ring
  have hclear := (le_div_iff₀ (sq_pos_of_pos hD)).mp hpair'
  have h1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have h2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
  have h3 : (m : ℝ) ≤ 2*((m-3 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-3) by dsimp [m]; omega)
  have hDlow : (m : ℝ)^4 ≤ 8*D := by
    calc
      _ = (m : ℝ)*(m : ℝ)*(m : ℝ)*(m : ℝ) := by ring
      _ ≤ (m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ))*(2*((m-3 : ℕ) : ℝ)) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hDsq : (m : ℝ)^8 ≤ 64*D^2 := by
    have h := pow_le_pow_left₀ (pow_nonneg hm.le 4) hDlow 2
    convert h using 1 <;> ring
  have hupper : (m : ℝ)^8*E3^2 ≤ (2 : ℝ)^37*(s : ℝ)^2*(m : ℝ)^7*E*E3 := by
    calc
      _ ≤ (64*D^2)*E3^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg E3)
      _ ≤ 64*((2 : ℝ)^27*(s : ℝ)^2*M4*M3) := by nlinarith only [hclear]
      _ ≤ 64*((2 : ℝ)^27*(s : ℝ)^2*(16*(m : ℝ)^4*E)*((m : ℝ)^3*E3)) := by gcongr
      _ = _ := by ring
  have hcmp : (m : ℝ)*E3^2 ≤ (2 : ℝ)^37*(s : ℝ)^2*E*E3 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hm 7)).mp
    convert hupper using 1 <;> ring
  change E3 ≤ (((2 : ℝ)^37*(s : ℝ)^2)/(m : ℝ))*E
  by_cases hz : E3=0
  · rw [hz]
    positivity
  · have hpos : 0 < E3 := lt_of_le_of_ne hE3 (Ne.symm hz)
    have hlast : (m : ℝ)*E3 ≤ (2 : ℝ)^37*(s : ℝ)^2*E := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      convert hcmp using 1 <;> ring
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hm).mpr (by linarith only [hlast])

end
end Slice.SymmetricGroup
