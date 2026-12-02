import Slice.SymmetricGroup.Gram.Prefix.Coordinate
import Slice.SymmetricGroup.Gram.Prefix.Pairing
import Slice.SymmetricGroup.Gram.Quartic.LinearPairing
import ForMathlib.Data.Nat.DescFactorialBound

/-!
# Lower layers of the avoiding representation

For a normalized array `a` of degree `j + r` and a prefix pair of size `s`, this file bounds the
pairing of `coefficientRepresentation (coefficientAvoidance a R V)` with a normalized array of
degree `j` (`coefficientAvoidance_pairing_sq_le`). Testing against the degree-`j` layer of a layered
normalized representation of the same function then shows that this layer has second moment
`O(s^(2r) / (n - s)^r)` times that of `coefficientRepresentation a`, one factor `1 / (n - s)` for
each omitted coordinate (`coefficientAvoidance_layer_le`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `1 ≤ r`, `2j + r ≤ n - s` and normalized `a`, `b` of degrees `j + r` and `j`, the squared
normalized pairing of `coefficientRepresentation (coefficientAvoidance a R V)` with
`coefficientRepresentation b` is at most `2^(2j) (j+r)^(4j+2) s^(2r) / ((n-s)^{(j+r)})²` times
`‖a‖² ‖b‖²` (sums of squared coefficients). -/
theorem coefficientAvoidance_pairing_sq_le {s j r n : ℕ} (hr : 1 ≤ r)
    (hn : 2*j+r ≤ n-s) (a : CoefficientArray (j+r) n) (ha : IsNormalizedArray (j+r) a)
    (R V : OrderedTuple s n) (b : CoefficientArray j (n-s)) (hb : IsNormalizedArray j b) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientAvoidance a R V) π*
      coefficientRepresentation b π)/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (((2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j+2)*(s : ℝ)^(2*r))/((n-s).descFactorial (j+r) : ℝ)^2)*
        (∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2)*
          ∑ P : OrderedTuple j (n-s), ∑ Q : OrderedTuple j (n-s), b P Q^2 := by
  classical
  let m := n-s
  let A := coefficientAvoidance a R V
  let C : ℝ := (s : ℝ)^(2*r)*(∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2)*
    ∑ P : OrderedTuple j m, ∑ Q : OrderedTuple j m, b P Q^2
  let D : ℝ := m.descFactorial (j+r)
  let H : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation b π)/
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  let c (h : Fin (j+1)) : ℝ := (j.choose h.val : ℝ)/((m-(j+r)).descFactorial (j-h.val) : ℝ)
  let K (I J : Fin j → Fin (j+r)) : ℝ :=
    ∑ S : OrderedTuple (j+r) m, ∑ T : OrderedTuple (j+r) m,
      A S T*rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))
  let U (h : Fin (j+1)) : ℝ := ∑ I : Fin h.val → Fin (j+r),
    ∑ P : Fin (j-h.val) → Fin (j+r), ∑ Q : Fin (j-h.val) → Fin (j+r),
      K (fun i => Fin.append I P (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i))
        (fun i => Fin.append I Q (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK (I J : Fin j → Fin (j+r)) : (K I J)^2 ≤ C :=
    coefficientAvoidance_coordinate_sq_le a ha R V b I J
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast Nat.descFactorial_pos.mpr (by dsimp only [m]; omega : j+r ≤ m)
  have hbase : (1 : ℝ) ≤ j+r := by exact_mod_cast (show 1 ≤ j+r by omega)
  have hmoment : D*H=∑ h : Fin (j+1), c h*U h :=
    coefficient_pairing_prefix_parts (by omega) A b hb
  have hsum_bound {ι : Type} [Fintype ι] (B : ℝ) (f : ι → ℝ) (hf : ∀ i, f i^2 ≤ B) :
      (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ)^2*B := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1 : ℝ))
    have hbnd : (∑ i : ι, f i^2) ≤ (Fintype.card ι : ℝ)*B := by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        (sum_le_sum (fun i (hi : i ∈ (univ : Finset ι)) => hf i))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
    have hmul := mul_le_mul_of_nonneg_right hbnd (by positivity : (0 : ℝ) ≤ Fintype.card ι)
    nlinarith only [hcs,hmul]
  have hU (h : Fin (j+1)) : (U h)^2 ≤ (j+r : ℝ)^(4*j)*C := by
    have hh := hsum_bound C (fun z : (Fin h.val → Fin (j+r)) ×
      (Fin (j-h.val) → Fin (j+r)) × (Fin (j-h.val) → Fin (j+r)) =>
        K (fun i => Fin.append z.1 z.2.1 (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i))
          (fun i => Fin.append z.1 z.2.2 (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i)))
      (fun _ => hK _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at hh
    have hcount : (j+r : ℝ)^h.val*((j+r : ℝ)^(j-h.val)*(j+r : ℝ)^(j-h.val)) ≤
        (j+r : ℝ)^(2*j) := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ hbase (by omega)
    change (U h)^2 ≤ _ at hh
    calc
      _ ≤ ((j+r : ℝ)^h.val*((j+r : ℝ)^(j-h.val)*(j+r : ℝ)^(j-h.val)))^2*C := hh
      _ ≤ ((j+r : ℝ)^(2*j))^2*C := by gcongr
      _ = _ := by rw [← pow_mul]; congr 2; omega
  have hc (h : Fin (j+1)) : 0 ≤ c h ∧ c h ≤ (2 : ℝ)^j := by
    have hden : (1 : ℝ) ≤ ((m-(j+r)).descFactorial (j-h.val) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by dsimp only [m]; omega : j-h.val ≤ m-(j+r))
    have hchoose : (j.choose h.val : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast Nat.choose_le_two_pow j h.val
    refine ⟨by dsimp only [c]; positivity,?_⟩
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) hden)).mpr
    exact hchoose.trans (by nlinarith only [hden,pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j])
  have hc2 (h : Fin (j+1)) : (c h)^2 ≤ (2 : ℝ)^(2*j) := by
    have hh := pow_le_pow_left₀ (hc h).1 (hc h).2 2
    convert hh using 1
    rw [← pow_mul]
    congr 1
    omega
  have hterm (h : Fin (j+1)) : (c h*U h)^2 ≤ (2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j)*C := by
    rw [mul_pow]
    calc
      _ ≤ (2 : ℝ)^(2*j)*((j+r : ℝ)^(4*j)*C) :=
        mul_le_mul (hc2 h) (hU h) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hcombined : (D*H)^2 ≤ (2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j+2)*C := by
    rw [hmoment]
    have hh := hsum_bound ((2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j)*C) (fun h : Fin (j+1) => c h*U h) hterm
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh
    have hhead : (j+1 : ℝ) ≤ j+r := by exact_mod_cast (show j+1 ≤ j+r by omega)
    calc
      _ ≤ (j+1 : ℝ)^2*((2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j)*C) := hh
      _ ≤ (j+r : ℝ)^2*((2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j)*C) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hfinal : H^2 ≤ ((2 : ℝ)^(2*j)*(j+r : ℝ)^(4*j+2)*C)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hcombined]
  change H^2 ≤ _
  convert hfinal using 1
  dsimp only [C,D,m]
  ring


/-- For `1 ≤ r`, `2(j + r) ≤ n - s`, `n ≤ 2(n - s)` and normalized `a`, the degree-`j` layer of a
layered normalized representation `b` of `coefficientRepresentation (coefficientAvoidance a R V)`
has second moment at most `2^(5j+3r) (j+r)^(4j+2) s^(2r) / (n - s)^r` times
`E[(coefficientRepresentation a)²]`. -/
theorem coefficientAvoidance_layer_le {s j r n : ℕ} (hr : 1 ≤ r)
    (hn : 2*(j+r) ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray (j+r) n) (ha : IsNormalizedArray (j+r) a) (R V : OrderedTuple s n)
    (b : ∀ j, CoefficientArray j (n-s))
    (hrep : IsLayeredNormalizedRepresentation (j+r) (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b j) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        (((2 : ℝ)^(2*j+3*(j+r))*(j+r : ℝ)^(4*j+2)*(s : ℝ)^(2*r))/((n-s : ℕ) : ℝ)^r)*
          ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let Ek : ℝ := (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b j) π^2)/N
  let Ma : ℝ := ∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2
  let Mb : ℝ := ∑ S : OrderedTuple j m, ∑ T : OrderedTuple j m, b j S T^2
  let D : ℝ := m.descFactorial (j+r)
  let B : ℝ := (j+r : ℝ)^(4*j+2)*(s : ℝ)^(2*r)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hEk : 0 ≤ Ek := by dsimp only [Ek,N]; positivity
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp only [m]; omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmass {d q : ℕ} (hdq : d ≤ q) (hq : 0 < (q : ℝ))
      (c : CoefficientArray d q) (hc : IsNormalizedArray d c) :
      (∑ S : OrderedTuple d q, ∑ T : OrderedTuple d q, c S T^2) ≤
        (q : ℝ)^d*((∑ π : Equiv.Perm (Fin q), coefficientRepresentation c π^2) /
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) := by
    let M : ℝ := ∑ S : OrderedTuple d q, ∑ T : OrderedTuple d q, c S T^2
    let E0 : ℝ := (∑ π : Equiv.Perm (Fin q), coefficientRepresentation c π^2) /
      (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
    have hf : 0 < (Nat.factorial d : ℝ) := by positivity
    have hf1 : (1 : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_pos d
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hh := coefficient_energy_le_factorial_mean hdq c hc
    change ((Nat.factorial d : ℝ)^2/(q : ℝ)^d)*M ≤ (Nat.factorial d : ℝ)*E0 at hh
    rw [div_mul_eq_mul_div] at hh
    have hclear := (div_le_iff₀ (pow_pos hq d)).mp hh
    have hcancel : (Nat.factorial d : ℝ)*M ≤ E0*(q : ℝ)^d := by
      apply (mul_le_mul_iff_left₀ hf).mp
      nlinarith only [hclear]
    have hfirst : M ≤ (Nat.factorial d : ℝ)*M := by nlinarith only [hf1,hM]
    exact hfirst.trans (by simpa only [mul_comm] using hcancel)
  have hMa : Ma ≤ (n : ℝ)^(j+r)*E := hmass (by omega) hn0 a ha
  have hMb : Mb ≤ (m : ℝ)^j*Ek := hmass (by dsimp only [m]; omega) hm (b j) (hrep.1 j)
  have hMa' : Ma ≤ (2 : ℝ)^(j+r)*(m : ℝ)^(j+r)*E := by
    have hnm : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
    calc
      _ ≤ (n : ℝ)^(j+r)*E := hMa
      _ ≤ (2*(m : ℝ))^(j+r)*E := by gcongr
      _ = _ := by rw [mul_pow]
  have hdual : (∑ π : Equiv.Perm (Fin m),
      coefficientRepresentation (coefficientAvoidance a R V) π*coefficientRepresentation (b j) π)/N=Ek := by
    rw [layered_representation_pairing_layer_eq (Nat.le_add_right j r) _ b hrep]
  have hpair := coefficientAvoidance_pairing_sq_le hr (by omega : 2*j+r ≤ n-s) a ha R V (b j) (hrep.1 j)
  change ((∑ π : Equiv.Perm (Fin m),
    coefficientRepresentation (coefficientAvoidance a R V) π*coefficientRepresentation (b j) π)/N)^2 ≤ _ at hpair
  rw [hdual] at hpair
  have hpair' : Ek^2 ≤ ((2 : ℝ)^(2*j)*B*Ma*Mb)/D^2 := by
    convert hpair using 1
    dsimp only [B,Ma,Mb,D,m]
    ring
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.descFactorial_pos.mpr (show j+r ≤ m by dsimp only [m]; omega)
  have hclear := (le_div_iff₀ (sq_pos_of_pos hD)).mp hpair'
  have hlow := ForMathlib.pow_le_two_pow_mul_descFactorial (by dsimp only [m]; omega : 2*(j+r) ≤ m+2)
  have hsq : (m : ℝ)^(2*(j+r)) ≤ (2 : ℝ)^(2*(j+r))*D^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ)^(j+r)) hlow 2
    convert hh using 1 <;> ring
  have htwo : (2 : ℝ)^(2*(j+r))*(2 : ℝ)^(2*j)*(2 : ℝ)^(j+r)=(2 : ℝ)^(2*j+3*(j+r)) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hmpow : (m : ℝ)^(j+r)*(m : ℝ)^j=(m : ℝ)^(2*j+r) := by
    rw [← pow_add]
    congr 1
    omega
  have hupper : (m : ℝ)^(2*(j+r))*Ek^2 ≤ (2 : ℝ)^(2*j+3*(j+r))*B*(m : ℝ)^(2*j+r)*E*Ek := by
    calc
      _ ≤ ((2 : ℝ)^(2*(j+r))*D^2)*Ek^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg Ek)
      _ ≤ (2 : ℝ)^(2*(j+r))*((2 : ℝ)^(2*j)*B*Ma*Mb) := by nlinarith only [hclear,pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2*(j+r))]
      _ ≤ (2 : ℝ)^(2*(j+r))*((2 : ℝ)^(2*j)*B*((2 : ℝ)^(j+r)*(m : ℝ)^(j+r)*E)*((m : ℝ)^j*Ek)) := by
        dsimp only [B]
        gcongr
      _ = ((2 : ℝ)^(2*(j+r))*(2 : ℝ)^(2*j)*(2 : ℝ)^(j+r))*B*((m : ℝ)^(j+r)*(m : ℝ)^j)*E*Ek := by ring
      _ = _ := by rw [htwo,hmpow]
  have hcmp : (m : ℝ)^r*Ek^2 ≤ (2 : ℝ)^(2*j+3*(j+r))*B*E*Ek := by
    apply (mul_le_mul_iff_left₀ (pow_pos hm (2*j+r))).mp
    have heq : 2*(j+r)=(2*j+r)+r := by omega
    rw [heq,pow_add] at hupper
    convert hupper using 1 <;> ring
  suffices hfinish : Ek ≤ (((2 : ℝ)^(2*j+3*(j+r))*B)/(m : ℝ)^r)*E by
    simpa only [B,mul_assoc] using hfinish
  by_cases hz : Ek=0
  · rw [hz]
    dsimp only [B]
    positivity
  · have hpos : 0 < Ek := lt_of_le_of_ne hEk (Ne.symm hz)
    have hlast : (m : ℝ)^r*Ek ≤ (2 : ℝ)^(2*j+3*(j+r))*B*E := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      convert hcmp using 1 <;> ring
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hm r)).mpr (by linarith only [hlast])

end Slice.SymmetricGroup
