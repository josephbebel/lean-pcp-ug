import Slice.SymmetricGroup.Gram.Prefix.Containing
import Slice.SymmetricGroup.Gram.Prefix.Mass

/-!
# Second moments of fixed-head parts in degree at most six

For total degree `h + k ≤ 6`, prefix size `s ≤ 6` and `n - s ≥ 2^113`, the constants in
`coefficientPrefixPart_layer_le` and `exists_coefficientPrefixPart_top_le` are at most `1` and
`192` (`small_degree_prefix_layer_factor_le`, `small_degree_prefix_top_factor_le`). Writing the
representation of a fixed-head part as the sum of its normalized layers, its second moment is
then at most `256` times the sum of the analytic influences of `a` at the sub-prefixes of size `h`
(`coefficientPrefixPart_secondMoment_le_small_degree`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `1 ≤ r`, `h + j + r ≤ 6`, `s ≤ 6` and `m ≥ 2^113`, the constant of
`coefficientPrefixPart_layer_le`,
`2^(5j+3r) (j+r)^(4j+2) C(h+j+r, h)² s^(h+2r) / (((h+j+r)!)² m^r)`, is at most `1`. -/
theorem small_degree_prefix_layer_factor_le {h j r s m : ℕ} (hr : 1 ≤ r)
    (hd : h+(j+r) ≤ 6) (hs : s ≤ 6) (hm : 2^113 ≤ m) :
    (((2 : ℝ)^(2*j+3*(j+r))*(j+r : ℝ)^(4*j+2)*
      ((h+(j+r)).choose h : ℝ)^2*(s : ℝ)^(h+2*r))/
      ((Nat.factorial (h+(j+r)) : ℝ)^2*(m : ℝ)^r)) ≤ 1 := by
  have hj : j ≤ 5 := by omega
  have hk : j+r ≤ 6 := by omega
  have hfirst : (2 : ℝ)^(2*j+3*(j+r)) ≤ (2 : ℝ)^28 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : (j+r : ℝ) ≤ 6 := by exact_mod_cast hk
  have hsR : (s : ℝ) ≤ 6 := by exact_mod_cast hs
  have hchoose : ((h+(j+r)).choose h : ℝ)^2 ≤ (2 : ℝ)^12 := by
    have hh : (h+(j+r)).choose h ≤ 2^6 :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hd)
    have hhR : ((h+(j+r)).choose h : ℝ) ≤ (2 : ℝ)^6 := by exact_mod_cast hh
    have hh2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (h+(j+r)).choose h) hhR 2
    simpa only [← pow_mul] using hh2
  have hcombined : (j+r : ℝ)^(4*j+2)*(s : ℝ)^(h+2*r) ≤ (6 : ℝ)^24 := by
    calc
      _ ≤ (6 : ℝ)^(4*j+2)*(6 : ℝ)^(h+2*r) := by gcongr
      _ = (6 : ℝ)^((4*j+2)+(h+2*r)) := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : (2 : ℝ)^(2*j+3*(j+r))*(j+r : ℝ)^(4*j+2)*
      ((h+(j+r)).choose h : ℝ)^2*(s : ℝ)^(h+2*r) ≤ (2 : ℝ)^104 := by
    calc
      _ = (2 : ℝ)^(2*j+3*(j+r))*((j+r : ℝ)^(4*j+2)*(s : ℝ)^(h+2*r))*
          ((h+(j+r)).choose h : ℝ)^2 := by ring
      _ ≤ (2 : ℝ)^28*(6 : ℝ)^24*(2 : ℝ)^12 := by gcongr
      _ ≤ _ := by norm_num
  have hmR : (2 : ℝ)^113 ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by norm_num at hm; omega)
  have hmpow : (2 : ℝ)^104 ≤ (m : ℝ)^r := by
    calc
      _ ≤ (2 : ℝ)^113 := by norm_num
      _ ≤ (m : ℝ) := hmR
      _ = (m : ℝ)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm1 hr
  have hf : (1 : ℝ) ≤ (Nat.factorial (h+(j+r)) : ℝ)^2 := by
    have hh : (1 : ℝ) ≤ Nat.factorial (h+(j+r)) := by exact_mod_cast Nat.factorial_pos _
    nlinarith only [hh]
  have hden : (2 : ℝ)^104 ≤ (Nat.factorial (h+(j+r)) : ℝ)^2*(m : ℝ)^r :=
    hmpow.trans (by nlinarith only [hf,pow_nonneg (by positivity : (0 : ℝ) ≤ m) r])
  apply (div_le_one (by positivity : (0 : ℝ) <
    (Nat.factorial (h+(j+r)) : ℝ)^2*(m : ℝ)^r)).mpr
  exact hnum.trans hden

/-- For `1 ≤ k`, `h + k ≤ 6`, `s ≤ 6`, `m ≥ 2^113` and `n ≤ 2m`, the constant of
`exists_coefficientPrefixPart_top_le`,
`2 k! / m^{(k)} · C(h+k, h)² s^h n^k / ((h+k)!)²`, is at most `192`. -/
theorem small_degree_prefix_top_factor_le {h k s m n : ℕ} (hk : 1 ≤ k)
    (hd : h+k ≤ 6) (hs : s ≤ 6) (hm : 2^113 ≤ m) (hn : n ≤ 2*m) :
    (2*(Nat.factorial k : ℝ)/(m.descFactorial k : ℝ))*
      (((h+k).choose h : ℝ)^2*(s : ℝ)^h*(n : ℝ)^k/(Nat.factorial (h+k) : ℝ)^2) ≤ 192 := by
  have hk6 : k ≤ 6 := by omega
  have hh5 : h ≤ 5 := by omega
  have hmN : 12 ≤ m := by norm_num at hm; omega
  let D : ℝ := m.descFactorial k
  have hD : 0 < D := by dsimp only [D]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k ≤ m)
  have hnm : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hn
  have hsR : (s : ℝ) ≤ 6 := by exact_mod_cast hs
  have hlow := ForMathlib.pow_le_two_pow_mul_descFactorial (by omega : 2*k ≤ m+2)
  have hnD : (n : ℝ)^k ≤ (2 : ℝ)^(2*k)*D := by
    calc
      _ ≤ (2*(m : ℝ))^k := by gcongr
      _ = (2 : ℝ)^k*(m : ℝ)^k := by rw [mul_pow]
      _ ≤ (2 : ℝ)^k*((2 : ℝ)^k*(m.descFactorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by dsimp only [D]; rw [show 2*k=k+k by omega,pow_add]; ring
  have hscalar : (2*(Nat.factorial k : ℝ)/D)*
      (((h+k).choose h : ℝ)^2*(s : ℝ)^h*(n : ℝ)^k/(Nat.factorial (h+k) : ℝ)^2) ≤
      ((2 : ℝ)^(2*k+1)*(Nat.factorial k : ℝ)*((h+k).choose h : ℝ)^2*(6 : ℝ)^h)/
        (Nat.factorial (h+k) : ℝ)^2 := by
    calc
      _ ≤ (2*(Nat.factorial k : ℝ)/D)*
          (((h+k).choose h : ℝ)^2*(6 : ℝ)^h*((2 : ℝ)^(2*k)*D)/(Nat.factorial (h+k) : ℝ)^2) := by
        gcongr
      _ = _ := by
        rw [show (2 : ℝ)^(2*k+1)=(2 : ℝ)^(2*k)*2 from pow_succ 2 (2*k)]
        field_simp
  have hnum : ((2 : ℝ)^(2*k+1)*(Nat.factorial k : ℝ)*((h+k).choose h : ℝ)^2*(6 : ℝ)^h)/
      (Nat.factorial (h+k) : ℝ)^2 ≤ 192 := by
    interval_cases h <;> interval_cases k <;> norm_num at hd <;> norm_num [Nat.choose]
  exact hscalar.trans hnum

/-- For normalized `a` with `1 ≤ k`, `h + k ≤ 6`, `s ≤ 6`, `n - s ≥ 2^113` and `n ≤ 2(n - s)`, the
second moment of `coefficientRepresentation (coefficientPrefixPart a R V)` is at most `256` times
`∑_H permAnalyticInfluenceLayer a (R ∘ H) (V ∘ H)`, the sum over sub-prefixes of size `h`. -/
theorem coefficientPrefixPart_secondMoment_le_small_degree {h k s n : ℕ} (hk : 1 ≤ k)
    (hd : h+k ≤ 6) (hs : s ≤ 6) (hm : 2^113 ≤ n-s) (hn : n ≤ 2*(n-s))
    (a : CoefficientArray (h+k) n) (ha : IsNormalizedArray (h+k) a) (R V : OrderedTuple s n) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) a R V) π^2)/
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        256*∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h k) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let L : ℝ := ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h k) a
    ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  let F := coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) a R V)
  have hL : 0 ≤ L := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation k F (coefficientRepresentation_mem_permDegreeLE _)
  have hlower (j : ℕ) (hj : j<k) : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b j) π^2)/N ≤ L := by
    obtain ⟨r,hr,hkr⟩ : ∃ r, 1 ≤ r ∧ k=j+r := ⟨k-j,by omega,by omega⟩
    subst k
    have hdim : 2*(j+r) ≤ n-s := by norm_num at hm; omega
    have hh := coefficientPrefixPart_layer_le (h := h) (j := j) (r := r) hr hdim hn a ha R V b hrep
    exact hh.trans (by
      change _*L ≤ L
      exact (mul_le_mul_of_nonneg_right (small_degree_prefix_layer_factor_le hr hd hs hm) hL).trans_eq (one_mul L))
  cases k with
  | zero => omega
  | succ k =>
    have hdim : 4*(k+1) ≤ n-s := by norm_num at hm; omega
    obtain ⟨t,G,ht,hG,hFG,hbudget⟩ := exists_coefficientPrefixPart_top_le hdim a
      (isCoordinateSymmetric_of_isNormalizedArray a ha) R V
    have hdual := layered_representation_pairing_layer_eq (by omega : k+1 ≤ k+1) F b hrep
    have horth := normalized_representation_orthogonal_lower (Nat.lt_succ_self k) (b (k+1)) (hrep.1 (k+1)) G hG
    have hpair : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π*coefficientRepresentation (b (k+1)) π) =
        ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b (k+1)) π^2 := by
      change F=coefficientRepresentation t+G at hFG
      rw [hFG] at hdual
      simp only [Pi.add_apply,add_mul,sum_add_distrib] at hdual
      rw [horth,add_zero] at hdual
      exact hdual
    have hactual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b (k+1)) π^2) ≤
        ∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π^2 := by
      have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m)))
        (coefficientRepresentation t) (coefficientRepresentation (b (k+1)))
      rw [hpair] at hcs
      let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b (k+1)) π^2
      have hB : 0 ≤ B := by dsimp only [B]; positivity
      change B^2 ≤ _*B at hcs
      change B ≤ _
      by_cases hz : B=0
      · rw [hz]; positivity
      · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
        nlinarith only [hcs]
    have htop : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b (k+1)) π^2)/N ≤ 192*L := by
      have hh := (div_le_div_of_nonneg_right hactual hN.le).trans hbudget
      have hscaled := mul_le_mul_of_nonneg_right (small_degree_prefix_top_factor_le hk hd hs hm hn) hL
      exact hh.trans (by simpa only [L,mul_assoc] using hscaled)
    have hsum := layered_representation_secondMoment_eq F b hrep
    have htotal : (∑ π : Equiv.Perm (Fin m), F π^2)/N =
        ∑ j ∈ range (k+1+1), (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b j) π^2)/N := by
      rw [hsum,sum_div]
    rw [htotal,sum_range_succ]
    have hlo : (∑ j ∈ range (k+1), (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b j) π^2)/N) ≤
        ((k+1 : ℕ) : ℝ)*L := by
      have hh := sum_le_sum (fun j (hj : j ∈ range (k+1)) => hlower j (mem_range.mp hj))
      simpa only [sum_const,card_range,nsmul_eq_mul] using hh
    have hkR : ((k+1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show k+1 ≤ 6 by omega)
    have hscaled := mul_le_mul_of_nonneg_right hkR hL
    change _ ≤ 256*L
    linarith only [hlo,htop,hscaled,hL]

end Slice.SymmetricGroup
