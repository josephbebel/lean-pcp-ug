import Slice.SymmetricGroup.Gram.Quartic.Prefix
import Slice.SymmetricGroup.Gram.Quartic.Avoidance

/-!
# The part of degree three and four of a degree-four restriction

For a normalized degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s`, the
restriction `π ↦ F_a (prefixExtendPermutation R V π)` of `F_a = coefficientRepresentation a` to the
fiber `π(R) = V` is a sum of fixed-head parts (`quartic_prefix_restriction_eq`). This file bounds
the degree-4 layer of the head-free part `coefficientAvoidance a R V`
(`quartic_avoidance_top_layer_le`) and the normalized cubic part of the one-head part
(`exists_quartic_containing_cubic_top_le`). Together with the cubic layer of the head-free part,
they give `exists_quartic_restriction_high_part_le`: the restriction is a function of degree at most
two plus a part whose mean square is bounded by the energy of `F_a` and the singleton analytic
influences of `a`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- Let `b` be a layered normalized representation of the head-free part
`coefficientAvoidance a R V` (the coefficients of `a` whose tuples avoid `R` and `V`). If
`n - s ≥ 16` and `n ≤ 2(n - s)`, the degree-4 layer `b 4` has mean square at most `6144` times the
mean square of `F_a` on `S_n`. -/
theorem quartic_avoidance_top_layer_le {s n : ℕ}
    (hn : 16 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n)
    (b : ∀ k, CoefficientArray k (n-s))
    (hrep : IsLayeredNormalizedRepresentation 4 (coefficientRepresentation (coefficientAvoidance a R V)) b) :
    (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation (b 4) π^2) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
        6144*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let M : ℝ := ∑ S : OrderedTuple 4 n, ∑ T : OrderedTuple 4 n, a S T^2
  let A := coefficientAvoidance a R V
  let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π^2
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)*((m-3 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : M ≤ (n : ℝ)^4*E := by
    have hc := coefficient_energy_le_factorial_mean (by omega : 4 ≤ n) a ha
    have h : (576*M)/(n : ℝ)^4 ≤ 24*E := by
      norm_num at hc
      convert hc using 1
      dsimp only [M,E]
      ring
    have hh := (div_le_iff₀ (pow_pos hn0 4)).mp h
    nlinarith only [hh,mul_nonneg (pow_nonneg hn0.le 4) hE]
  have hM' : M ≤ 128*D*E := by
    have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
    have hm1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
    have hm2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
    have hm3 : (m : ℝ) ≤ 2*((m-3 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-3) by dsimp [m]; omega)
    calc
      _ ≤ (n : ℝ)^4*E := hM
      _ ≤ (2*(m : ℝ))^4*E := by gcongr
      _ = 16*(m : ℝ)*(m : ℝ)*(m : ℝ)*(m : ℝ)*E := by ring
      _ ≤ 16*(m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ))*(2*((m-3 : ℕ) : ℝ))*E := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hrepF (π : Equiv.Perm (Fin m)) : coefficientRepresentation A π =
      coefficientRepresentation (b 0) π+coefficientRepresentation (b 1) π+
        coefficientRepresentation (b 2) π+coefficientRepresentation (b 3) π+
          coefficientRepresentation (b 4) π := by
    have h := congrFun hrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h04 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<4) (b 0) (b 4) (hrep.1 4)
  have h14 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<4) (b 1) (b 4) (hrep.1 4)
  have h24 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<4) (b 2) (b 4) (hrep.1 4)
  have h34 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 3<4) (b 3) (b 4) (hrep.1 4)
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π*coefficientRepresentation (b 4) π)=B := by
    simp_rw [hrepF,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h04,h14,h24,h34,zero_add,zero_add,zero_add,zero_add]
  have hpair := normalized_bilinear_moment_sq_le hn A (b 4)
    (isCoordinateSymmetric_coefficientAvoidance a ha.coordinateSymmetric R V) (hrep.1 4)
  rw [hdual] at hpair
  have hS : B ≤ 48*(Nat.factorial (m-4) : ℝ)*M := by
    have hA := coefficientAvoidance_mass_le a R V
    change (∑ S : OrderedTuple 4 m, ∑ T : OrderedTuple 4 m, A S T^2) ≤ M at hA
    have hu : B^2 ≤ (48*(Nat.factorial (m-4) : ℝ)*M)*B := by
      norm_num at hpair
      exact hpair.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) hB)
    by_cases hz : B=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      convert hu using 1 <;> ring
  have hfact : N = D*(Nat.factorial (m-4) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 4) (by dsimp [m]; omega)
    dsimp only [N,D]
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  have hbound : B ≤ N*(6144*E) := by
    calc
      _ ≤ 48*(Nat.factorial (m-4) : ℝ)*M := hS
      _ ≤ 48*(Nat.factorial (m-4) : ℝ)*(128*D*E) := by gcongr
      _ = _ := by rw [hfact]; ring
  exact (div_le_iff₀ hN).mpr (by linarith only [hbound])

/-- If `n - s ≥ 12` and `n ≤ 2(n - s)`, the one-head part
`coefficientPrefixPart (h := 1) (k := 3) a R V` of the restriction has representation `F_b + G`
with `b` a normalized cubic array and `G` of degree at most two, and the mean square of `F_b` is at
most `16 s` times the sum of the singleton analytic influence layers `I^A_{R_i,V_i}` of `a`. -/
theorem exists_quartic_containing_cubic_top_le {s n : ℕ}
    (hn : 12 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray 3 (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray 3 b ∧ G∈permDegreeLE (n-s) 2 ∧
      coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 3) a R V)=coefficientRepresentation b+G ∧
      (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation b π^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          16*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
            (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let I : ℝ := ∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
    (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
  let M : ℝ := ∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m,
    coefficientPrefixPart (h := 1) (k := 3) a R V S T^2
  let D : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)
  have hI : 0 ≤ I := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hn2 : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hbalance
  have h1 : (m : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by dsimp [m]; omega)
  have h2 : (m : ℝ) ≤ 2*((m-2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2*(m-2) by dsimp [m]; omega)
  have hnD : (n : ℝ)^3 ≤ 32*D := by
    calc
      _ ≤ (2*(m : ℝ))^3 := by gcongr
      _ = 8*(m : ℝ)*(m : ℝ)*(m : ℝ) := by ring
      _ ≤ 8*(m : ℝ)*(2*((m-1 : ℕ) : ℝ))*(2*((m-2 : ℕ) : ℝ)) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hmass : M ≤ (s : ℝ)*D*I := by
    have h := quartic_containing_cubic_mass_le (by omega : 0 < n) a R V
    change M ≤ ((s : ℝ)*(n : ℝ)^3/36)*I at h
    have hb : (n : ℝ)^3/36 ≤ D := by nlinarith only [hnD,hD]
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ s)
    have hh' : (s : ℝ)*(n : ℝ)^3/36 ≤ (s : ℝ)*D := by
      convert hh using 1
      ring
    exact h.trans (mul_le_mul_of_nonneg_right hh' hI)
  obtain ⟨b,G,hb,hG,hrep,hS⟩ := exists_normalized_top_component_le hn
    (coefficientPrefixPart (h := 1) (k := 3) a R V)
    (isCoordinateSymmetric_coefficientPrefixPart (h := 1) (k := 3) a ha R V)
  refine ⟨b,G,hb,hG,hrep,?_⟩
  have hfact : N = D*(Nat.factorial (m-3) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := m) (k := 3) (by dsimp [m]; omega)
    dsimp only [N,D]
    simp only [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (by simpa [Nat.descFactorial_succ,mul_comm,mul_left_comm,mul_assoc] using h.symm)
  have hbound : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation b π^2) ≤ N*(16*(s : ℝ)*I) := by
    calc
      _ ≤ 12*(Nat.factorial (m-3) : ℝ)*M := by norm_num at hS; exact hS
      _ ≤ 12*(Nat.factorial (m-3) : ℝ)*((s : ℝ)*D*I) := by gcongr
      _ ≤ 16*(Nat.factorial (m-3) : ℝ)*((s : ℝ)*D*I) := by
        gcongr
        norm_num
      _ = _ := by rw [hfact]; ring
  exact (div_le_iff₀ hN).mpr (by linarith only [hbound])


/-- If `n - s ≥ 16` and `s ≤ n - s`, the restriction of `F_a` (for a normalized degree-4 array `a`)
to the fiber `π(R) = V` is `U + G` with `G` of degree at most two and
`E[U²] ≤ 3((2^37 s² / (n - s) + 6144) E[F_a²] + 16 s ∑ᵢ I^A_{R_i,V_i})`. Here `U` is the sum of the
cubic and quartic layers of the head-free part and the normalized cubic part of the one-head
part. -/
theorem exists_quartic_restriction_high_part_le {s n : ℕ}
    (hn : 16 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 2 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            3*((((2 : ℝ)^37*(s : ℝ)^2)/((n-s : ℕ) : ℝ)+6144)*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
              16*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
                (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hN : 0 < N := by dsimp [N]; positivity
  have hbalance : n ≤ 2*(n-s) := by omega
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 4
    (coefficientRepresentation (coefficientAvoidance a R V))
    (coefficientRepresentation_mem_permDegreeLE _)
  have hb3 := quartic_avoidance_cubic_layer_le (by omega : 12 ≤ n-s) hs a ha R V b hrep
  have hb4 := quartic_avoidance_top_layer_le hn hbalance a ha R V b hrep
  obtain ⟨c,Gc,hc,hGc,hC,hc3⟩ := exists_quartic_containing_cubic_top_le (by omega : 12 ≤ n-s)
    hbalance a ha.coordinateSymmetric R V
  obtain ⟨G0,hG0,hpoint⟩ := exists_quartic_restriction_quadratic_remainder a ha.coordinateSymmetric R V
  let U : Equiv.Perm (Fin m) → ℝ := fun π =>
    coefficientRepresentation (b 3) π+coefficientRepresentation (b 4) π+coefficientRepresentation c π
  let G : Equiv.Perm (Fin m) → ℝ :=
    coefficientRepresentation (b 0)+coefficientRepresentation (b 1)+coefficientRepresentation (b 2)+Gc+G0
  have hmono {j : ℕ} (hj : j ≤ 2) : permDegreeLE m j ≤ permDegreeLE m 2 := by
    apply Submodule.span_mono
    rintro H ⟨t,ht,P,Q,rfl⟩
    exact ⟨t,ht.trans hj,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 2 :=
    (permDegreeLE m 2).add_mem
      ((permDegreeLE m 2).add_mem
        ((permDegreeLE m 2).add_mem
          ((permDegreeLE m 2).add_mem
            (hmono (by decide : 0 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (b 0)))
            (hmono (by decide : 1 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (b 1))))
          (coefficientRepresentation_mem_permDegreeLE (b 2))) hGc) hG0
  refine ⟨U,G,hG,?_,?_⟩
  · intro π
    rw [hpoint]
    have hav := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add] at hav
    have hcpoint := congrFun hC π
    simp only [Pi.add_apply] at hcpoint
    rw [hav,hcpoint]
    dsimp only [U,G,Pi.add_apply]
    ring
  · have hsq (π : Equiv.Perm (Fin m)) : U π^2 ≤
        3*coefficientRepresentation (b 3) π^2+3*coefficientRepresentation (b 4) π^2+
          3*coefficientRepresentation c π^2 := by
      dsimp only [U]
      nlinarith [sq_nonneg (coefficientRepresentation (b 3) π-coefficientRepresentation (b 4) π),
        sq_nonneg (coefficientRepresentation (b 3) π-coefficientRepresentation c π),
        sq_nonneg (coefficientRepresentation (b 4) π-coefficientRepresentation c π)]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsq π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    simp only [add_div,mul_div_assoc] at hdiv
    change _/N ≤ _ at hb3 hb4 hc3 ⊢
    nlinarith only [hdiv,hb3,hb4,hc3]

end
end Slice.SymmetricGroup
