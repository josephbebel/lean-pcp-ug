import Slice.SymmetricGroup.Gram.CubicGlobal

/-!
# Quadratic layers at arbitrary prefixes

A quadratic mask function on `Finset (Fin m)` is determined by its slice averages at sizes `m - 2`,
`m - 1` and `m` (`quadratic_mask_interpolation`). As in `Slice.SymmetricGroup.Gram.LinearPrefix`,
Jensen's inequality on each slice then shows that a quadratic function on `S_n` that is
`ε`-pseudorandom at degree two has conditional second moment at most `9 m⁴ 2^(2m) ε` at every prefix
of size `m ≥ 2` (`permCondSq_quadratic_amplified`).

Applied to the quadratic layer of a normalized layered representation, whose conditional second
moments at prefixes of size at most two are bounded by `original_quadratic_two_prefix_le`, this
bounds the quadratic layer at every prefix of size at most `d`
(`original_quadratic_layer_prefix_le`). Combined with the linear-layer bound
`original_linear_layer_prefix_le`, it gives `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` at every
prefix of size `2 ≤ s ≤ d` when the only nonzero layers of degree at least three are of a single
degree `k` (`permAnalyticInfluence_quadraticPlusLayer_le`).
-/

namespace Slice.SymmetricGroup
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- A mask function of degree at most two on `Finset (Fin m)`, `2 ≤ m`, satisfies
`f ∅ = m(m-1)/2 · A_{m-2} f - m(m-2) · A_{m-1} f + (m-1)(m-2)/2 · A_m f`, where `A_t` is the average
over masks of size `t`. -/
theorem quadratic_mask_interpolation {m : ℕ} (hm : 2 ≤ m)
    {f : Finset (Fin m) → ℝ} (hf : f ∈ maskDegreeLE m 2) :
    f ∅ = ((m : ℝ)*((m-1 : ℕ) : ℝ)/2)*maskSliceAverage m (m-2) f-
      ((m : ℝ)*((m-2 : ℕ) : ℝ))*maskSliceAverage m (m-1) f+
        (((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)/2)*maskSliceAverage m m f := by
  obtain ⟨P,hP,hval⟩ := maskSliceAverage_eq_polynomial_of_mem hf
  have hnat : P.natDegree < 3 := by
    by_cases hz : P=0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hP
  rw [← maskSliceAverage_zero f,hval 0 (by omega),hval (m-2) (by omega),
    hval (m-1) (by omega),hval m le_rfl]
  rw [P.as_sum_range_C_mul_X_pow' hnat]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,
    eval_add,eval_mul,eval_C,eval_X,eval_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_sub hm]
  norm_num
  ring

/-- A function `F` on `S_n` of degree at most two that is `ε`-pseudorandom at degree two satisfies
`permCondSq F S T ≤ 9 m⁴ 2^(2m) ε` at every prefix pair of size `m`, for `2 ≤ m` and `2m ≤ n`. -/
theorem permCondSq_quadratic_amplified {m n : ℕ} (hm : 2 ≤ m) (hn : 2*m ≤ n)
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ permDegreeLE n 2)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 2 ε F) (S T : OrderedTuple m n) :
    permCondSq F S T ≤ 9*(m : ℝ)^4*(2 : ℝ)^(2*m)*ε := by
  classical
  let C := {C : OrderedTuple m n // ∀ a, C.val a ∉ univ.image S.val}
  let P := permConstraintFiber S T
  let N : ℝ := (Fintype.card C : ℝ)*Fintype.card P
  let G : C → P → Finset (Fin m) → ℝ :=
    fun b π M => F (π.val*switchProduct S.val b.val.val M)
  have hCcard : Fintype.card C = (n-m).descFactorial m := by
    dsimp [C]
    rw [card_outside_orderedTuple,card_image_of_injective _ S.property]
    simp
  have hCpos : 0 < (Fintype.card C : ℝ) := by
    rw [hCcard]
    exact_mod_cast Nat.descFactorial_pos.mpr (show m ≤ n-m by omega)
  have hPpos : 0 < (Fintype.card P : ℝ) := by
    dsimp [P]
    rw [card_permConstraintFiber]
    positivity
  have hN : 0 < N := mul_pos hCpos hPpos
  have hmean (M : Finset (Fin m)) (hM : m-2 ≤ M.card) :
      (∑ b : C, ∑ π : P, G b π M^2)/N ≤ (2 : ℝ)^(2*m)*ε := by
    have hcond := permCondSq_le_of_pseudoRandomPerm (k := m-M.card)
      (by omega : m-M.card ≤ 2) (by omega : 2 ≤ n) hpr
      (maskRetainedTuple M S) (maskRetainedTuple M T)
    exact mean_switch_sq_le_of_permCondSq hn M S T F hcond
  have hslice (t : ℕ) (ht : t ≤ m) (htlow : m-2 ≤ t) :
      (∑ b : C, ∑ π : P, maskSliceAverage m t (G b π)^2)/N ≤ (2 : ℝ)^(2*m)*ε := by
    let U := powersetCard t (univ : Finset (Fin m))
    have hc : 0 < (Nat.choose m t : ℝ) := by exact_mod_cast Nat.choose_pos ht
    calc
      _ ≤ (∑ b : C, ∑ π : P, maskSliceAverage m t (fun M => G b π M^2))/N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact sum_le_sum (fun b hb => sum_le_sum (fun π hπ => maskSliceAverage_sq_le ht (G b π)))
      _ = (∑ M ∈ U, (∑ b : C, ∑ π : P, G b π M^2)/N)/(Nat.choose m t : ℝ) := by
        simp only [maskSliceAverage,div_eq_mul_inv,sum_mul]
        calc
          _ = ∑ b : C, ∑ M ∈ U, ∑ π : P, G b π M^2*(Nat.choose m t : ℝ)⁻¹*N⁻¹ := by
            apply sum_congr rfl
            intro b hb
            exact sum_comm
          _ = ∑ M ∈ U, ∑ b : C, ∑ π : P, G b π M^2*(Nat.choose m t : ℝ)⁻¹*N⁻¹ := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro M hM
            apply sum_congr rfl
            intro b hb
            apply sum_congr rfl
            intro π hπ
            ring
      _ ≤ (∑ M ∈ U, (2 : ℝ)^(2*m)*ε)/(Nat.choose m t : ℝ) := by
        apply div_le_div_of_nonneg_right _ hc.le
        apply sum_le_sum
        intro M hM
        have hcard : M.card=t := (mem_powersetCard.mp hM).2
        exact hmean M (by omega)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,U,card_powersetCard,card_univ,Fintype.card_fin]
        field_simp
  have hpoint (b : C) (π : P) : F π.val^2 ≤
      3*(m : ℝ)^4*(maskSliceAverage m (m-2) (G b π)^2+
        maskSliceAverage m (m-1) (G b π)^2+maskSliceAverage m m (G b π)^2) := by
    have hmem := permDegreeLE_switch_mem_maskDegreeLE hF S.val b.val.val S.property b.val.property
      (by intro i j hij; exact b.property j (mem_image.mpr ⟨i,mem_univ _,hij⟩)) π.val
    have hid := quadratic_mask_interpolation hm hmem
    change G b π ∅ = _ at hid
    simp only [G,switchProduct_empty,mul_one] at hid
    let A : ℝ := (m : ℝ)*((m-1 : ℕ) : ℝ)/2
    let B : ℝ := (m : ℝ)*((m-2 : ℕ) : ℝ)
    let D : ℝ := ((m-1 : ℕ) : ℝ)*((m-2 : ℕ) : ℝ)/2
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hm1 : (0 : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) ≤ ((m-2 : ℕ) : ℝ) := by positivity
    have h1 : ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h2 : ((m-2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 2
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have hD0 : 0 ≤ D := by dsimp [D]; positivity
    have hA : A ≤ (m : ℝ)^2 := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left h1 hm0]
    have hB : B ≤ (m : ℝ)^2 := by dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left h2 hm0]
    have hD : D ≤ (m : ℝ)^2 := by
      dsimp [D]
      nlinarith [mul_le_mul h1 h2 hm2 hm0]
    have hAsq : A^2 ≤ (m : ℝ)^4 := by nlinarith [sq_nonneg ((m : ℝ)^2-A)]
    have hBsq : B^2 ≤ (m : ℝ)^4 := by nlinarith [sq_nonneg ((m : ℝ)^2-B)]
    have hDsq : D^2 ≤ (m : ℝ)^4 := by nlinarith [sq_nonneg ((m : ℝ)^2-D)]
    let x := maskSliceAverage m (m-2) (G b π)
    let y := maskSliceAverage m (m-1) (G b π)
    let z := maskSliceAverage m m (G b π)
    change F π.val^2 ≤ 3*(m : ℝ)^4*(x^2+y^2+z^2)
    change F π.val = A*x-B*y+D*z at hid
    rw [hid]
    calc
      _ ≤ 3*(A*x)^2+3*(B*y)^2+3*(D*z)^2 := by
        nlinarith [sq_nonneg (A*x+B*y),sq_nonneg (A*x-D*z),sq_nonneg (B*y+D*z)]
      _ = 3*A^2*x^2+3*B^2*y^2+3*D^2*z^2 := by ring
      _ ≤ 3*(m : ℝ)^4*x^2+3*(m : ℝ)^4*y^2+3*(m : ℝ)^4*z^2 := by gcongr
      _ = _ := by ring
  have hsource : (∑ b : C, ∑ π : P, F π.val^2)/N = permCondSq F S T := by
    rw [permCondSq_eq_permConstraintFiber_avg]
    simp only [sum_const,nsmul_eq_mul,N]
    dsimp [P]
    field_simp
  have hsum := sum_le_sum (fun b (hb : b ∈ (univ : Finset C)) =>
    sum_le_sum (fun π (hπ : π ∈ (univ : Finset P)) => hpoint b π))
  simp only [mul_add,sum_add_distrib,← mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN.le
  have h1 := hslice (m-2) (by omega) le_rfl
  have h2 := hslice (m-1) (by omega) (by omega)
  have h3 := hslice m le_rfl (by omega)
  have hform (x y z : ℝ) : (3*(m : ℝ)^4*x+3*(m : ℝ)^4*y+3*(m : ℝ)^4*z)/N =
      3*(m : ℝ)^4*(x/N+y/N+z/N) := by ring
  rw [hsource,hform] at hdiv
  calc
    _ ≤ 3*(m : ℝ)^4*((2 : ℝ)^(2*m)*ε+(2 : ℝ)^(2*m)*ε+(2 : ℝ)^(2*m)*ε) :=
      hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by positivity))
    _ = _ := by ring


/-- If `F` is `ε`-pseudorandom at degree `d ≥ 4`, `n > 2^(19d)`, with normalized layered
representation `a`, then `permCondSq (coefficientRepresentation (a 2)) R V ≤ 2^(19+4d) ε` at every
prefix pair of size `u ≤ d`. -/
theorem original_quadratic_layer_prefix_le {d n u : ℕ} (hd : 4 ≤ d)
    (hn : 2^(19*d) < n) (hu : u ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple u n) :
    permCondSq (coefficientRepresentation (a 2)) R V ≤ (2 : ℝ)^(19+4*d)*ε := by
  classical
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε := by
    simpa [permCondSq] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤
    (∑ π : Equiv.Perm (Fin n), F π^2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)).trans hglobal
  have hquad : IsPseudoRandomPerm 2 (32768*ε) (coefficientRepresentation (a 2)) :=
    fun P Q => original_quadratic_two_prefix_le (by omega : 2 ≤ d) hn F a hrep hpr P Q
  have hsqall : ∀ t : ℕ, 4 ≤ t → t^2 ≤ 2^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [pow_succ (2 : ℕ) j]
      nlinarith
  have hsq : d^2 ≤ 2^d := hsqall d hd
  by_cases hu2 : u ≤ 2
  · have h := permCondSq_le_of_pseudoRandomPerm hu2 (by omega : 2 ≤ n) hquad R V
    have hp : (32768 : ℝ) ≤ 2^(19+4*d) := by
      have ht : (2 : ℝ)^15 ≤ 2^(19+4*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at ht ⊢
      exact ht
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  · have h := permCondSq_quadratic_amplified (by omega : 2 ≤ u) (by omega : 2*u ≤ n)
      (coefficientRepresentation_mem_permDegreeLE (a 2)) hquad R V
    have hufour : u^4 ≤ (2^d)^2 := by
      calc
        _ = (u^2)^2 := by ring
        _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hu 2).trans hsq) 2
    have hnat : 9*u^4*2^(2*u)*32768 ≤ 2^(19+4*d) := by
      calc
        _ = (9*32768)*u^4*2^(2*u) := by ring
        _ ≤ 2^19*(2^d)^2*2^(2*d) := Nat.mul_le_mul
          (Nat.mul_le_mul (by decide : 9*32768 ≤ 2^19) hufour)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = _ := by ring
    have hscalar : (9 : ℝ)*(u : ℝ)^4*2^(2*u)*32768 ≤ (2 : ℝ)^(19+4*d) := by exact_mod_cast hnat
    have hscaled := mul_le_mul_of_nonneg_right hscalar hε
    nlinarith only [h,hscaled]

/-- Let `F` be `ε`-pseudorandom at degree `d ≥ 4`, `n > 2^(19d)`, with a normalized layered
representation `a` whose only possibly nonzero layers of degree at least three are of degree `k`,
`3 ≤ k ≤ d`. Then `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` at every prefix pair of size
`2 ≤ s ≤ d`. -/
theorem permAnalyticInfluence_quadraticPlusLayer_le {d k n s : ℕ}
    (hd : 4 ≤ d) (hn : 2^(19*d) < n) (hk : 3 ≤ k) (hkd : k ≤ d)
    (hs : 2 ≤ s) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hsupport : ∀ j, 3 ≤ j → j ≤ d → j ≠ k → a j = 0)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluence d a R V ≤ (2 : ℝ)^(4*d^2)*ε := by
  classical
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  have hdn : d ≤ n := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  let B : ℝ := (2 : ℝ)^(19+4*d)
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hmean : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hmean
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (Nat.zero_le d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hmean
  have hbase : ε ≤ B*ε := by nlinarith only [mul_le_mul_of_nonneg_right hB hε]
  have hF (π : Equiv.Perm (Fin n)) :
      F π = c+coefficientRepresentation (a 1) π+coefficientRepresentation (a 2) π+
        coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [h]
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        coefficientRepresentation (a j) π = (if j=0 then c else 0)+
          (if j=1 then coefficientRepresentation (a 1) π else 0)+
          (if j=2 then coefficientRepresentation (a 2) π else 0)+
          (if j=k then coefficientRepresentation (a k) π else 0) := by
      by_cases hj0 : j=0
      · subst j
        simp [hc,show (0 : ℕ) ≠ k by omega]
      · by_cases hj1 : j=1
        · subst j
          simp [show (1 : ℕ) ≠ k by omega]
        · by_cases hj2 : j=2
          · subst j
            simp [show (2 : ℕ) ≠ k by omega]
          · by_cases hjk : j=k
            · subst j
              simp [show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega]
            · rw [hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
              simp [coefficientRepresentation_zero,hj0,hj1,hj2,hjk]
    rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp [hkd,show 1 < d+1 by omega,show 2 < d+1 by omega]
  have hlinear (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 1)) P Q ≤ B*ε := by
    have h := original_linear_layer_prefix_le (by omega : 1 ≤ d) hfour hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(7+4*d) ≤ B := by
      dsimp [B]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hquadratic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 2)) P Q ≤ B*ε :=
    original_quadratic_layer_prefix_le hd hn hu F a hrep hpr P Q
  have henergy (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^(23+4*d)*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu hdn hpr P Q
    have h1 := hlinear u hu P Q
    have h2 := hquadratic u hu P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall h1 h2 ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2 ≤
          4*F (prefixExtendPermutation P Q ρ)^2+4*c^2+
            4*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2+
              4*coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2 := by
      let π := prefixExtendPermutation P Q ρ
      change coefficientRepresentation (a k) π^2 ≤ _
      rw [hF]
      nlinarith [sq_nonneg (2*c+coefficientRepresentation (a 1) π+coefficientRepresentation (a 2) π+coefficientRepresentation (a k) π),
        sq_nonneg (c+2*coefficientRepresentation (a 1) π+coefficientRepresentation (a 2) π+coefficientRepresentation (a k) π),
        sq_nonneg (c+coefficientRepresentation (a 1) π+2*coefficientRepresentation (a 2) π+coefficientRepresentation (a k) π),
        sq_nonneg (c-coefficientRepresentation (a 1) π),sq_nonneg (c-coefficientRepresentation (a 2) π),
        sq_nonneg (coefficientRepresentation (a 1) π-coefficientRepresentation (a 2) π)]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _/M ≤ (4*(∑ ρ, F (prefixExtendPermutation P Q ρ)^2)+4*(M*c^2)+
      4*(∑ ρ, coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2)+
        4*(∑ ρ, coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2))/M at hdiv
    have hform (x y z : ℝ) : (4*x+4*(M*c^2)+4*y+4*z)/M =
        4*(x/M)+4*c^2+4*(y/M)+4*(z/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at h1 h2 hsmall ⊢
    have hp : (2 : ℝ)^(23+4*d) = 16*B := by dsimp [B]; ring
    rw [hp]
    linarith only [hdiv,h1,h2,hsmall,hc2,hbase]
  have hall (j : ℕ) (hj : 2 ≤ j) (hjd : j ≤ d) (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a j)) P Q ≤ (2 : ℝ)^(23+4*d)*ε := by
    by_cases hj2 : j=2
    · subst j
      have h := hquadratic u hu P Q
      have hp : B ≤ (2 : ℝ)^(23+4*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact h.trans (mul_le_mul_of_nonneg_right hp hε)
    · by_cases hjk : j=k
      · subst j
        exact henergy u hu P Q
      · rw [hsupport j (by omega) hjd hjk,coefficientRepresentation_zero]
        simp only [permCondSq,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_div]
        positivity
  have hfacall : ∀ j : ℕ, j.factorial^2 ≤ 2^(j^2) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.factorial_succ,mul_pow]
      calc
        _ ≤ (2^j)^2*2^(j^2) := Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self 2) ih
        _ = 2^(2*j+j^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hscalar : (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(23+4*d) ≤ (2 : ℝ)^(4*d^2) := by
    have hnat : 8*(d+1)*d.factorial^2*2^(23+4*d) ≤ 2^(4*d^2) := by
      calc
        _ ≤ 8*2^d*2^(d^2)*2^(23+4*d) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (hfacall d))
        _ = 2^(26+5*d+d^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.mul_le_mul_left d hd])
    exact_mod_cast hnat
  have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
      (if h : s ≤ j then permAnalyticInfluenceLayer h (a j) R V else 0) ≤
        8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(23+4*d)*ε := by
    have hjd : j ≤ d := by have := mem_range.mp hj; omega
    by_cases hsj : s ≤ j
    · rw [dite_eq_left hsj]
      have hnj : 2^(19*j) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hjd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsj (by omega : 1 ≤ j)
        hnj (a j) (hrep.1 j) R V
      have hsum : (∑ σ : Equiv.Perm (Fin j), permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ)) ≤
          (Nat.factorial j : ℝ)*((2 : ℝ)^(23+4*d)*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin j)))) =>
          hall j (by omega) hjd (u σ) ((hu σ).trans hsd) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial j : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hjd
      calc
        _ ≤ 8*(Nat.factorial j : ℝ)*∑ σ : Equiv.Perm (Fin j),
            permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial j : ℝ)*((Nat.factorial j : ℝ)*((2 : ℝ)^(23+4*d)*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 8*(Nat.factorial j : ℝ)^2*(2 : ℝ)^(23+4*d)*ε := by ring
        _ ≤ _ := by gcongr
    · rw [dite_eq_right hsj]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ j ∈ range (d+1), 8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(23+4*d)*ε := sum_le_sum hterm
    _ = (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(23+4*d)*ε := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hε

end
end Slice.SymmetricGroup
