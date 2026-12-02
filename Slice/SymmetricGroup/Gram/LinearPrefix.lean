import Slice.SymmetricGroup.Gram.SingletonGlobal
import Slice.SymmetricGroup.RestrictionAmplification
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Linear layers at arbitrary prefixes

A degree-one mask function `f` on `Finset (Fin m)` is determined by its slice averages at sizes
`m - 1` and `m`: `f ∅ = m·A_{m-1} f - (m-1)·A_m f` (`linear_mask_interpolation`). Applied to the
mask functions obtained by switching a degree-one function on `S_n` along disjoint tuples, and
combined with Jensen's inequality on each slice, this gives
`permCondSq F S T ≤ 4 m² 2^(2m) ε` at every prefix of size `m` for a degree-one `F` that is
`ε`-pseudorandom at degree one (`permCondSq_linear_amplified`).

Together with the joint singleton energy bound `singleton_layer_secondMoments_le`, this controls the
linear layer of a normalized layered representation at every prefix of size at most `d`
(`original_linear_layer_prefix_le`). As a consequence, the analytic influence is at most
`2^(4d²) ε` at every prefix of size `2 ≤ s ≤ d` when the representation has a constant layer, a
linear layer and a single nonzero layer of degree `k ≥ 2`
(`permAnalyticInfluence_linearPlusLayer_le`). This is one case of the comparison between
pseudorandomness and analytic globalness in `Slice.SymmetricGroup.HigherDegreeBridge`, which is
used there for Theorem 2.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games*.
-/

namespace Slice.SymmetricGroup
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- A mask function of degree at most one on `Finset (Fin m)`, `1 ≤ m`, satisfies
`f ∅ = m · A_{m-1} f - (m-1) · A_m f`, where `A_t` is the average over masks of size `t`. -/
theorem linear_mask_interpolation {m : ℕ} (hm : 1 ≤ m)
    {f : Finset (Fin m) → ℝ} (hf : f ∈ maskDegreeLE m 1) :
    f ∅ = (m : ℝ)*maskSliceAverage m (m-1) f-
      ((m-1 : ℕ) : ℝ)*maskSliceAverage m m f := by
  obtain ⟨P,hP,hval⟩ := maskSliceAverage_eq_polynomial_of_mem hf
  have hnat : P.natDegree ≤ 1 := by
    by_cases hz : P=0
    · simp [hz]
    · have h := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hP
      omega
  rw [← maskSliceAverage_zero f,hval 0 (by omega),hval (m-1) (by omega),hval m le_rfl]
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hnat]
  simp only [eval_add,eval_mul,eval_C,eval_X]
  have hmcast : ((m-1 : ℕ) : ℝ) = (m : ℝ)-1 := by
    rw [Nat.cast_sub hm,Nat.cast_one]
  rw [hmcast]
  ring

/-- A degree-one function `F` on `S_n` that is `ε`-pseudorandom at degree one satisfies
`permCondSq F S T ≤ 4 m² 2^(2m) ε` at every prefix pair `S, T` of size `m`, for `1 ≤ m` and
`2m ≤ n`. The proof writes `F π` through `linear_mask_interpolation` as a combination of two signed
slice averages of a switched mask function, and applies Jensen's inequality to each average. -/
theorem permCondSq_linear_amplified {m n : ℕ} (hm : 1 ≤ m) (hn : 2*m ≤ n)
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ permDegreeLE n 1)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 1 ε F) (S T : OrderedTuple m n) :
    permCondSq F S T ≤ 4*(m : ℝ)^2*(2 : ℝ)^(2*m)*ε := by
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
  have hmean (M : Finset (Fin m)) (hM : m-1 ≤ M.card) :
      (∑ b : C, ∑ π : P, G b π M^2)/N ≤ (2 : ℝ)^(2*m)*ε := by
    have hcond := permCondSq_le_of_pseudoRandomPerm (k := m-M.card)
      (by omega : m-M.card ≤ 1) (by omega : 1 ≤ n) hpr
      (maskRetainedTuple M S) (maskRetainedTuple M T)
    exact mean_switch_sq_le_of_permCondSq hn M S T F hcond
  have hslice (t : ℕ) (ht : t ≤ m) (htlow : m-1 ≤ t) :
      (∑ b : C, ∑ π : P, maskSliceAverage m t (G b π)^2)/N ≤
        (2 : ℝ)^(2*m)*ε := by
    let U := powersetCard t (univ : Finset (Fin m))
    have hc : 0 < (m.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
    calc
      _ ≤ (∑ b : C, ∑ π : P, maskSliceAverage m t (fun M => G b π M^2))/N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact sum_le_sum (fun b hb => sum_le_sum (fun π hπ => maskSliceAverage_sq_le ht (G b π)))
      _ = (∑ M ∈ U, (∑ b : C, ∑ π : P, G b π M^2)/N)/(m.choose t : ℝ) := by
        simp only [maskSliceAverage,div_eq_mul_inv,sum_mul]
        calc
          _ = ∑ b : C, ∑ M ∈ U, ∑ π : P, G b π M^2*(m.choose t : ℝ)⁻¹*N⁻¹ := by
            apply sum_congr rfl
            intro b hb
            exact sum_comm
          _ = ∑ M ∈ U, ∑ b : C, ∑ π : P, G b π M^2*(m.choose t : ℝ)⁻¹*N⁻¹ := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro M hM
            apply sum_congr rfl
            intro b hb
            apply sum_congr rfl
            intro π hπ
            ring
      _ ≤ (∑ M ∈ U, (2 : ℝ)^(2*m)*ε)/(m.choose t : ℝ) := by
        apply div_le_div_of_nonneg_right _ hc.le
        apply sum_le_sum
        intro M hM
        have hcard : M.card=t := (mem_powersetCard.mp hM).2
        exact hmean M (by omega)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,U,card_powersetCard,card_univ,Fintype.card_fin]
        field_simp
  have hpoint (b : C) (π : P) : F π.val^2 ≤
      2*(m : ℝ)^2*(maskSliceAverage m (m-1) (G b π)^2+maskSliceAverage m m (G b π)^2) := by
    have hmem := permDegreeLE_switch_mem_maskDegreeLE hF S.val b.val.val S.property b.val.property
      (by intro i j hij; exact b.property j (mem_image.mpr ⟨i,mem_univ _,hij⟩)) π.val
    have hid := linear_mask_interpolation hm hmem
    change G b π ∅ = _ at hid
    simp only [G,switchProduct_empty,mul_one] at hid
    rw [hid]
    have hm0 : (0 : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by positivity
    have hm1 : ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hmsq : (((m-1 : ℕ) : ℝ))^2 ≤ (m : ℝ)^2 := by nlinarith
    nlinarith [sq_nonneg ((m : ℝ)*maskSliceAverage m (m-1) (G b π)+
      ((m-1 : ℕ) : ℝ)*maskSliceAverage m m (G b π)),
      mul_nonneg (sub_nonneg.mpr hmsq) (sq_nonneg (maskSliceAverage m m (G b π)))]
  have hsource : (∑ b : C, ∑ π : P, F π.val^2)/N = permCondSq F S T := by
    rw [permCondSq_eq_permConstraintFiber_avg]
    simp only [sum_const,nsmul_eq_mul,N]
    dsimp [P]
    field_simp
  have hsum := sum_le_sum (fun b (hb : b ∈ (univ : Finset C)) =>
    sum_le_sum (fun π (hπ : π ∈ (univ : Finset P)) => hpoint b π))
  simp only [mul_add,sum_add_distrib,← mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN.le
  have hprev := hslice (m-1) (by omega) le_rfl
  have hend := hslice m le_rfl (by omega)
  have hform (x y : ℝ) : (2*(m : ℝ)^2*x+2*(m : ℝ)^2*y)/N =
      2*(m : ℝ)^2*(x/N+y/N) := by ring
  rw [hsource,hform] at hdiv
  calc
    _ ≤ 2*(m : ℝ)^2*((2 : ℝ)^(2*m)*ε+(2 : ℝ)^(2*m)*ε) :=
      hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add hprev hend) (by positivity))
    _ = _ := by ring

/-- If `F` is `ε`-pseudorandom at degree `d ≥ 1` with normalized layered representation `a`, and
`4d ≤ n - 1`, then the linear layer satisfies
`permCondSq (coefficientRepresentation (a 1)) R V ≤ 2^(7+4d) ε` at every prefix of size `u ≤ d`. -/
theorem original_linear_layer_prefix_le {d n u : ℕ} (hd : 1 ≤ d)
    (hn : 4*d ≤ n-1) (hu : u ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple u n) :
    permCondSq (coefficientRepresentation (a 1)) R V ≤ (2 : ℝ)^(7+4*d)*ε := by
  classical
  have hdn : d ≤ n := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), F π^2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hmean : E ≤ ε := by
    simpa [E,permCondSq] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by dsimp [E]; positivity : 0 ≤ E).trans hmean
  have hlinear : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    have hjoint := singleton_layer_secondMoments_le hn F a hrep P Q
    have hsingle :
        ((∑ ρ : Equiv.Perm (Fin (n-1)),
          coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2) /
            (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ)) ≤
        ∑ j ∈ range (d+1),
          (∑ ρ : Equiv.Perm (Fin (n-1)),
            coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
              (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) :=
      single_le_sum (f := fun j : ℕ =>
        (∑ ρ : Equiv.Perm (Fin (n-1)),
          coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
            (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ))
        (fun j hj => by positivity) (mem_range.mpr (by omega))
    have hsmall := permCondSq_le_of_pseudoRandomPerm hd hdn hpr P Q
    rw [permCondSq_eq_prefix_complement_mean]
    change _ ≤ 2*permCondSq F P Q+16*E at hjoint
    linarith only [hsingle,hjoint,hsmall,hmean]
  by_cases hu0 : u=0
  · subst u
    have hglobal := div_le_div_of_nonneg_right (layer_secondMoment_le hd F a hrep)
      (by positivity : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)))
    change _ ≤ E at hglobal
    have hp : (1 : ℝ) ≤ 2^(7+4*d) := one_le_pow₀ (by norm_num)
    have hbound : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 1) π^2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ (2 : ℝ)^(7+4*d)*ε := by
      calc
        _ ≤ ε := hglobal.trans hmean
        _ ≤ _ := by nlinarith
    simpa [permCondSq] using hbound
  · have hraw := permCondSq_linear_amplified (by omega : 1 ≤ u) (by omega : 2*u ≤ n)
      (coefficientRepresentation_mem_permDegreeLE (a 1)) hlinear R V
    have hscalar : (72 : ℝ)*(u : ℝ)^2*(2 : ℝ)^(2*u) ≤ (2 : ℝ)^(7+4*d) := by
      have hud : u ≤ 2^d := hu.trans Nat.lt_two_pow_self.le
      have hnat : 72*u^2*2^(2*u) ≤ 2^(7+4*d) := by
        calc
          _ ≤ 2^7*(2^d)^2*2^(2*d) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide : 72 ≤ 2^7) (Nat.pow_le_pow_left hud 2))
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = _ := by ring
      exact_mod_cast hnat
    calc
      _ ≤ 4*(u : ℝ)^2*(2 : ℝ)^(2*u)*(18*ε) := hraw
      _ = (72*(u : ℝ)^2*(2 : ℝ)^(2*u))*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hε

/-- Let `F` be `ε`-pseudorandom at degree `d ≥ 3`, `n > 2^(19d)`, with a normalized layered
representation `a` whose only possibly nonzero layers of degree at least two are of degree
`k`, `2 ≤ k ≤ d`. Then `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` at every prefix pair of size
`2 ≤ s ≤ d`. -/
theorem permAnalyticInfluence_linearPlusLayer_le {d k n s : ℕ}
    (hd : 3 ≤ d) (hn : 2^(19*d) < n) (hk : 2 ≤ k) (hkd : k ≤ d)
    (hs : 2 ≤ s) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hsupport : ∀ j, 2 ≤ j → j ≤ d → j ≠ k → a j = 0)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluence d a R V ≤ (2 : ℝ)^(4*d^2)*ε := by
  classical
  have hdn : d ≤ n := by
    have h := Nat.lt_two_pow_self (n := d)
    have hpow : 2^d ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  let B : ℝ := (2 : ℝ)^(7+4*d)
  have hB : 6 ≤ B := by
    dsimp [B]
    have hp : (2 : ℝ)^3 ≤ 2^(7+4*d) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hp ⊢
    linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π = c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hmean : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using
      permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hmean
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right
      (layer_secondMoment_le (Nat.zero_le d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hmean
  have hF (π : Equiv.Perm (Fin n)) :
      F π = c+coefficientRepresentation (a 1) π+coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [h]
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        coefficientRepresentation (a j) π = (if j=0 then c else 0)+
          (if j=1 then coefficientRepresentation (a 1) π else 0)+
          (if j=k then coefficientRepresentation (a k) π else 0) := by
      by_cases hj0 : j=0
      · subst j
        simp [hc,show (0 : ℕ) ≠ k by omega]
      · by_cases hj1 : j=1
        · subst j
          simp [show (1 : ℕ) ≠ k by omega]
        · by_cases hjk : j=k
          · subst j
            simp [show k ≠ 0 by omega,show k ≠ 1 by omega]
          · rw [hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
            simp [coefficientRepresentation_zero,hj0,hj1,hjk]
    rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib]
    simp [hkd,show d ≠ 0 by omega]
  have henergy (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^(9+4*d)*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu hdn hpr P Q
    have hlinear := original_linear_layer_prefix_le (by omega : 1 ≤ d) hfour hu F a hrep hpr P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall hlinear ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2 ≤
          3*F (prefixExtendPermutation P Q ρ)^2+3*c^2+
            3*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2 := by
      have h := hF (prefixExtendPermutation P Q ρ)
      rw [h]
      nlinarith [sq_nonneg (2*c+coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)+
          coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)),
        sq_nonneg (c+2*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)+
          coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)),
        sq_nonneg (c-coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ))]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _ ≤ _/M at hdiv
    have hform (x y : ℝ) : (3*x+3*(M*c^2)+3*y)/M = 3*(x/M)+3*c^2+3*(y/M) := by
      field_simp
    rw [hform] at hdiv
    change _/M ≤ ε at hsmall
    change _/M ≤ B*ε at hlinear
    have hp : (2 : ℝ)^(9+4*d) = 4*B := by dsimp [B]; ring
    rw [hp]
    change _/M ≤ _
    have hcost : (6 : ℝ)*ε ≤ B*ε := mul_le_mul_of_nonneg_right hB hε
    linarith only [hdiv,hsmall,hlinear,hc2,hcost]
  have hfacall : ∀ j : ℕ, j.factorial^2 ≤ 2^(j^2) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.factorial_succ,mul_pow]
      calc
        _ ≤ (2^j)^2*2^(j^2) := Nat.mul_le_mul
          (Nat.pow_le_pow_left Nat.lt_two_pow_self 2) ih
        _ = 2^(2*j+j^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hscalar : (8 : ℝ)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(9+4*d) ≤ (2 : ℝ)^(4*d^2) := by
    have hnat : 8*d.factorial^2*2^(9+4*d) ≤ 2^(4*d^2) := by
      calc
        _ ≤ 8*2^(d^2)*2^(9+4*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (hfacall d))
        _ = 2^(12+4*d+d^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast hnat
  have hbound :
      (if h : s ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤ (2 : ℝ)^(4*d^2)*ε := by
    by_cases hsk : s ≤ k
    · rw [dite_eq_left hsk]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hus,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsk (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^(9+4*d)*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy (u σ) ((hus σ).trans hsd) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hkd
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^(9+4*d)*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 8*(Nat.factorial k : ℝ)^2*(2 : ℝ)^(9+4*d)*ε := by ring
        _ ≤ 8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(9+4*d)*ε := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hε
    · rw [dite_eq_right hsk]
      positivity
  have hcollapse : permAnalyticInfluence d a R V =
      (if h : s ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) := by
    unfold permAnalyticInfluence
    apply sum_eq_single k
    · intro j hj hjk
      by_cases hsj : s ≤ j
      · rw [dite_eq_left hsj,hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
        simp [permAnalyticInfluenceLayer]
      · rw [dite_eq_right hsj]
    · intro hknot
      exact False.elim (hknot (mem_range.mpr (by omega)))
  rw [hcollapse]
  exact hbound

end
end Slice.SymmetricGroup
