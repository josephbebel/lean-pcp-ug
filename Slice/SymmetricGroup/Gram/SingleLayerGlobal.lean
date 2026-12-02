import Slice.SymmetricGroup.Gram.PrefixEnergy
import Slice.SymmetricGroup.OrthogonalLayers

/-!
# Analytic globalness when only one positive degree is present

Suppose the layered normalized representation of an `ε`-pseudo-random `F` has, apart from the
constant layer `c`, a single nonzero layer `H_k`, so `F = c + H_k`. Pythagoras on all of `S_n`
bounds `c²`, and the conditional second moments of `H_k` at every prefix pair of length at most
`d` are then at most `4ε`. The inversion `exists_coefficient_prefix_energy_le`, which bounds a
layer influence by conditional second moments, gives an analytic influence of at most
`32 (k!)² ε ≤ 2^(4d²) ε` at every nonempty prefix.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

/-- If `d ≥ 3`, `n > 2^(19d)`, `1 ≤ s ≤ d`, and the layered normalized representation `a` of the
`ε`-pseudo-random function `F` vanishes in every positive degree other than `k` (the constant
layer may be nonzero), then `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` for every prefix pair
`(R, V)` of length `s`. -/
theorem permAnalyticInfluence_singlePositiveLayer_le {d k n s : ℕ}
    (hd : 3 ≤ d) (hn : 2^(19*d) < n) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hs : 1 ≤ s) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hsupport : ∀ j, 1 ≤ j → j ≤ d → j ≠ k → a j = 0)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluence d a R V ≤ (2 : ℝ)^(4*d^2)*ε := by
  classical
  have hdn : d ≤ n := by
    have h := Nat.lt_two_pow_self (n := d)
    have hpow : 2^d ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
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
  have hF (π : Equiv.Perm (Fin n)) : F π = c+coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [h]
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        coefficientRepresentation (a j) π =
          (if j=0 then c else 0)+(if j=k then coefficientRepresentation (a k) π else 0) := by
      by_cases hj0 : j=0
      · subst j
        simp [hc,show (0 : ℕ) ≠ k by omega]
      · by_cases hjk : j=k
        · subst j
          simp [show k ≠ 0 by omega]
        · rw [hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
          simp [coefficientRepresentation_zero,hj0,hjk]
    rw [sum_congr rfl hterm,sum_add_distrib]
    simp [hkd]
  have henergy (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ 4*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu hdn hpr P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2 ≤
          2*F (prefixExtendPermutation P Q ρ)^2+2*c^2 := by
      rw [hF]
      nlinarith [sq_nonneg (coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)+2*c)]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _ ≤ _/M at hdiv
    have hform :
        (2*(∑ ρ : Equiv.Perm (Fin (n-u)), F (prefixExtendPermutation P Q ρ)^2)+2*(M*c^2))/M =
          2*((∑ ρ : Equiv.Perm (Fin (n-u)), F (prefixExtendPermutation P Q ρ)^2)/M)+2*c^2 := by
      field_simp
    rw [hform] at hdiv
    change _/M ≤ 4*ε
    change _/M ≤ ε at hsmall
    linarith only [hdiv,hsmall,hc2]
  have hscalar : (32 : ℝ)*(Nat.factorial d : ℝ)^2 ≤ (2 : ℝ)^(4*d^2) := by
    have hfac : d.factorial ≤ 2^(d*d) := by
      calc
        _ ≤ d^d := Nat.factorial_le_pow d
        _ ≤ (2^d)^d := Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
        _ = _ := by rw [← pow_mul]
    have hnat : 32*d.factorial^2 ≤ 2^(4*d^2) := by
      calc
        _ ≤ 2^5*(2^(d*d))^2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hfac 2)
        _ = 2^(5+2*d*d) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast hnat
  have hbound :
      (if h : s ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤ (2 : ℝ)^(4*d^2)*ε := by
    by_cases hsk : s ≤ k
    · rw [dite_eq_left hsk]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hus,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsk hk hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*(4*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy (u σ) ((hus σ).trans hsd) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hkd
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*(4*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 32*(Nat.factorial k : ℝ)^2*ε := by ring
        _ ≤ 32*(Nat.factorial d : ℝ)^2*ε := by gcongr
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
