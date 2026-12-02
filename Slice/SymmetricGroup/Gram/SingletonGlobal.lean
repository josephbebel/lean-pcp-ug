import Slice.SymmetricGroup.Gram.PrefixEnergy
import Slice.SymmetricGroup.Gram.ConditionalEnergy
/-!
# Analytic globalness at every singleton prefix

For an `ε`-pseudo-random function `F` of degree `d` on `S_n` with layered normalized
representation `a`, the joint singleton bound `singleton_layer_secondMoments_le` and Pythagoras on
all of `S_n` bound the conditional second moment of each layer at prefixes of length at most one
by `18ε`. The inversion `exists_coefficient_prefix_energy_le` turns this into a layer influence of
at most `144 (k!)² ε`; summing over the degrees `k ≤ d` gives
`permAnalyticInfluence d a R V ≤ 144 (d+1) (d!)² ε ≤ 2^(4d²) ε` for singleton prefixes
(`permAnalyticInfluence_singleton_le`). This is the case `|R| = 1` of the comparison between
pseudo-randomness and analytic globalness.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

/-- If `d ≥ 3`, `n > 2^(19d)` and `F` is `ε`-pseudo-random with layered normalized representation
`a` of degree `d`, then `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` for every pair of singleton
prefixes `(R, V)`. -/
theorem permAnalyticInfluence_singleton_le {d n : ℕ} (hd : 3 ≤ d)
    (hn : 2^(19*d) < n) (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n) (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 1 n) :
    permAnalyticInfluence d a R V ≤ (2 : ℝ)^(4*d^2)*ε := by
  classical
  have hdexp : d < 2^d := Nat.lt_two_pow_self
  have hdn : d ≤ n := by
    have hpow : 2^d ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ hdexp.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), F π^2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hmean : E ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
    simpa [E,permCondSq] using h
  have hε : 0 ≤ ε := (by dsimp [E]; positivity : 0 ≤ E).trans hmean
  have henergy (k : ℕ) (hkd : k ≤ d) (u : ℕ) (hu : u ≤ 1) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ 18*ε := by
    by_cases hu0 : u=0
    · subst u
      have hlayer := div_le_div_of_nonneg_right (layer_secondMoment_le hkd F a hrep)
        (by positivity : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)))
      have hglobal : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 18*ε := by
        change _ ≤ E at hlayer
        linarith only [hlayer,hmean,hε]
      simpa [permCondSq] using hglobal
    · have hu1 : u=1 := by omega
      subst u
      have hjoint := singleton_layer_secondMoments_le hfour F a hrep P Q
      have hsingle :
          (∑ ρ : Equiv.Perm (Fin (n-1)),
            coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2) /
              (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) ≤
          ∑ j ∈ range (d+1),
            (∑ ρ : Equiv.Perm (Fin (n-1)),
              coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
                (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) :=
        single_le_sum (f := fun j : ℕ =>
          (∑ ρ : Equiv.Perm (Fin (n-1)),
            coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
              (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ))
          (fun j hj => by positivity) (mem_range.mpr (by omega))
      have hsmall := permCondSq_le_of_pseudoRandomPerm (by omega : 1 ≤ d) hdn hpr P Q
      rw [permCondSq_eq_prefix_complement_mean]
      change _ ≤ 2*permCondSq F P Q+16*E at hjoint
      linarith only [hsingle,hjoint,hsmall,hmean]
  have hterm (k : ℕ) (hk : k ∈ range (d+1)) :
      (if h : 1 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        144*(Nat.factorial d : ℝ)^2*ε := by
    have hkd : k ≤ d := by have h := mem_range.mp hk; omega
    by_cases hkpos : 1 ≤ k
    · rw [dite_eq_left hkpos]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hus,P,Q,hsize,hbound⟩ :=
        exists_coefficient_prefix_energy_le hkpos hkpos hnk (a k) (hrep.1 k) R V
      have hsum :
          (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
            (Nat.factorial k : ℝ)*(18*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hkd (u σ) (hus σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hkd
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*
            ∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*(18*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 144*(Nat.factorial k : ℝ)^2*ε := by ring
        _ ≤ _ := by gcongr
    · rw [dite_eq_right hkpos]
      positivity
  have hfact : d.factorial ≤ 2^(d*d) := by
    calc
      d.factorial ≤ d^d := Nat.factorial_le_pow d
      _ ≤ (2^d)^d := Nat.pow_le_pow_left hdexp.le d
      _ = _ := by rw [← pow_mul]
  have hscalar : 144*(d+1)*d.factorial^2 ≤ 2^(4*d^2) := by
    calc
      _ ≤ 2^8*2^d*(2^(d*d))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 144≤2^8) hdexp) (Nat.pow_le_pow_left hfact 2)
      _ = 2^(8+d+2*d*d) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hscalarR : (144 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2 ≤ (2 : ℝ)^(4*d^2) := by
    exact_mod_cast hscalar
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range (d+1), 144*(Nat.factorial d : ℝ)^2*ε := sum_le_sum hterm
    _ = (144 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*ε := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalarR hε

end
end Slice.SymmetricGroup
