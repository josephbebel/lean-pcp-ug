import Slice.SymmetricGroup.Gram.Quartic.GeneralMeans
import Slice.SymmetricGroup.Gram.Quartic.GeneralPart

/-!
# Quartic layers at arbitrary prefixes in any total degree

Let `F` be `ε`-pseudorandom at degree `d ≥ 6`, `n > 2^(19d)`, with normalized layered representation
`a`. The quartic layer has conditional second moment at most `2^(60+8d) ε` at every prefix of size
at most `d` (`original_quartic_layer_prefix_le`), whatever the higher layers are: its restriction is
controlled through its conditional mean (`normalized_quartic_prefix_mean_general_sq_le`) and its
non-constant part (`exists_quartic_restriction_high_one_part_general_le`), both bounded by the
quartic analytic influences at shorter prefixes (`original_quartic_prefix_energy_le`). Together with
the bounds for the layers of degree at most three, this gives
`permAnalyticInfluence d a R V ≤ 2^(4d²) ε` at every prefix of size `2 ≤ s ≤ d` when the only
nonzero layers of degree at least five are of a single degree `k`
(`permAnalyticInfluence_quarticPlusLayer_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- The weighted quartic prefix contributions fit the common sixth-power bound. -/
lemma quartic_high_part_estimate {s T A S₁ S₂ H₀ H₁ H₂ H₃ : ℝ}
    (hs : 1 ≤ s) (hT : 0 ≤ T) (hA : A ≤ s ^ 6 * T)
    (hS₁ : S₁ ≤ s * (4608 * T)) (hS₂ : S₂ ≤ s ^ 2 * (4608 * T))
    (hH₀ : H₀ ≤ 4608 * T) (hH₁ : H₁ ≤ s * (4608 * T))
    (hH₂ : H₂ ≤ s ^ 2 * (4608 * T)) (hH₃ : H₃ ≤ s ^ 3 * (4608 * T)) :
    6 * (A + 16 * s * S₁ + 2 * s ^ 2 * S₂) +
        4 * (s ^ 6 * H₀ + s ^ 5 * H₁ + s ^ 4 * H₂ + (s ^ 3 / 4) * H₃) ≤
      (2 : ℝ) ^ 20 * s ^ 6 * T := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have h2T := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 2 ≤ 6)) hT
  have h4T := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 4 ≤ 6)) hT
  have h6T : 0 ≤ s ^ 6 * T := mul_nonneg (pow_nonneg hs0 _) hT
  calc
    _ ≤ 6 * (s ^ 6 * T + 16 * s * (s * (4608 * T)) +
            2 * s ^ 2 * (s ^ 2 * (4608 * T))) +
          4 * (s ^ 6 * (4608 * T) + s ^ 5 * (s * (4608 * T)) +
              s ^ 4 * (s ^ 2 * (4608 * T)) + (s ^ 3 / 4) * (s ^ 3 * (4608 * T))) := by
      gcongr
    _ = 59910 * s ^ 6 * T + 442368 * s ^ 2 * T + 55296 * s ^ 4 * T := by ring
    _ ≤ _ := by norm_num; linarith only [h2T, h4T, h6T]

/-- If `F` is `ε`-pseudorandom at degree `d ≥ 6`, `n > 2^(19d)`, with normalized layered
representation `a`, then `permCondSq (coefficientRepresentation (a 4)) R V ≤ 2^(60+8d) ε` at every
prefix pair of size `s ≤ d`. No assumption is made on the layers of degree at least five. -/
theorem original_quartic_layer_prefix_le {d n s : ℕ} (hd : 6 ≤ d)
    (hn : 2^(19*d) < n) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permCondSq (coefficientRepresentation (a 4)) R V ≤ (2 : ℝ)^(60+8*d)*ε := by
  classical
  have hdn : d ≤ n := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 19*d))).trans hn.le
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
  let B : ℝ := (2 : ℝ)^(42+4*d)
  let T : ℝ := B*ε
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [N,permCondSq] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE : E ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 4 ≤ d) F a hrep) hN.le).trans hglobal
  have hEnonneg : 0 ≤ E := by dsimp [E]; positivity
  have hT : 0 ≤ T := by dsimp [T,B]; positivity
  by_cases hs0 : s=0
  · subst s
    have hp : (1 : ℝ) ≤ 2^(60+8*d) := one_le_pow₀ (by norm_num)
    have hh := hE.trans (le_mul_of_one_le_left hε hp)
    simpa [E,N,permCondSq] using hh
  have hs : 1 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hbd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hd8 : (d+1)^8 ≤ 2^(8*d) := by
    convert Nat.pow_le_pow_left hbd 8 using 1; ring
  have hd2 : d^2 ≤ 2^(8*d) :=
    (Nat.pow_le_pow_left (Nat.le_succ d) 2).trans
      ((Nat.pow_le_pow_right (by omega : 1 ≤ d+1) (by decide : 2 ≤ 8)).trans hd8)
  have hd1 : d ≤ 2^(8*d) := by
    calc
      _ ≤ d+1 := by omega
      _ = (d+1)^1 := by ring
      _ ≤ (d+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hd8
  have hp : 1 ≤ 2^(8*d) := one_le_pow₀ (by decide)
  have hdim : 6*(d+1)^8+137438953472*d^2+2*d+1000020 < n := by
    have hx : 6*(d+1)^8+137438953472*d^2+2*d+1000020 ≤ 2^(19*d) := by
      calc
        _ ≤ (6+137438953472+2+1000020)*2^(8*d) := by nlinarith only [hd8,hd2,hd1,hp]
        _ ≤ 2^38*2^(8*d) := Nat.mul_le_mul_right _ (by decide)
        _ = 2^(38+8*d) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hx.trans_lt hn
  have hs8d : (s+1)^8 ≤ (d+1)^8 := Nat.pow_le_pow_left (by omega) 8
  have hs2d : s^2 ≤ d^2 := Nat.pow_le_pow_left hsd 2
  have hscalar : 6*(s+1)^8+4 ≤ n-s := by omega
  have hmfrac : 137438953472*s^2 ≤ n-s := by omega
  have hm : 1000000 ≤ n-s := by omega
  have hbalance : n ≤ 2*(n-s) := by omega
  have hI {j : ℕ} (hj : j ≤ 3) (P Q : OrderedTuple j n) :
      permAnalyticInfluenceLayer (by omega : j ≤ 4) (a 4) P Q ≤ 4608*T :=
    original_quartic_prefix_energy_le (by omega) hn hj F a hrep hpr P Q
  have hheads (j : Fin 4) :
      (∑ H : OrderedTuple j.val s, permAnalyticInfluenceLayer (by have hj := j.isLt; omega : j.val ≤ 4)
        (a 4) ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) ≤ (s : ℝ)^j.val*(4608*T) := by
    have hh := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple j.val s))) =>
      hI (by have hj := j.isLt; omega)
        ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    have hc : (Fintype.card (OrderedTuple j.val s) : ℝ) ≤ (s : ℝ)^j.val := by
      have hc := Fintype.card_le_of_injective (fun H : OrderedTuple j.val s => H.val)
        (fun P Q h => Subtype.ext h)
      simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr hc
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hsingle : (∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ (s : ℝ)*(4608*T) := by
    have hh : (∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
        (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ ∑ i : Fin s, 4608*T :=
      sum_le_sum (fun (i : Fin s) (hi : i ∈ (univ : Finset (Fin s))) =>
        hI (by decide : 1 ≤ 3) (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  have hraw (S C : Fin 4 → Fin n) : rawCoefficient (a 4) S C^2 ≤ (2 : ℝ)^(39+4*d)*ε := by
    by_cases hS : Function.Injective S <;> by_cases hC : Function.Injective C
    · rw [rawCoefficient,dite_eq_left hS,dite_eq_left hC]
      exact original_quartic_coefficient_sq_le_general (by omega) hn F a hrep hpr ⟨S,hS⟩ ⟨C,hC⟩
    · simp only [rawCoefficient,dite_eq_left hS,dite_eq_right hC,zero_pow (by decide : 2 ≠ 0)]; positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]; positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]; positivity
  have hmean := normalized_quartic_prefix_mean_general_sq_le hscalar (a 4) (hrep.1 4) R V
    (by positivity : 0 ≤ (2 : ℝ)^(39+4*d)*ε) hraw
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quartic_restriction_high_one_part_general_le hm hbalance (a 4) (hrep.1 4) R V
  have hfrac : (2 : ℝ)^37*(s : ℝ)^2/((n-s : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (show 0 < n-s by omega))).mpr
    exact_mod_cast hmfrac
  have hs2 : (s : ℝ)^2 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
  have hs3 : (s : ℝ)^3 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
  have hs4 : (s : ℝ)^4 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
  have hs6 : (1 : ℝ) ≤ (s : ℝ)^6 := one_le_pow₀ hs1
  have hB30 : (2 : ℝ)^30 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfactor : (((2 : ℝ)^28*(s : ℝ)^2+
      (2 : ℝ)^37*(s : ℝ)^2/((n-s : ℕ) : ℝ)+6144+(2 : ℝ)^27*(s : ℝ)^3)*E) ≤ (s : ℝ)^6*T := by
    have hc : (2 : ℝ)^28*(s : ℝ)^2+1+6144+(2 : ℝ)^27*(s : ℝ)^3 ≤ (2 : ℝ)^30*(s : ℝ)^6 := by
      norm_num
      linarith only [hs2,hs3,hs6]
    calc
      _ ≤ ((2 : ℝ)^28*(s : ℝ)^2+1+6144+(2 : ℝ)^27*(s : ℝ)^3)*E :=
        mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hEnonneg
      _ ≤ ((2 : ℝ)^30*(s : ℝ)^6)*ε :=
        mul_le_mul hc hE hEnonneg (by positivity)
      _ ≤ (B*(s : ℝ)^6)*ε := by gcongr
      _ = _ := by dsimp [T]; ring
  have h0 := hheads 0
  have h1 := hheads 1
  have h2 := hheads 2
  have h3 := hheads 3
  norm_num at h0 h1 h2 h3
  have hUbound : (∑ π : Equiv.Perm (Fin (n-s)), U π^2)/M ≤ (2 : ℝ)^20*(s : ℝ)^6*T := by
    change _/M ≤ 6*(_+16*(s : ℝ)*_+2*(s : ℝ)^2*_)+
      4*((s : ℝ)^6*_+(s : ℝ)^5*_+(s : ℝ)^4*_+((s : ℝ)^3/4)*_) at hU
    exact hU.trans (quartic_high_part_estimate hs1 hT hfactor hsingle h2 h0 h1 h2 h3)
  let X : Equiv.Perm (Fin (n-s)) → ℝ := fun π => coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
  obtain ⟨g,hg⟩ := exists_coefficientRepresentation_of_mem_permDegreeLE_zero G hG
  let c : ℝ := coefficientRepresentation g (Equiv.refl (Fin (n-s)))
  have hGc (π : Equiv.Perm (Fin (n-s))) : G π=c := by
    rw [hg]
    simp [c,coefficientRepresentation,permMonomial]
  have hmeanX : (∑ π : Equiv.Perm (Fin (n-s)), X π)/M=(∑ π, U π)/M+c := by
    simp only [X,hpoint,hGc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change ((∑ π, U π)+M*c)/M=_
    field_simp
  have hsecondX : (∑ π : Equiv.Perm (Fin (n-s)), X π^2)/M=
      (∑ π, U π^2)/M+2*c*((∑ π, U π)/M)+c^2 := by
    have hsq (x : ℝ) : (x+c)^2=x^2+(2*c)*x+c^2 := by ring
    simp only [X,hpoint,hGc,hsq,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change ((∑ π, U π^2)+2*c*(∑ π, U π)+M*c^2)/M=_
    field_simp
  have hcenter : (∑ π : Equiv.Perm (Fin (n-s)), X π^2)/M ≤
      ((∑ π, X π)/M)^2+(∑ π, U π^2)/M := by
    rw [hsecondX,hmeanX]
    nlinarith only [sq_nonneg ((∑ π : Equiv.Perm (Fin (n-s)), U π)/M)]
  have hsqall : ∀ t : ℕ, 4 ≤ t → t^2 ≤ 2^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [pow_succ (2 : ℕ) j]
      nlinarith only [ih,hj]
  have hs6pow : (s : ℝ)^6 ≤ (2 : ℝ)^(3*d) := by
    have hh := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hsd 2).trans (hsqall d (by omega))) 3
    convert (show ((s : ℝ)^2)^3 ≤ ((2 : ℝ)^d)^3 by exact_mod_cast hh) using 1 <;> ring
  have hs8pow : (s : ℝ)^8 ≤ (2 : ℝ)^(4*d) := by
    have hh := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hsd 2).trans (hsqall d (by omega))) 4
    convert (show ((s : ℝ)^2)^4 ≤ ((2 : ℝ)^d)^4 by exact_mod_cast hh) using 1 <;> ring
  have hUfinal : (∑ π : Equiv.Perm (Fin (n-s)), U π^2)/M ≤ (2 : ℝ)^(62+7*d)*ε := by
    calc
      _ ≤ (2 : ℝ)^20*(s : ℝ)^6*T := hUbound
      _ ≤ (2 : ℝ)^20*(2 : ℝ)^(3*d)*T := by gcongr
      _ = _ := by dsimp [T,B]; ring
  have hmeanfinal : ((∑ π : Equiv.Perm (Fin (n-s)), X π)/M)^2 ≤ (2 : ℝ)^(44+8*d)*ε := by
    change ((∑ π, X π)/M)^2 ≤ _ at hmean
    have hs8 : (1 : ℝ) ≤ (s : ℝ)^8 := one_le_pow₀ hs1
    calc
      _ ≤ 5*((s : ℝ)^8+4)*((2 : ℝ)^(39+4*d)*ε) := hmean
      _ ≤ 25*(s : ℝ)^8*((2 : ℝ)^(39+4*d)*ε) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hs8]) (by positivity)
      _ ≤ (2 : ℝ)^5*(2 : ℝ)^(4*d)*((2 : ℝ)^(39+4*d)*ε) := by gcongr; norm_num
      _ = _ := by ring
  have hUf : (2 : ℝ)^(62+7*d) ≤ (2 : ℝ)^(59+8*d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmf : (2 : ℝ)^(44+8*d) ≤ (2 : ℝ)^(59+8*d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : (2 : ℝ)^(59+8*d)*ε+(2 : ℝ)^(59+8*d)*ε=(2 : ℝ)^(60+8*d)*ε := by ring
  rw [permCondSq_eq_prefix_complement_mean]
  change (∑ π : Equiv.Perm (Fin (n-s)), X π^2)/M ≤ _
  calc
    _ ≤ ((∑ π, X π)/M)^2+(∑ π, U π^2)/M := hcenter
    _ ≤ (2 : ℝ)^(59+8*d)*ε+(2 : ℝ)^(59+8*d)*ε :=
      add_le_add (hmeanfinal.trans (mul_le_mul_of_nonneg_right hmf hε))
        (hUfinal.trans (mul_le_mul_of_nonneg_right hUf hε))
    _ = _ := hsum

/-- Let `F` be `ε`-pseudorandom at degree `d ≥ 6`, `n > 2^(19d)`, with a normalized layered
representation `a` whose only possibly nonzero layers of degree at least five are of degree `k`,
`5 ≤ k ≤ d`. Then `permAnalyticInfluence d a R V ≤ 2^(4d²) ε` at every prefix pair of size
`2 ≤ s ≤ d`. -/
theorem permAnalyticInfluence_quarticPlusLayer_le {d k n s : ℕ}
    (hd : 6 ≤ d) (hn : 2^(19*d) < n) (hk : 5 ≤ k) (hkd : k ≤ d)
    (hs : 2 ≤ s) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hsupport : ∀ j, 5 ≤ j → j ≤ d → j ≠ k → a j = 0)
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
  let B : ℝ := (2 : ℝ)^(60+8*d)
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
      F π = c+coefficientRepresentation (a 1) π+coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+coefficientRepresentation (a 4) π+
        coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [h]
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        coefficientRepresentation (a j) π = (if j=0 then c else 0)+
          (if j=1 then coefficientRepresentation (a 1) π else 0)+
          (if j=2 then coefficientRepresentation (a 2) π else 0)+
          (if j=3 then coefficientRepresentation (a 3) π else 0)+
          (if j=4 then coefficientRepresentation (a 4) π else 0)+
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
          · by_cases hj3 : j=3
            · subst j
              simp [show (3 : ℕ) ≠ k by omega]
            · by_cases hj4 : j=4
              · subst j
                simp [show (4 : ℕ) ≠ k by omega]
              · by_cases hjk : j=k
                · subst j
                  simp [show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega,show k ≠ 4 by omega]
                · rw [hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
                  simp [coefficientRepresentation_zero,hj0,hj1,hj2,hj3,hj4,hjk]
    rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp [hkd,show 1 < d+1 by omega,show 2 < d+1 by omega,show 3 < d+1 by omega,show 4 < d+1 by omega]
  have hlinear (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 1)) P Q ≤ B*ε := by
    have h := original_linear_layer_prefix_le (by omega : 1 ≤ d) hfour hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(7+4*d) ≤ B := by
      dsimp [B]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hquadratic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 2)) P Q ≤ B*ε := by
    have h := original_quadratic_layer_prefix_le (by omega : 4 ≤ d) hn hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(19+4*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hcubic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 3)) P Q ≤ B*ε := by
    have h := original_cubic_layer_prefix_le (by omega : 5 ≤ d) hn hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(34+3*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hquartic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 4)) P Q ≤ B*ε :=
    original_quartic_layer_prefix_le hd hn hu F a hrep hpr P Q
  have henergy (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^(66+8*d)*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu hdn hpr P Q
    have h1 := hlinear u hu P Q
    have h2 := hquadratic u hu P Q
    have h3 := hcubic u hu P Q
    have h4 := hquartic u hu P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall h1 h2 h3 h4 ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2 ≤
          6*F (prefixExtendPermutation P Q ρ)^2+6*c^2+
            6*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2+
              6*coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2+
                6*coefficientRepresentation (a 3) (prefixExtendPermutation P Q ρ)^2+
                  6*coefficientRepresentation (a 4) (prefixExtendPermutation P Q ρ)^2 := by
      let π := prefixExtendPermutation P Q ρ
      have heq : coefficientRepresentation (a k) π = F π-c-coefficientRepresentation (a 1) π-
          coefficientRepresentation (a 2) π-coefficientRepresentation (a 3) π-coefficientRepresentation (a 4) π := by linarith only [hF π]
      change coefficientRepresentation (a k) π^2 ≤ _
      rw [heq]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6)))
        (f := ![F π,-c,-coefficientRepresentation (a 1) π,-coefficientRepresentation (a 2) π,-coefficientRepresentation (a 3) π,-coefficientRepresentation (a 4) π])
      norm_num [Fin.sum_univ_succ] at hcs
      nlinarith only [hcs]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _/M ≤ (6*(∑ ρ, F (prefixExtendPermutation P Q ρ)^2)+6*(M*c^2)+
      6*(∑ ρ, coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2)+
        6*(∑ ρ, coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2)+
          6*(∑ ρ, coefficientRepresentation (a 3) (prefixExtendPermutation P Q ρ)^2)+
            6*(∑ ρ, coefficientRepresentation (a 4) (prefixExtendPermutation P Q ρ)^2))/M at hdiv
    have hform (x y z w t : ℝ) : (6*x+6*(M*c^2)+6*y+6*z+6*w+6*t)/M =
        6*(x/M)+6*c^2+6*(y/M)+6*(z/M)+6*(w/M)+6*(t/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at h1 h2 h3 h4 hsmall ⊢
    have hp : (2 : ℝ)^(66+8*d) = 64*B := by dsimp [B]; ring
    rw [hp]
    have hBε : 0 ≤ B*ε := by positivity
    linarith only [hdiv,h1,h2,h3,h4,hsmall,hc2,hbase,hBε]
  have hall (j : ℕ) (hj : 2 ≤ j) (hjd : j ≤ d) (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a j)) P Q ≤ (2 : ℝ)^(66+8*d)*ε := by
    by_cases hj2 : j=2
    · subst j
      have h := hquadratic u hu P Q
      have hp : B ≤ (2 : ℝ)^(66+8*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact h.trans (mul_le_mul_of_nonneg_right hp hε)
    · by_cases hj3 : j=3
      · subst j
        have h := hcubic u hu P Q
        have hp : B ≤ (2 : ℝ)^(66+8*d) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact h.trans (mul_le_mul_of_nonneg_right hp hε)
      · by_cases hj4 : j=4
        · subst j
          have h := hquartic u hu P Q
          have hp : B ≤ (2 : ℝ)^(66+8*d) := pow_le_pow_right₀ (by norm_num) (by omega)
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
  have hscalar : (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(66+8*d) ≤ (2 : ℝ)^(4*d^2) := by
    have hnat : 8*(d+1)*d.factorial^2*2^(66+8*d) ≤ 2^(4*d^2) := by
      by_cases hd6 : d=6
      · subst d
        norm_num
      · have hd7 : 7 ≤ d := by omega
        calc
          _ ≤ 8*2^d*2^(d^2)*2^(66+8*d) := Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (hfacall d))
          _ = 2^(69+9*d+d^2) := by ring
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith only [Nat.mul_le_mul_left d hd7,hd7])
    exact_mod_cast hnat
  have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
      (if h : s ≤ j then permAnalyticInfluenceLayer h (a j) R V else 0) ≤
        8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(66+8*d)*ε := by
    have hjd : j ≤ d := by have := mem_range.mp hj; omega
    by_cases hsj : s ≤ j
    · rw [dite_eq_left hsj]
      have hnj : 2^(19*j) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hjd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsj (by omega : 1 ≤ j)
        hnj (a j) (hrep.1 j) R V
      have hsum : (∑ σ : Equiv.Perm (Fin j), permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ)) ≤
          (Nat.factorial j : ℝ)*((2 : ℝ)^(66+8*d)*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin j)))) =>
          hall j (by omega) hjd (u σ) ((hu σ).trans hsd) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial j : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hjd
      calc
        _ ≤ 8*(Nat.factorial j : ℝ)*∑ σ : Equiv.Perm (Fin j),
            permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial j : ℝ)*((Nat.factorial j : ℝ)*((2 : ℝ)^(66+8*d)*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 8*(Nat.factorial j : ℝ)^2*(2 : ℝ)^(66+8*d)*ε := by ring
        _ ≤ _ := by gcongr
    · rw [dite_eq_right hsj]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ j ∈ range (d+1), 8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(66+8*d)*ε := sum_le_sum hterm
    _ = (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(66+8*d)*ε := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hε

end
end Slice.SymmetricGroup
