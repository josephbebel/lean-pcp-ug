import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.Average.ZeroOneValued

/-!
# Parseval identities for tuple Fourier levels

This file proves the rank-level Parseval decomposition of Section 2.4 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), from finite
Fourier inversion and orthogonality of distinct rank levels. It also proves the spectral
decomposition `E[F · H F] = ∑_i 2^{-i} ‖F^{=i}‖²` of the `H`-walk quadratic form and the
resulting bound when the low levels carry little mass.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/--
If `0 ≤ a ≤ 1` and `a ≤ eps`, then `a ≤ sqrt (sqrt eps)`. This is the scalar step used in the
level-zero case of Theorem 2.13 of TR18-006.
-/
theorem le_sqrt_sqrt_of_nonneg_le_one_le {a eps : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (heps : 0 ≤ eps) (haeps : a ≤ eps) :
    a ≤ Real.sqrt (Real.sqrt eps) := by
  have ha4_le_eps : a ^ 4 ≤ eps := by
    have ha3_nonneg : 0 ≤ a ^ 3 := by positivity
    have h41' := mul_le_mul_of_nonneg_left ha1 ha3_nonneg
    have h41 : a ^ 4 ≤ a ^ 3 := by
      nlinarith [h41']
    have ha2_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
    have h3eps' := mul_le_mul_of_nonneg_left haeps ha2_nonneg
    have h3eps : a ^ 3 ≤ a ^ 2 * eps := by
      nlinarith [h3eps']
    have hsq_eps_le_eps : a ^ 2 * eps ≤ eps := by
      have ha2_le_one : a ^ 2 ≤ 1 := by
        nlinarith
      have h := mul_le_mul_of_nonneg_right ha2_le_one heps
      simpa using h
    exact h41.trans (h3eps.trans hsq_eps_le_eps)
  have ha2_le_sqrt : a ^ 2 ≤ Real.sqrt eps := by
    have hsq : (a ^ 2) ^ 2 ≤ (Real.sqrt eps) ^ 2 := by
      calc
        (a ^ 2) ^ 2 = a ^ 4 := by ring
        _ ≤ eps := ha4_le_eps
        _ = (Real.sqrt eps) ^ 2 := (Real.sq_sqrt heps).symm
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg eps)
  have hsq_root : a ^ 2 ≤ (Real.sqrt (Real.sqrt eps)) ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg eps)]
    exact ha2_le_sqrt
  exact le_of_sq_le_sq hsq_root (Real.sqrt_nonneg (Real.sqrt eps))

/-- The zeroth Fourier level has squared norm equal to the square of the average. -/
theorem avg_fourierLevel_zero_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F 0 x) ^ 2) = (Probability.avg F) ^ 2 := by
  calc
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F 0 x) ^ 2)
        = Probability.avg (fun _x : HVertex ι V => (Probability.avg F) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [fourierLevel_zero_apply]
    _ = (Probability.avg F) ^ 2 := by
          rw [Probability.avg_const]

/-- The inverse powers `2^{-i}` are at most one. -/
theorem inv_two_pow_le_one (i : ℕ) : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (a := (2 : ℝ)) (n := i) (by norm_num))

/-- The inverse powers `2^{-i}` are monotone decreasing in `i`. -/
theorem inv_two_pow_le_inv_two_pow_of_le {i j : ℕ} (hij : j ≤ i) :
    ((2 : ℝ) ^ i)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
  exact inv_pow_le_inv_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) hij

/--
A finite diagonal extraction for sums over pairs.  If `freq` is injective, then
the equality test in the pair sum keeps exactly the diagonal terms.
-/
theorem sum_prod_mul_if_eq_of_injective {σ α : Type*}
    [Fintype σ] [DecidableEq α] (coeff : σ → ℝ) (freq : σ → α)
    (hfreq : Function.Injective freq) :
    (∑ p : σ × σ, coeff p.1 * coeff p.2 *
        (if freq p.1 = freq p.2 then 1 else 0)) =
      ∑ s : σ, coeff s ^ 2 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left rfl]
    ring
  · intro t _ hts
    have hne : freq s ≠ freq t := by
      intro hst
      exact hts (hfreq hst).symm
    rw [ite_eq_right hne]
    ring
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

/-- Full coefficient Parseval identity for tuple Fourier coefficients. -/
theorem sum_fourierCoeff_sq_eq_avg_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    (∑ T : ι → V, (fourierCoeff B F T) ^ 2) =
      Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
  classical
  let coeff : (ι → V) → ℝ := fun T => fourierCoeff B F T
  have hinv := hCharacterCombination_fourierCoeff_eq B hB F
  calc
    (∑ T : ι → V, (fourierCoeff B F T) ^ 2)
        = ∑ p : (ι → V) × (ι → V),
            coeff p.1 * coeff p.2 * (if p.1 = p.2 then 1 else 0) := by
          exact (sum_prod_mul_if_eq_of_injective coeff (fun T : ι → V => T)
            (fun _ _ h => h)).symm
    _ = Probability.avg (fun x : HVertex ι V =>
          hCharacterCombination B coeff (fun T : ι → V => T) x *
            hCharacterCombination B coeff (fun T : ι → V => T) x) := by
          rw [avg_hCharacterCombination_mul B hB coeff coeff
            (fun T : ι → V => T) (fun T : ι → V => T)]
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
          rw [hinv]
          apply Probability.avg_eq_of_const
          intro x
          ring

/-- Full coefficient Parseval identity for the inner product of two functions. -/
theorem sum_fourierCoeff_mul_eq_avg_mul
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F G : HVertex ι V → ℝ) :
    (∑ T : ι → V, fourierCoeff B F T * fourierCoeff B G T) =
      Probability.avg (fun x : HVertex ι V => F x * G x) := by
  classical
  let coeffF : (ι → V) → ℝ := fun T => fourierCoeff B F T
  let coeffG : (ι → V) → ℝ := fun T => fourierCoeff B G T
  have hinvF := hCharacterCombination_fourierCoeff_eq B hB F
  have hinvG := hCharacterCombination_fourierCoeff_eq B hB G
  have hdiag :
      (∑ T : ι → V, coeffF T * coeffG T) =
        ∑ p : (ι → V) × (ι → V),
          coeffF p.1 * coeffG p.2 * (if p.1 = p.2 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    symm
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_eq_single S]
    · rw [ite_eq_left rfl]
      ring
    · intro U _ hUS
      rw [ite_eq_right (Ne.symm hUS)]
      ring
    · intro hnot_mem
      exact False.elim (hnot_mem (Finset.mem_univ S))
  calc
    (∑ T : ι → V, fourierCoeff B F T * fourierCoeff B G T)
        = ∑ p : (ι → V) × (ι → V),
            coeffF p.1 * coeffG p.2 * (if p.1 = p.2 then 1 else 0) := by
          exact hdiag
    _ = Probability.avg (fun x : HVertex ι V =>
          hCharacterCombination B coeffF (fun T : ι → V => T) x *
            hCharacterCombination B coeffG (fun T : ι → V => T) x) := by
          rw [avg_hCharacterCombination_mul B hB coeffF coeffG
            (fun T : ι → V => T) (fun T : ι → V => T)]
    _ = Probability.avg (fun x : HVertex ι V => F x * G x) := by
          rw [hinvF, hinvG]

/--
Finite weighted-sum estimate from Section 2.4 of TR18-006. If the masses `w i` are nonnegative
with total `δ`, and each mass of level `i ≤ r` is at most `ζ * δ`, then
`∑_i 2^{-i} w i ≤ (r + 1) ζ δ + 2^{-(r+1)} δ`.
-/
theorem weighted_sum_inv_two_pow_le_of_lowLevels
    {n r : ℕ} (hr : r < n) {ζ δ : ℝ} (w : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hδ : ∑ i : Fin n, w i = δ)
    (hlow : ∀ i : Fin n, i.1 ≤ r → w i ≤ ζ * δ) :
    ∑ i : Fin n, ((2 : ℝ) ^ i.1)⁻¹ * w i ≤
      (r + 1 : ℝ) * (ζ * δ) + ((2 : ℝ) ^ (r + 1))⁻¹ * δ := by
  classical
  let low : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 ≤ r)
  let high : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ i.1 ≤ r)
  have hlow_card : low.card = r + 1 := by
    have hlow_eq : low = Finset.Iic (⟨r, hr⟩ : Fin n) := by
      ext i
      simp [low, Fin.le_iff_val_le_val]
    rw [hlow_eq]
    simp
  have hlow_sum :
      (∑ i ∈ low, ((2 : ℝ) ^ i.1)⁻¹ * w i) ≤ (r + 1 : ℝ) * (ζ * δ) := by
    calc
      (∑ i ∈ low, ((2 : ℝ) ^ i.1)⁻¹ * w i)
          ≤ ∑ i ∈ low, ζ * δ := by
            apply Finset.sum_le_sum
            intro i hi
            have hi_low : i.1 ≤ r := by
              exact (Finset.mem_filter.mp hi).2
            have heigen : ((2 : ℝ) ^ i.1)⁻¹ * w i ≤ w i := by
              have heigen_le : ((2 : ℝ) ^ i.1)⁻¹ ≤ 1 := inv_two_pow_le_one i.1
              calc
                ((2 : ℝ) ^ i.1)⁻¹ * w i ≤ 1 * w i :=
                  mul_le_mul_of_nonneg_right heigen_le (hw_nonneg i)
                _ = w i := by ring
            exact heigen.trans (hlow i hi_low)
      _ = (low.card : ℝ) * (ζ * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (r + 1 : ℝ) * (ζ * δ) := by
            rw [hlow_card]
            norm_num
  have hhigh_sum :
      (∑ i ∈ high, ((2 : ℝ) ^ i.1)⁻¹ * w i) ≤
        ((2 : ℝ) ^ (r + 1))⁻¹ * δ := by
    let tailEigen : ℝ := ((2 : ℝ) ^ (r + 1))⁻¹
    have hpoint :
        ∀ i ∈ high, ((2 : ℝ) ^ i.1)⁻¹ * w i ≤ tailEigen * w i := by
      intro i hi
      have hi_high : ¬ i.1 ≤ r := (Finset.mem_filter.mp hi).2
      have hri : r + 1 ≤ i.1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hi_high)
      have heigen : ((2 : ℝ) ^ i.1)⁻¹ ≤ tailEigen :=
        inv_two_pow_le_inv_two_pow_of_le hri
      exact mul_le_mul_of_nonneg_right heigen (hw_nonneg i)
    have htail_le : (∑ i ∈ high, w i) ≤ δ := by
      rw [← hδ]
      exact Finset.sum_le_univ_sum_of_nonneg (s := high) (f := w) (fun i => hw_nonneg i)
    have htailEigen_nonneg : 0 ≤ tailEigen := by
      dsimp [tailEigen]
      positivity
    calc
      (∑ i ∈ high, ((2 : ℝ) ^ i.1)⁻¹ * w i)
          ≤ ∑ i ∈ high, tailEigen * w i := by
            apply Finset.sum_le_sum
            intro i hi
            exact hpoint i hi
      _ = tailEigen * ∑ i ∈ high, w i := by
            rw [Finset.mul_sum]
      _ ≤ tailEigen * δ := mul_le_mul_of_nonneg_left htail_le htailEigen_nonneg
  calc
    (∑ i : Fin n, ((2 : ℝ) ^ i.1)⁻¹ * w i)
        = (∑ i ∈ low, ((2 : ℝ) ^ i.1)⁻¹ * w i) +
            ∑ i ∈ high, ((2 : ℝ) ^ i.1)⁻¹ * w i := by
          dsimp [low, high]
          rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ (r + 1 : ℝ) * (ζ * δ) + ((2 : ℝ) ^ (r + 1))⁻¹ * δ :=
          add_le_add hlow_sum hhigh_sum

/--
Parseval for the finite rank-level decomposition:
the squared norm of a function is the sum of the squared norms of its Fourier
rank components.
-/
theorem parseval_fourierLevel
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F x ^ 2) =
      ∑ i : Fin (Fintype.card ι + 1),
        Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
  classical
  let level : Fin (Fintype.card ι + 1) → HVertex ι V → ℝ := fun i =>
    fourierLevel B F i.1
  have hdecomp := congr_fun (sum_fourierLevel_eq B hB F)
  calc
    Probability.avg (fun x : HVertex ι V => F x ^ 2)
        = Probability.avg (fun x : HVertex ι V =>
            (∑ i : Fin (Fintype.card ι + 1), level i x) *
              (∑ j : Fin (Fintype.card ι + 1), level j x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hdecomp x]
          ring
    _ = Probability.avg (fun x : HVertex ι V =>
          ∑ i : Fin (Fintype.card ι + 1), ∑ j : Fin (Fintype.card ι + 1),
            level i x * level j x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i : Fin (Fintype.card ι + 1),
          ∑ j : Fin (Fintype.card ι + 1),
            Probability.avg (fun x : HVertex ι V => level i x * level j x) := by
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Probability.avg_sum_comm]
    _ = ∑ i : Fin (Fintype.card ι + 1),
          Probability.avg (fun x : HVertex ι V => level i x * level i x) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            have hij : i.1 ≠ j.1 := by
              intro hval
              apply hji
              ext
              exact hval.symm
            exact avg_fourierLevel_mul_fourierLevel_eq_zero_of_ne B hB F F hij
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
    _ = ∑ i : Fin (Fintype.card ι + 1),
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Probability.avg_eq_of_const
          intro x
          dsimp [level]
          ring

/--
Coefficient-square Parseval identity for one Fourier rank level.  This is the
restricted square-sum identity used before applying the pseudorandomness bounds
in TR18-006 Lemma 3.19.
-/
theorem avg_fourierLevel_sq_eq_sum_fourierCoeff_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : ℕ) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i x) ^ 2) =
      ∑ T : {T : ι → V // frequencyRank T = i}, (fourierCoeff B F T.1) ^ 2 := by
  classical
  let coeff : {T : ι → V // frequencyRank T = i} → ℝ := fun T =>
    fourierCoeff B F T.1
  let freq : {T : ι → V // frequencyRank T = i} → ι → V := fun T => T.1
  calc
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i x) ^ 2)
        = Probability.avg (fun x : HVertex ι V =>
            fourierLevel B F i x * fourierLevel B F i x) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = ∑ p : {T : ι → V // frequencyRank T = i} ×
          {T : ι → V // frequencyRank T = i},
          coeff p.1 * coeff p.2 * (if freq p.1 = freq p.2 then 1 else 0) := by
          change Probability.avg (fun x : HVertex ι V =>
              hCharacterCombination B coeff freq x * hCharacterCombination B coeff freq x) =
            ∑ p : {T : ι → V // frequencyRank T = i} ×
              {T : ι → V // frequencyRank T = i},
              coeff p.1 * coeff p.2 * (if freq p.1 = freq p.2 then 1 else 0)
          rw [avg_hCharacterCombination_mul B hB coeff coeff freq freq]
    _ = ∑ T : {T : ι → V // frequencyRank T = i}, coeff T ^ 2 :=
          sum_prod_mul_if_eq_of_injective coeff freq (fun S T hST => Subtype.ext hST)
    _ = ∑ T : {T : ι → V // frequencyRank T = i}, (fourierCoeff B F T.1) ^ 2 := by
          rfl

/--
Spectral decomposition of the `H` walk quadratic form.  Each Fourier rank level
contributes its squared norm weighted by the eigenvalue `2^{-i}`.
-/
theorem avg_mul_HOperator_eq_sum_fourierLevel_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F x * HOperator F x) =
      ∑ i : Fin (Fintype.card ι + 1),
        ((2 : ℝ) ^ i.1)⁻¹ *
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
  classical
  let level : Fin (Fintype.card ι + 1) → HVertex ι V → ℝ := fun i =>
    fourierLevel B F i.1
  let eigen : Fin (Fintype.card ι + 1) → ℝ := fun i => ((2 : ℝ) ^ i.1)⁻¹
  have hdecomp := sum_fourierLevel_eq B hB F
  have hH : ∀ x : HVertex ι V,
      HOperator (fun y : HVertex ι V =>
          ∑ j : Fin (Fintype.card ι + 1), level j y) x =
        ∑ j : Fin (Fintype.card ι + 1), eigen j * level j x := by
    intro x
    calc
      HOperator (fun y : HVertex ι V =>
          ∑ j : Fin (Fintype.card ι + 1), level j y) x
          = ∑ j : Fin (Fintype.card ι + 1), HOperator (level j) x := by
            rw [HOperator_sum]
      _ = ∑ j : Fin (Fintype.card ι + 1), eigen j * level j x := by
            apply Finset.sum_congr rfl
            intro j _
            dsimp [level, eigen]
            rw [HOperator_fourierLevel_apply B hB F j.1 x]
  calc
    Probability.avg (fun x : HVertex ι V => F x * HOperator F x)
        = Probability.avg (fun x : HVertex ι V =>
            (∑ i : Fin (Fintype.card ι + 1), level i x) *
              HOperator (fun y : HVertex ι V =>
                ∑ j : Fin (Fintype.card ι + 1), level j y) x) := by
          apply Probability.avg_eq_of_const
          intro x
          have hpoint :
              (∑ i : Fin (Fintype.card ι + 1), level i x) = F x := by
            dsimp [level]
            exact congr_fun hdecomp x
          have hfun :
              (fun y : HVertex ι V =>
                ∑ j : Fin (Fintype.card ι + 1), level j y) = F := by
            dsimp [level]
            exact hdecomp
          rw [hpoint, hfun]
    _ = Probability.avg (fun x : HVertex ι V =>
          (∑ i : Fin (Fintype.card ι + 1), level i x) *
            (∑ j : Fin (Fintype.card ι + 1), eigen j * level j x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hH x]
    _ = Probability.avg (fun x : HVertex ι V =>
          ∑ i : Fin (Fintype.card ι + 1), ∑ j : Fin (Fintype.card ι + 1),
            level i x * (eigen j * level j x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i : Fin (Fintype.card ι + 1),
          ∑ j : Fin (Fintype.card ι + 1),
            Probability.avg (fun x : HVertex ι V => level i x * (eigen j * level j x)) := by
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Probability.avg_sum_comm]
    _ = ∑ i : Fin (Fintype.card ι + 1),
          ∑ j : Fin (Fintype.card ι + 1),
            eigen j * Probability.avg (fun x : HVertex ι V => level i x * level j x) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          calc
            Probability.avg (fun x : HVertex ι V => level i x * (eigen j * level j x))
                = Probability.avg (fun x : HVertex ι V => eigen j * (level i x * level j x)) := by
                  apply Probability.avg_eq_of_const
                  intro x
                  ring
            _ = eigen j * Probability.avg (fun x : HVertex ι V => level i x * level j x) := by
                  rw [Probability.avg_mul_left]
    _ = ∑ i : Fin (Fintype.card ι + 1),
          eigen i * Probability.avg (fun x : HVertex ι V => level i x * level i x) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            have hij : i.1 ≠ j.1 := by
              intro hval
              apply hji
              ext
              exact hval.symm
            rw [avg_fourierLevel_mul_fourierLevel_eq_zero_of_ne B hB F F hij]
            ring
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
    _ = ∑ i : Fin (Fintype.card ι + 1),
          eigen i * Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          apply Probability.avg_eq_of_const
          intro x
          dsimp [level]
          ring

/--
The Section 2.4 spectral estimate: if every level `i ≤ r` of `F` has squared mass at most
`ζ * E[F²]`, then `E[F · H F] ≤ (r + 1) ζ E[F²] + 2^{-(r+1)} E[F²]`.
-/
theorem avg_mul_HOperator_le_of_lowLevel_fourierMass_le
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) {r : ℕ} (hr : r < Fintype.card ι + 1) {ζ : ℝ}
    (hlow : ∀ i : Fin (Fintype.card ι + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg (fun x : HVertex ι V => F x ^ 2)) :
    Probability.avg (fun x : HVertex ι V => F x * HOperator F x) ≤
      (r + 1 : ℝ) * (ζ * Probability.avg (fun x : HVertex ι V => F x ^ 2)) +
        ((2 : ℝ) ^ (r + 1))⁻¹ * Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
  classical
  let w : Fin (Fintype.card ι + 1) → ℝ := fun i =>
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2)
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have htotal :
      (∑ i : Fin (Fintype.card ι + 1), w i) =
        Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
    dsimp [w]
    exact (parseval_fourierLevel B hB F).symm
  rw [avg_mul_HOperator_eq_sum_fourierLevel_sq B hB F]
  exact weighted_sum_inv_two_pow_le_of_lowLevels hr w hw_nonneg htotal hlow

/--
Normalized form of the Section 2.4 spectral estimate, obtained by dividing by
the positive squared norm of `F`.
-/
theorem normalized_avg_mul_HOperator_le_of_lowLevel_fourierMass_le
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) {r : ℕ} (hr : r < Fintype.card ι + 1) {ζ : ℝ}
    (hnorm_pos : 0 < Probability.avg (fun x : HVertex ι V => F x ^ 2))
    (hlow : ∀ i : Fin (Fintype.card ι + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg (fun x : HVertex ι V => F x ^ 2)) :
    Probability.avg (fun x : HVertex ι V => F x * HOperator F x) /
        Probability.avg (fun x : HVertex ι V => F x ^ 2) ≤
      (r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹ := by
  let δ : ℝ := Probability.avg (fun x : HVertex ι V => F x ^ 2)
  have hbound :=
    avg_mul_HOperator_le_of_lowLevel_fourierMass_le B hB F hr hlow
  have hδpos : 0 < δ := hnorm_pos
  calc
    Probability.avg (fun x : HVertex ι V => F x * HOperator F x) / δ
        ≤ ((r + 1 : ℝ) * (ζ * δ) + ((2 : ℝ) ^ (r + 1))⁻¹ * δ) / δ := by
          exact div_le_div_of_nonneg_right hbound (le_of_lt hδpos)
    _ = (r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹ := by
          field_simp [hδpos.ne']

/-- A rank component has inner product with `F` equal to its own squared norm. -/
theorem avg_mul_fourierLevel_eq_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : Fin (Fintype.card ι + 1)) :
    Probability.avg (fun x : HVertex ι V => F x * fourierLevel B F i.1 x) =
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
  classical
  let level : Fin (Fintype.card ι + 1) → HVertex ι V → ℝ := fun i =>
    fourierLevel B F i.1
  have hdecomp := congr_fun (sum_fourierLevel_eq B hB F)
  calc
    Probability.avg (fun x : HVertex ι V => F x * fourierLevel B F i.1 x)
        = Probability.avg (fun x : HVertex ι V =>
            (∑ j : Fin (Fintype.card ι + 1), level j x) * level i x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [← hdecomp x]
    _ = Probability.avg (fun x : HVertex ι V =>
          ∑ j : Fin (Fintype.card ι + 1), level j x * level i x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [Finset.sum_mul]
    _ = ∑ j : Fin (Fintype.card ι + 1),
          Probability.avg (fun x : HVertex ι V => level j x * level i x) := by
          rw [Probability.avg_sum_comm]
    _ = Probability.avg (fun x : HVertex ι V => level i x * level i x) := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            have hji_rank : j.1 ≠ i.1 := by
              intro hval
              apply hji
              ext
              exact hval
            exact avg_fourierLevel_mul_fourierLevel_eq_zero_of_ne B hB F F hji_rank
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
    _ = Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [level]
          ring

/--
Subtracting one rank component removes exactly that component's squared mass
from the total squared norm.
-/
theorem avg_sub_fourierLevel_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : Fin (Fintype.card ι + 1)) :
    Probability.avg (fun x : HVertex ι V => (F x - fourierLevel B F i.1 x) ^ 2) =
      Probability.avg (fun x : HVertex ι V => F x ^ 2) -
        Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
  classical
  let G : HVertex ι V → ℝ := fourierLevel B F i.1
  have hcross :
      Probability.avg (fun x : HVertex ι V => F x * G x) =
        Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
    dsimp [G]
    exact avg_mul_fourierLevel_eq_sq B hB F i
  calc
    Probability.avg (fun x : HVertex ι V => (F x - G x) ^ 2)
        = Probability.avg (fun x : HVertex ι V => F x ^ 2 - 2 * (F x * G x) + G x ^ 2) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2 - 2 * (F x * G x)) +
          Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
          rw [Probability.avg_add]
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
          Probability.avg (fun x : HVertex ι V => 2 * (F x * G x)) +
            Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
          rw [Probability.avg_sub]
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
          2 * Probability.avg (fun x : HVertex ι V => F x * G x) +
            Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
          rw [Probability.avg_mul_left]
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
          Probability.avg (fun x : HVertex ι V => G x ^ 2) := by
          rw [hcross]
          ring
    _ = Probability.avg (fun x : HVertex ι V => F x ^ 2) -
          Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) := by
          rfl

/-- Each Fourier rank component has squared mass at most the total squared norm. -/
theorem avg_fourierLevel_sq_le_avg_sq
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (i : Fin (Fintype.card ι + 1)) :
    Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
      Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
  have hres_nonneg :
      0 ≤ Probability.avg (fun x : HVertex ι V => (F x - fourierLevel B F i.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  rw [avg_sub_fourierLevel_sq B hB F i] at hres_nonneg
  linarith

end Grassmann.Pseudorandom
