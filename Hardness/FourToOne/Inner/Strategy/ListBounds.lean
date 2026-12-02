import Hardness.FourToOne.Inner.Strategy.ListExtraction

set_option synthInstance.maxSize 4000

/-!
# The list-size bound on an Alice-packet space

This file proves the list-size bound of Lemma 3.6 of TR26-179 ("On the Hardness of 4-to-1 Games
with Perfect Completeness") in the form used by the first event of Claim 6.58: for a partial
table `F` on an Alice-packet space and a zoom-in `Q` with `dim Q ≤ q₀`, under Condition 3.9,
`|LIST_Q^τ(F)| ≤ exp(C q₀² ℓ₁)` (`card_intrinsic_LIST_le`).

The pairs of the list are split by their restriction to `Q`. Each class is erased to a family of
pairs on a complement of `Q` (`Hardness.FourToOne.Inner.Strategy.ClassErasure`), and that family
is bounded by the sunflower argument `false_of_large_list_sharp`, with the petal extraction of
`Hardness.FourToOne.Inner.Strategy.ListExtraction`. Summing over the `2^{dim Q}` classes gives
the bound. The threshold recursion of Condition 3.9 absorbs the erasure error
(`tau_shift_add_error_le_betaOf`), so no further largeness assumption is needed.
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames.DKKMS
open scoped BigOperators Classical
noncomputable section

/-- Condition 3.9's threshold vector is nondecreasing throughout its defined range. -/
theorem tau_monotone_le {C : ℝ} (P : Condition39 C)
    (a b : ℕ) (hab : a ≤ b) (hbr : b ≤ 2 * P.q₀) : P.τ a ≤ P.τ b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (by omega)).trans (by simpa using P.τ_mono (i := b + 1) (by omega) hbr)

/-- For `1 ≤ s ≤ i ≤ 2q₀`, `τ_{i-s} + τ₀¹²/10⁹ ≤ betaOf τ i`: the threshold recursion of
Condition 3.9 leaves room for the erasure error below the sunflower threshold at level `i`. -/
theorem tau_shift_add_error_le_betaOf {C : ℝ} (P : Condition39 C)
    (i s : ℕ) (hi : 1 ≤ i) (hir : i ≤ 2 * P.q₀) (hs : 1 ≤ s) (hsi : s ≤ i) :
    P.τ (i - s) + P.τ 0 ^ 12 / 10 ^ 9 ≤ betaOf P.τ i := by
  have hτpos : 0 < P.τ i := P.τ_pos i hir
  have htau : P.τ i ≤ Real.exp (-1) := by
    apply (tau_monotone_le P i (2 * P.q₀) hir le_rfl).trans
    apply P.τ_top_le.trans
    apply Real.exp_le_exp.mpr
    have hp : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ C :=
      Real.one_le_rpow (by exact_mod_cast P.q₀_pos) P.C_pos.le
    linarith
  have hτhalf : P.τ i ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
    rw [Real.exp_neg] at htau
    simpa only [one_div] using htau.trans hinv
  have hstep : P.τ (i - s) ≤ C⁻¹ * P.τ i ^ C :=
    (tau_monotone_le P (i - s) (i - 1) (by omega) (by omega)).trans (P.τ_rec i hi hir)
  have hpow : P.τ i ^ C ≤ P.τ i ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hτpos (by linarith) P.hC
  have hci : C⁻¹ ≤ (40 : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 40) P.hC
  have h28 : P.τ i ^ 28 ≤ (1 / 2 : ℝ) ^ 28 := pow_le_pow_left₀ hτpos.le hτhalf _
  have hsplit : P.τ i ^ 40 = P.τ i ^ 12 * P.τ i ^ 28 := by rw [← pow_add]
  have hprev : P.τ (i - s) ≤ P.τ i ^ 12 / 10 ^ 10 := by
    calc P.τ (i - s) ≤ C⁻¹ * P.τ i ^ C := hstep
      _ ≤ (40 : ℝ)⁻¹ * P.τ i ^ (40 : ℕ) :=
        mul_le_mul hci hpow (Real.rpow_nonneg hτpos.le _) (by positivity)
      _ = (40 : ℝ)⁻¹ * (P.τ i ^ 12 * P.τ i ^ 28) := by rw [hsplit]
      _ ≤ (40 : ℝ)⁻¹ * (P.τ i ^ 12 * (1 / 2 : ℝ) ^ 28) := by
        gcongr
      _ ≤ _ := by
        have hh : (40 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ 28 ≤ 1 / 10 ^ 10 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ P.τ i ^ 12)]
  have herror : P.τ 0 ^ 12 / 10 ^ 9 ≤ P.τ i ^ 12 / 10 ^ 9 :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (P.τ_pos 0 (by omega)).le (P.τ_zero_le hir) 12) (by positivity)
  have hbeta : P.τ i ^ 12 / 380000000 ≤ betaOf P.τ i := by
    have heq : betaOf P.τ i =
        ((9 * (99 / 6400 : ℝ) / 100) ^ 3) * P.τ i ^ 12 := by
      dsimp [betaOf,betaVal]
      ring
    rw [heq]
    nlinarith [pow_nonneg hτpos.le 12]
  nlinarith [pow_nonneg hτpos.le 12]

/-- The arithmetic of the sunflower count: if `r ≥ 1`, `ℓ ≥ 3`, `b ≤ 2/τ₀` and
`M ≤ 2^{2rℓ} + 2`, then `(r + 1)·b·(M·2^r)^r ≤ 2^{4r²ℓ}/τ₀`. -/
theorem sunflower_size_bound {r ell b M : ℕ} {τ0 : ℝ}
    (hr : 1 ≤ r) (hell : 3 ≤ ell) (hτ0 : 0 < τ0)
    (hb : (b : ℝ) ≤ 2 / τ0) (hM : (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2) :
    ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r)) ≤
      2 ^ (4 * r ^ 2 * ell) / τ0 := by
  have hMr : (((M : ℝ) * 2 ^ r) ^ r) ≤ 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) := by
    have h1 : (M : ℝ) * 2 ^ r ≤ 2 ^ (2 * r * ell + 2 + r) := by
      calc (M : ℝ) * 2 ^ r ≤ (2 ^ (2 * r * ell) + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right hM (by positivity)
        _ ≤ 2 ^ (2 * r * ell + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right (pow_add_two_le (2 * r * ell)) (by positivity)
        _ = _ := by rw [← pow_add]
    calc ((M : ℝ) * 2 ^ r) ^ r ≤ ((2 : ℝ) ^ (2 * r * ell + 2 + r)) ^ r :=
          pow_le_pow_left₀ (by positivity) h1 r
      _ = 2 ^ ((2 * r * ell + 2 + r) * r) := by rw [← pow_mul]
      _ = _ := by congr 1; ring
  have hrpow : (r : ℝ) + 1 ≤ 2 ^ r := by
    have : r + 1 ≤ 2 ^ r := Nat.succ_le_iff.mpr Nat.lt_two_pow_self
    exact_mod_cast this
  have hexp : 2 * (r ^ 2 * ell) + r ^ 2 + 3 * r + 1 ≤ 4 * r ^ 2 * ell := by
    have hr2 : r ≤ r ^ 2 := by
      simpa only [pow_two] using Nat.le_mul_of_pos_left r hr
    have hpos : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
    have hg : 3 * (r ^ 2) ≤ r ^ 2 * ell := by
      simpa only [mul_comm] using Nat.mul_le_mul_left (r ^ 2) hell
    nlinarith
  calc ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r))
      ≤ 2 ^ r * ((2 / τ0) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)) := by
        gcongr
    _ = 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 3 * r + 1) / τ0 := by
      rw [show 2 * (r ^ 2 * ell) + r ^ 2 + 3 * r + 1 =
        r + 1 + (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) by ring, pow_add, pow_succ]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) hτ0.le

/-- The sunflower bound for one erased class. Let `F` be a total table on the
`(ℓ₁ - q)`-dimensional subspaces of `Y`, with `q ≤ q₀` and `dim Y ≥ 2(ℓ₁ - q) + 2q₀`. A family `S`
of pairs of codimension at most `2q₀`, each `τ`-occurring in `F` and with no strict extension
occurring at the raised thresholds `τ + τ₀¹²/10⁹`, has at most `2^{4(2q₀)²(ℓ₁ - q)}/τ₀`
elements. -/
theorem card_occurring_family_le {C : ℝ} (P : Condition39 C)
    (q : ℕ) (hq : q ≤ P.q₀)
    {Y : Type*} [AddCommGroup Y] [Module F2 Y] [Finite Y] [Module.Finite F2 Y]
    (F : Assignment (P.ell₁ - q) Y) (S : Finset (Pair Y))
    (hdimV : 2 * (P.ell₁ - q) + 2 * P.q₀ ≤ Module.finrank F2 Y)
    (hScod : ∀ p ∈ S, submoduleCodim p.W ≤ 2 * P.q₀)
    (hSocc : ∀ p ∈ S, Occurs F P.τ p)
    (hSmax : ∀ p ∈ S, ∀ p', StrictlyExtends p p' →
      ¬ Occurs F (fun i => P.τ i + P.τ 0 ^ 12 / 10 ^ 9) p') :
    (S.card : ℝ) ≤ (2 : ℝ) ^ (4 * (2 * P.q₀) ^ 2 * (P.ell₁ - q)) / P.τ 0 := by
  classical
  let ell := P.ell₁ - q
  let r := 2 * P.q₀
  have h0 : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have h01 : P.τ 0 ≤ 1 := P.τ_le_one (by omega)
  have h40q : 40 * P.q₀ ≤ P.ell₁ := by
    have hR : (40 : ℝ) * P.q₀ ≤ P.ell₁ := by
      nlinarith [C_mul_q₀_le_ell₁ P,P.hC,(Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]
    exact_mod_cast hR
  have hell3 : 3 ≤ ell := by dsimp [ell]; have := P.q₀_pos; omega
  have hr : 1 ≤ r := by dsimp [r]; have := P.q₀_pos; omega
  have hrle : r ≤ 2 * ell := by dsimp [r,ell]; omega
  have hpad : 12 ≤ (2 : ℝ) ^ ell * (P.τ 0 ^ 12 / 10 ^ 9 / 2) := by
    apply (nilPadding_budget P).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [ell]; omega)
  have hmass0 : (24000000000 : ℝ) ≤ (2 : ℝ) ^ ell * P.τ 0 ^ 12 := by nlinarith
  have hp02 : P.τ 0 ^ 12 ≤ P.τ 0 ^ 2 :=
    pow_le_pow_of_le_one h0.le h01 (by omega)
  have hsmall0 : (2 : ℝ) ^ (-(ell : ℤ)) < P.τ 0 ^ 2 / 2 := by
    have hprod := mul_le_mul_of_nonneg_left hp02 (by positivity : 0 ≤ (2 : ℝ) ^ ell)
    have hh : 1 / (2 : ℝ) ^ ell < P.τ 0 ^ 2 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simpa only [zpow_neg,zpow_natCast,inv_eq_one_div] using hh
  have hbig800 : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
      800 ≤ P.τ i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) := by
    intro i _ hir s hs _
    have hlow : P.τ 0 ^ 12 ≤ P.τ i ^ 2 :=
      hp02.trans (pow_le_pow_left₀ h0.le (P.τ_zero_le hir) 2)
    have he : ell ≤ s * (2 * ell - ell / 10) := by
      have hh : ell ≤ 2 * ell - ell / 10 := by omega
      exact hh.trans (Nat.le_mul_of_pos_left _ hs)
    have hprod := mul_le_mul hlow (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
      (by positivity : 0 ≤ (2 : ℝ) ^ ell) (by positivity)
    nlinarith
  have hbigW : 2 * (r : ℝ) * 2 ^ r ≤ 2 ^ ell := by
    have hrpow : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    have hh : 2 * r * 2 ^ r ≤ 2 ^ (2 * r + 1) := by
      calc 2 * r * 2 ^ r ≤ 2 * 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrpow)
        _ = _ := by rw [show 2 * r + 1 = r + r + 1 by omega,pow_succ,pow_add]; ring
    have he : 2 * r + 1 ≤ ell := by dsimp [r,ell]; have := P.q₀_pos; omega
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (by omega) he)
  have hsmallW : ∀ (W : Submodule F2 Y) (s : ℕ), s ≤ r →
      2 * ell ≤ Module.finrank F2 W →
      2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1 :=
    fun W s hs hW => smallW_of_large hs hW hrle hbigW
  have hcal (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
      1 / (2 : ℝ) ^ ell ≤ betaOf P.τ i ^ 2 / 10 ^ 7 := by
    apply le_trans ?_ (betaOf_smallIntersection_budget P i q hi hir hq)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hβsmall : ∀ i, 1 ≤ i → i ≤ r →
      (2 : ℝ) ^ (-(ell : ℤ)) < betaOf P.τ i ^ 2 / 2 := by
    intro i hi hir
    have hp := pow_pos (betaOf_pos (P.τ_pos i hir)) 2
    have hh := hcal i hi hir
    simp only [zpow_neg,zpow_natCast,inv_eq_one_div]
    linarith
  have hlistsmall : ∀ i, 1 ≤ i → i ≤ r →
      2 / betaOf P.τ i / 2 ^ ell < 2 * P.τ i ^ 2 / 325 := by
    intro i hi hir
    have hβ : 0 < betaOf P.τ i := betaOf_pos (P.τ_pos i hir)
    have hτpos := P.τ_pos i hir
    have hτle := P.τ_le_one hir
    have hβτ : betaOf P.τ i ≤ P.τ i ^ 2 := by
      have hp : P.τ i ^ 12 ≤ P.τ i ^ 2 :=
        pow_le_pow_of_le_one hτpos.le hτle (by omega)
      have heq : betaOf P.τ i = (9 * (99 / 6400 : ℝ) / 100) ^ 3 * P.τ i ^ 12 := by
        dsimp [betaOf,betaVal]
        ring
      rw [heq]
      exact le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) hp
    have hm := (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ ell)
      (by norm_num : 0 < (10 : ℝ) ^ 7)).mp (hcal i hi hir)
    have hp := mul_le_mul_of_nonneg_left hβτ
      (by positivity : 0 ≤ (2 : ℝ) ^ ell * betaOf P.τ i)
    rw [div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ ell),div_lt_iff₀ hβ]
    nlinarith
  have hfibR : (fibreBound S : ℝ) ≤ 2 / P.τ 0 :=
    fibreBound_occurring_family_le S hSocc hScod h0 (fun j hj => P.τ_zero_le hj) hsmall0
  have hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W := by
    intro p hp
    have hc := hScod p hp
    have hd := Submodule.finrank_le p.W
    dsimp [submoduleCodim] at hc
    dsimp [ell]
    omega
  obtain ⟨M,_,hMle,hcontra⟩ := false_of_large_list_sharp
    P.τ_pos (fun j hj => P.τ_le_one hj)
    (fun i _ hir => betaOf_pos (P.τ_pos i hir))
    (fun i _ hir => betaOf_eta i (P.τ_pos i hir).le)
    (fun i hi hir s hs hsi => tau_shift_add_error_le_betaOf P i s hi hir hs hsi)
    hbig800 hsmallW hβsmall hlistsmall F S hdimV hScod hSocc hSmax
    (le_fibreBound S) hSdim
    (fun i hi hir _ W hW I Wi g s δ hI hWiW hcod hdim hmass hpos hbig =>
      exists_petal_eq_resLE_betaOf P i q hi hir hq W hW F I Wi g s δ
        hI hWiW hcod hdim hmass hpos hbig)
  have hc : S.card ≤ (r + 1) * (fibreBound S * (M * 2 ^ r) ^ r) :=
    not_lt.mp (fun h => hcontra h)
  have hcR : (S.card : ℝ) ≤ ((r : ℝ) + 1) *
      ((fibreBound S : ℝ) * (((M : ℝ) * 2 ^ r) ^ r)) := by exact_mod_cast hc
  exact hcR.trans (sunflower_size_bound hr hell3 h0 hfibR hMle)

/-- Under Condition 3.9, for `q ≤ q₀`, any `B ≤ 2^q·2^{4(2q₀)²(ℓ₁ - q)}/τ₀` satisfies
`B ≤ exp(C q₀² ℓ₁)`. The factor `2^q` counts the restriction classes. -/
theorem list_size_exponential_budget {C : ℝ} (P : Condition39 C)
    (q : ℕ) (hq : q ≤ P.q₀) (B : ℝ)
    (hB : B ≤ (2 : ℝ) ^ q * 2 ^ (4 * (2 * P.q₀) ^ 2 * (P.ell₁ - q)) / P.τ 0) :
    B ≤ Real.exp (C * (P.q₀ : ℝ) ^ 2 * P.ell₁) := by
  have h0 : 0 < P.τ 0 := P.τ_pos 0 (by omega)
  have hpow : (2 : ℝ) ^ q * 2 ^ (4 * (2 * P.q₀) ^ 2 * (P.ell₁ - q))
      ≤ 2 ^ (P.q₀ + 4 * (2 * P.q₀) ^ 2 * P.ell₁) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  apply hB.trans
  apply le_trans (div_le_div_of_nonneg_right hpow h0.le)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_div (by positivity) h0.ne',Real.log_pow]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have hh := Real.log_two_lt_d9
    linarith
  have hL : 0 ≤ Real.logb 2 (1 / P.τ 0) := by
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div h0).mpr (P.τ_le_one (by omega))
  have hLle : Real.logb 2 (1 / P.τ 0) ≤ P.ell₁ := by
    nlinarith [P.ell₁_ge,P.hC]
  have hlog0 : -Real.log (P.τ 0) ≤ P.ell₁ := by
    rw [Real.logb,one_div,Real.log_inv,div_le_iff₀ hlog2] at hLle
    have hh := mul_le_mul_of_nonneg_left hlog2le (Nat.cast_nonneg P.ell₁ : (0 : ℝ) ≤ P.ell₁)
    linarith
  let D : ℝ := (P.q₀ : ℝ) ^ 2 * P.ell₁
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hqR : (1 : ℝ) ≤ P.q₀ := by exact_mod_cast P.q₀_pos
  have heR : (1 : ℝ) ≤ P.ell₁ := by exact_mod_cast P.ell₁_pos
  have hqD : (P.q₀ : ℝ) ≤ D := by
    have hp : (P.q₀ : ℝ) ≤ P.q₀ ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left heR (by positivity : 0 ≤ (P.q₀ : ℝ) ^ 2)
    dsimp [D]
    nlinarith
  have heD : (P.ell₁ : ℝ) ≤ D := by
    have hp : (1 : ℝ) ≤ P.q₀ ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg P.ell₁ : (0 : ℝ) ≤ P.ell₁)
    dsimp [D]
    nlinarith
  have hcast : ((P.q₀ + 4 * (2 * P.q₀) ^ 2 * P.ell₁ : ℕ) : ℝ) = (P.q₀ : ℝ) + 16 * D := by
    dsimp [D]
    push_cast
    ring
  rw [hcast]
  have hfirst := mul_le_mul_of_nonneg_right (show (P.q₀ : ℝ) + 16 * D ≤ 17 * D by linarith) hlog2.le
  have hsecond := mul_le_mul_of_nonneg_left hlog2le (by positivity : 0 ≤ 17 * D)
  have hfinal := mul_le_mul_of_nonneg_right P.hC hD
  rw [show C * (P.q₀ : ℝ) ^ 2 * P.ell₁ = C * D by dsimp [D]; ring]
  nlinarith

/-- The list-size bound from class erasure: if every restriction class `λ` of `LIST_Q^τ(F)`
satisfies `classErasureProperties` and `dim U ≥ 2(ℓ₁ - dim Q) + 2q₀`, then
`|LIST_Q^τ(F)| ≤ exp(C q₀² ℓ₁)`. Each of the `2^{dim Q}` classes is bounded by
`card_occurring_family_le`. -/
theorem card_LIST_le_of_class_erasure {C : ℝ} (P : Condition39 C)
    {X : Type*} [AddCommGroup X] [Module F2 X] [Finite X] [Module.Finite F2 X]
    (Q U : Submodule F2 X) (hQ : Module.finrank F2 Q ≤ P.q₀) (hQUbot : Q ⊓ U = ⊥)
    (F : PartialAssignment X P.ell₁) (F₀ : Assignment P.ell₁ X)
    (D : Assignment (P.ell₁ - Module.finrank F2 Q) U)
    (hclasses : ∀ lam : LocalFun Q, ∃ lamhat : X →ₗ[F2] F2,
      globalRes lamhat Q = lam ∧
      classErasureProperties P.ell₁ (2 * P.q₀) P.τ (P.τ 0 ^ 12 / 10 ^ 9)
        Q U (hQ.trans (q₀_le_ell₁ P)) hQUbot F F₀ D lam lamhat)
    (hdimU : 2 * (P.ell₁ - Module.finrank F2 Q) + 2 * P.q₀ ≤ Module.finrank F2 U) :
    (Nat.card (LIST P.ell₁ (2 * P.q₀) P.τ Q F) : ℝ) ≤
      Real.exp (C * (P.q₀ : ℝ) ^ 2 * P.ell₁) := by
  classical
  let SF := (LIST P.ell₁ (2 * P.q₀) P.τ Q F).toFinset
  have hcardSF : (Nat.card (LIST P.ell₁ (2 * P.q₀) P.τ Q F) : ℝ) = (SF.card : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Set.toFinset_card _).symm
  rw [hcardSF]
  let R : ℝ := (2 : ℝ) ^ (4 * (2 * P.q₀) ^ 2 * (P.ell₁ - Module.finrank F2 Q)) / P.τ 0
  have hclass (lam : LocalFun Q) : ((SF.filter fun p => classOfPair Q p = lam).card : ℝ) ≤ R := by
    obtain ⟨lamhat,_,hprop⟩ := hclasses lam
    have hbound := card_occurring_family_le P (Module.finrank F2 Q) hQ
      (erasedAssignment (hQ.trans (q₀_le_ell₁ P)) hQUbot rfl F₀ lamhat lam D)
      ((SF.filter fun p => classOfPair Q p = lam).image (erasedPair U lamhat))
      hdimU hprop.2.1 hprop.2.2.1 hprop.2.2.2
    have heq : (((SF.filter fun p => classOfPair Q p = lam).image (erasedPair U lamhat)).card : ℝ)
        = ((SF.filter fun p => classOfPair Q p = lam).card : ℝ) :=
      congrArg (fun n : ℕ => (n : ℝ)) hprop.1
    exact heq ▸ hbound
  have hpartition : (SF.card : ℝ) = ∑ lam : LocalFun Q,
      ((SF.filter fun p => classOfPair Q p = lam).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := classOfPair Q)
      (t := (Finset.univ : Finset (LocalFun Q))) (fun p _ => Finset.mem_univ _)]
    push_cast
    simp
  have hraw : (SF.card : ℝ) ≤ (2 : ℝ) ^ Module.finrank F2 Q * R := by
    rw [hpartition]
    calc ∑ lam : LocalFun Q, ((SF.filter fun p => classOfPair Q p = lam).card : ℝ)
        ≤ ∑ _lam : LocalFun Q, R := Finset.sum_le_sum fun lam _ => hclass lam
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,natCard_localFun]
        norm_num
  apply list_size_exponential_budget P (Module.finrank F2 Q) hQ (SF.card : ℝ)
  simpa only [R,mul_div_assoc] using hraw

/-- The list-size bound (Lemma 3.6 of TR26-179) on an Alice-packet space under Condition 3.9: for
a partial table `F` on the `ℓ₁`-dimensional subspaces of `𝒱(ℰ)` and a zoom-in `Q` with
`dim Q ≤ q₀`, `|LIST_Q^τ(F)| ≤ exp(C q₀² ℓ₁)`. -/
theorem card_intrinsic_LIST_le {C : ℝ} (P : Condition39 C)
    {V : Type*} [Fintype V] [LinearOrder V] {H : Hypergraph3 V}
    (pa : AlicePacket3 H P.k P.t) (Q : Submodule F2 (alicePacketSpace pa))
    (hQ : Module.finrank F2 Q ≤ P.q₀)
    (F : PartialAssignment (alicePacketSpace pa) P.ell₁) :
    (Nat.card (LIST P.ell₁ (2 * P.q₀) P.τ Q F) : ℝ)
      ≤ Real.exp (C * (P.q₀ : ℝ) ^ 2 * P.ell₁) := by
  classical
  obtain ⟨U,-,hQUraw,hQUbotRaw⟩ := exists_compl_inf (W := Q) (H := (⊤ : Submodule F2 (alicePacketSpace pa)))
  have hQU : Q ⊔ U = ⊤ := by simpa using hQUraw
  have hQUbot : Q ⊓ U = ⊥ := by simpa using hQUbotRaw
  obtain ⟨F₀,_,D,hclasses⟩ := exists_intrinsic_class_erasure P pa Q U hQ hQU hQUbot F
  have hdimU : 2 * (P.ell₁ - Module.finrank F2 Q) + 2 * P.q₀ ≤ Module.finrank F2 U := by
    have hsum := finrank_complement hQU hQUbot
    rw [finrank_alicePacketSpace] at hsum
    have hqell := q₀_le_ell₁ P
    have hkell : P.ell₁ ≤ P.k := by exact_mod_cast cond39_ell₁_le_k P
    have hfirst : 2 * P.ell₁ + 3 * P.q₀ ≤ 9 * P.ell₁ ^ 2 := by nlinarith [P.ell₁_pos]
    have hsecond : 9 * P.ell₁ ^ 2 ≤ 9 * P.k ^ 2 := by nlinarith
    have hthird : 9 * P.k ^ 2 ≤ 9 * P.k ^ 2 * P.t := by nlinarith [P.t_pos]
    omega
  exact card_LIST_le_of_class_erasure P Q U hQ hQUbot F F₀ D hclasses hdimU



end
end Hardness.FourToOne.Inner
