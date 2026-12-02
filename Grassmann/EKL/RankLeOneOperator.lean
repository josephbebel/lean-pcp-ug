import Grassmann.EKL.Basic
import Grassmann.EKL.LevelOne
import Grassmann.EKL.LevelOneSharp

/-!
# Lemma D.5 of TR26-179 for the rank-at-most-one perturbation operator

Fei–Minzer–Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179),
defines in its Definition D.4 an operator `𝒯 = rankOnePerturb` that averages `f(X + Y₁Y₂)` over all
pairs `(Y₁, Y₂)` of a column and a row vector, that is, over matrices `B` of rank at most one, and
cites as its Lemma D.5 the small-set expansion theorem of Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL, Theorem 69, `Grassmann.EKL.theorem69`).
That theorem is about `escapeProb`, whose steps are the matrices of rank exactly one. The two
operators differ by the atom at `B = 0`: if `p` is the mass `𝒯` puts on `B = 0`, then
`𝒯 = (1 - p) T + p I`, and substituting `theorem69` gives `(1 - p) 2^{-q+1} + p`, which exceeds the
target `2^{-q+1} 𝔼[f]`. So `theorem69` does not imply the bound for `𝒯`.

This file runs the EKL argument for `𝒯` directly.  The spectral identity
`Grassmann.EKL.innerAvg_rankOnePerturb_fourier_by_rank_moment` gives

`⟨f, 𝒯 f⟩ = ∑_d |K|^{-d} ‖f^{=d}‖²`

(the eigenvalue of `𝒯` on the rank-`d` characters is `|K|^{-d}`; on the rank-`0` block it is `1`).
Splitting the sum at `d = q`:

* each of the `q + 1` levels `d ≤ q` is at most `|K|^{-8q²} 𝔼[f]` by
  `Grassmann.EKL.levelD_inequality`, and `(q + 1) |K|^{-8q²} ≤ |K|^{-(q+1)}`;
* the tail `d > q` is at most `|K|^{-(q+1)} ∑_d ‖f^{=d}‖² = |K|^{-(q+1)} 𝔼[f]` by Parseval.

The two halves sum to `2 |K|^{-(q+1)} ≤ |K|^{-q}`, which over `𝔽₂` is `2^{-q}`, a factor `2`
better than the `2^{-q+1}` of Lemma D.5 (`innerAvg_rankOnePerturb_le_of_global`, `lemmaD5`).
Relative to `theorem69`, globalness is needed at index `q` instead of `q + 1`, which is what
TR26-179's Definition D.2 supplies, through
`Grassmann.EKL.isRestrictionGlobal_of_isPseudorandomFun`.

The file also proves the case `q = 1` with explicit globalness levels, `|K|^{-88}` from
`levelOne_inequality` (`innerAvg_rankOnePerturb_le_of_global_one`) and `|K|^{-59}` from
`levelOne_cubic_inequality` (`innerAvg_rankOnePerturb_le_of_global_one_cubic`).
-/

noncomputable section

namespace Grassmann.EKL

open Finset

-- `Grassmann.EKL.levelD_inequality` is stated for `K : Type` (universe `0`), so this file is too.
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Every finite field has at least two elements. -/
theorem two_le_card_real (K : Type*) [Field K] [Fintype K] :
    (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
  have hc : 1 < Nat.card K := Finite.one_lt_card
  rw [Nat.card_eq_fintype_card] at hc
  exact_mod_cast (show 2 ≤ Fintype.card K by omega)

/-- For a `{0,1}`-valued `f`, the squared `L²`-norm of its complexification is its mean. -/
theorem mom2_eq_avgOn_of_boolean {n m : ℕ} (f : Bil K n m → ℝ)
    (h01 : ∀ X, f X = 0 ∨ f X = 1) :
    mom 2 (fun X : Bil K n m => (f X : ℂ)) = avgOn Finset.univ f := by
  unfold mom avgOn
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  rcases h01 X with h | h <;> simp [h]

/-- Parseval, grouped by rank: the level masses of `f` sum to `‖f‖²`. -/
theorem sum_mom2_levelPart {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℂ) :
    (∑ d ∈ Finset.range (min n m + 1), mom 2 (levelPart ψ d f)) = mom 2 f := by
  classical
  apply Complex.ofReal_injective
  push_cast
  rw [fourierCoeff_parseval_mom2 ψ hψ f]
  have hlev (d : ℕ) :
      (mom 2 (levelPart ψ d f) : ℂ) =
        ∑ T ∈ Finset.univ.filter (fun T : Bil K n m => T.rank = d),
          fourierCoeff ψ f T * star (fourierCoeff ψ f T) := by
    rw [cavg_self_eq_mom2 (levelPart ψ d f)]
    exact levelPart_pairing_self ψ hψ d f
  simp_rw [hlev]
  let s : Finset (Bil K n m) := Finset.univ
  let t : Finset ℕ := Finset.range (min n m + 1)
  let g : Bil K n m → ℕ := fun T => T.rank
  let u : Bil K n m → ℂ := fun T => fourierCoeff ψ f T * star (fourierCoeff ψ f T)
  have hmap : ∀ T ∈ s, g T ∈ t := by
    intro T _
    dsimp [s, g, t]
    have hn : T.rank ≤ n := by
      simpa [Fintype.card_fin] using T.rank_le_card_height
    have hm : T.rank ≤ m := by
      simpa [Fintype.card_fin] using T.rank_le_card_width
    exact Finset.mem_range.mpr (by omega)
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := s) (t := t) (g := g) hmap u
  rw [hgroup]
  have hprod (T : Bil K n m) : u T = (‖fourierCoeff ψ f T‖ ^ 2 : ℂ) := by
    dsimp [u]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  simp_rw [hprod]
  push_cast
  simp [s]

/-- The rank-graded spectral identity for `𝒯`, in real form:
`⟨f, 𝒯 f⟩ = ∑_d |K|^{-d} ‖f^{=d}‖²`. -/
theorem innerAvg_rankOnePerturb_eq_sum {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) :
    innerAvg f (rankOnePerturb f) =
      ∑ d ∈ Finset.range (min n m + 1),
        (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
          mom 2 (levelPart ψ d fun X => (f X : ℂ)) := by
  apply Complex.ofReal_injective
  calc
    (innerAvg f (rankOnePerturb f) : ℂ) =
        ∑ d ∈ Finset.range (min n m + 1),
          (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
            (mom 2 (levelPart ψ d fun X => (f X : ℂ)) : ℂ) :=
      innerAvg_rankOnePerturb_fourier_by_rank_moment ψ hψ f
    _ = ((∑ d ∈ Finset.range (min n m + 1),
        (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
          mom 2 (levelPart ψ d fun X => (f X : ℂ)) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun d _ => by norm_cast

/-- Every level mass is nonnegative. -/
theorem mom2_levelPart_nonneg {n m : ℕ} (ψ : AddChar K ℂ) (d : ℕ) (f : Bil K n m → ℂ) :
    0 ≤ mom 2 (levelPart ψ d f) := by
  unfold mom avgOn
  positivity

/-- The low-level bound: for `d ≤ r`, a `(r, |K|^{-152 r²})`-global `{0,1}`-valued `f` has level
mass at most `|K|^{-8 r²}·𝔼[f]`.  This is `Grassmann.EKL.levelD_inequality` with the exponent
arithmetic `30 d² - 38 r² ≤ -8 r²` (valid because `d ≤ r`). -/
theorem mom2_levelPart_le_of_global {n m r : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal r ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) f)
    (d : ℕ) (hd : d ≤ r) :
    mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
      (Fintype.card K : ℝ) ^ (-(8 * r ^ 2 : ℤ)) * avgOn Finset.univ f := by
  have hg : IsRestrictionGlobal d ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) f := by
    intro i j hij U V X Y hn
    exact hglobal i j (by omega) U V X Y hn
  have hh := levelD_inequality K ψ hψ n m d
    ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) f h01 hg
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := two_le_card_real K
  have hq0 : 0 ≤ (Fintype.card K : ℝ) := by linarith
  have hq1 : 1 ≤ (Fintype.card K : ℝ) := by linarith
  have hqne : (Fintype.card K : ℝ) ≠ 0 := by linarith
  have hroot :
      (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
          ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) ≤
        (Fintype.card K : ℝ) ^ (-(8 * r ^ 2 : ℤ)) := by
    have he : ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) =
        (Fintype.card K : ℝ) ^ (-(38 * r ^ 2 : ℤ)) := by
      rw [← Real.rpow_intCast_mul hq0, ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [he, ← zpow_natCast, ← zpow_add₀ hqne]
    apply zpow_le_zpow_right₀ hq1
    have hs := Nat.pow_le_pow_left hd 2
    push_cast
    have hs' : (d : ℤ) ^ 2 ≤ (r : ℤ) ^ 2 := by exact_mod_cast hs
    nlinarith [sq_nonneg (r : ℤ)]
  have hmom := mom2_eq_avgOn_of_boolean f h01
  have hμ0 : 0 ≤ avgOn Finset.univ f := by
    rw [← hmom]
    unfold mom avgOn
    positivity
  calc
    _ ≤ (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
        ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) *
          mom 2 (fun X : Bil K n m => (f X : ℂ)) := hh
    _ = (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
        ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) *
          avgOn Finset.univ f := by rw [hmom]
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot hμ0

/-- For Boolean `f` that is `(1, |K|^{-88})`-restriction global, the level masses for `d ≤ 1`
satisfy `‖f^{=d}‖² ≤ |K|^{-8} 𝔼[f]`. -/
theorem mom2_levelPart_le_of_global_one {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal 1 ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) f)
    (d : ℕ) (hd : d ≤ 1) :
    mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
      (Fintype.card K : ℝ) ^ (-(8 : ℤ)) * avgOn Finset.univ f := by
  have hg : IsRestrictionGlobal d ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) f := by
    intro i j hij U V X Y hn
    exact hglobal i j (by omega) U V X Y hn
  have hh : mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
      (Fintype.card K : ℝ)^(14*d^2)*
        ((Fintype.card K : ℝ)^(-(88 : ℤ)))^((1 : ℝ)/4)*
          mom 2 (fun X : Bil K n m => (f X : ℂ)) := by
    by_cases hd0 : d = 0
    · subst d
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, pow_zero] using
        levelD_inequality K ψ hψ n m 0 ((Fintype.card K : ℝ)^(-(88 : ℤ))) f h01 hg
    · have hd1 : d = 1 := by omega
      subst d
      simpa only [one_pow, mul_one] using
        levelOne_inequality K ψ hψ n m ((Fintype.card K : ℝ)^(-(88 : ℤ))) f h01 hglobal
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := two_le_card_real K
  have hq0 : 0 ≤ (Fintype.card K : ℝ) := by linarith
  have hq1 : 1 ≤ (Fintype.card K : ℝ) := by linarith
  have hqne : (Fintype.card K : ℝ) ≠ 0 := by linarith
  have hroot :
      (Fintype.card K : ℝ) ^ (14 * d ^ 2) *
          ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) ^ ((1 : ℝ) / 4) ≤
        (Fintype.card K : ℝ) ^ (-(8 : ℤ)) := by
    have he : ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) ^ ((1 : ℝ) / 4) =
        (Fintype.card K : ℝ) ^ (-(22 : ℤ)) := by
      rw [← Real.rpow_intCast_mul hq0, ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [he, ← zpow_natCast, ← zpow_add₀ hqne]
    apply zpow_le_zpow_right₀ hq1
    have hs := Nat.pow_le_pow_left hd 2
    push_cast
    have hs' : (d : ℤ) ^ 2 ≤ (1 : ℤ) ^ 2 := by exact_mod_cast hs
    nlinarith [sq_nonneg (1 : ℤ)]
  have hmom := mom2_eq_avgOn_of_boolean f h01
  have hμ0 : 0 ≤ avgOn Finset.univ f := by
    rw [← hmom]
    unfold mom avgOn
    positivity
  calc
    _ ≤ (Fintype.card K : ℝ) ^ (14 * d ^ 2) *
        ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) ^ ((1 : ℝ) / 4) *
          mom 2 (fun X : Bil K n m => (f X : ℂ)) := hh
    _ = (Fintype.card K : ℝ) ^ (14 * d ^ 2) *
        ((Fintype.card K : ℝ) ^ (-(88 : ℤ))) ^ ((1 : ℝ) / 4) *
          avgOn Finset.univ f := by rw [hmom]
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot hμ0

/-- For Boolean `f` that is `(1, |K|^{-59})`-restriction global, the level masses for `d ≤ 1`
satisfy `‖f^{=d}‖² ≤ |K|^{-8} 𝔼[f]`; the case `d = 1` uses `levelOne_cubic_inequality`. -/
theorem mom2_levelPart_le_of_global_one_cubic {n m : ℕ}
    (ψ : AddChar K ℂ) (hψ : ψ≠1)
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X=0 ∨ f X=1)
    (hglobal : IsRestrictionGlobal 1 ((Fintype.card K : ℝ)^(-(59 : ℤ))) f)
    (d : ℕ) (hd : d ≤ 1) :
    mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
      (Fintype.card K : ℝ)^(-(8 : ℤ))*avgOn Finset.univ f := by
  let q : ℝ := Fintype.card K
  have hq2 : 2 ≤ q := two_le_card_real K
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hqne : q≠0 := by linarith
  have hmom := mom2_eq_avgOn_of_boolean f h01
  have hμ : 0 ≤ avgOn Finset.univ f := by
    rw [← hmom]
    unfold mom avgOn
    positivity
  by_cases hd0 : d=0
  · subst d
    have hg : IsRestrictionGlobal 0 (q^(-(32 : ℤ))) f := by
      intro i j hij U V X Y hn
      exact (hglobal i j (by omega) U V X Y hn).trans
        (zpow_le_zpow_right₀ hq1 (by norm_num : -(59 : ℤ) ≤ -32))
    have hh := levelD_inequality K ψ hψ n m 0 (q^(-(32 : ℤ))) f h01 hg
    have he : (q^(-(32 : ℤ)))^((1 : ℝ)/4)=q^(-(8 : ℤ)) := by
      rw [← Real.rpow_intCast_mul hq0,← Real.rpow_intCast]
      congr 1
      norm_num
    simpa only [zero_pow (by norm_num : (2 : ℕ)≠0),mul_zero,pow_zero,one_mul,he,hmom] using hh
  · have hd1 : d=1 := by omega
    subst d
    have hh := levelOne_cubic_inequality K ψ hψ n m (q^(-(59 : ℤ))) f h01 hglobal
    rw [hmom] at hh
    have hx : 0 ≤ mom 2 (levelPart ψ 1 fun X => (f X : ℂ)) := by
      unfold mom avgOn
      positivity
    apply (pow_le_pow_iff_left₀ hx (by positivity)
      (by norm_num : (3 : ℕ)≠0)).mp
    calc
      _ ≤ q^35*q^(-(59 : ℤ))*(avgOn Finset.univ f)^3 := hh
      _ = (q^(-(8 : ℤ))*avgOn Finset.univ f)^3 := by
        rw [mul_pow,← zpow_natCast q 35,← zpow_add₀ hqne,
          ← zpow_natCast (q^(-(8 : ℤ))) 3,← zpow_mul]
        norm_num

/-- If every level `d ≤ r` of a Boolean `f` has mass at most `c 𝔼[f]`, then
`⟨f, 𝒯 f⟩ ≤ ((r + 1) c + |K|^{-(r+1)}) 𝔼[f]`. -/
theorem innerAvg_rankOnePerturb_le_of_level_bounds {n m r : ℕ}
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hlow : ∀ d, d ≤ r → mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
      c*avgOn Finset.univ f) :
    innerAvg f (rankOnePerturb f) ≤
      ((r + 1 : ℝ)*c+(Fintype.card K : ℝ)^(-((r+1 : ℕ) : ℤ)))*
        avgOn Finset.univ f := by
  classical
  set F : Bil K n m → ℂ := fun X => (f X : ℂ) with hF
  set μ : ℝ := avgOn Finset.univ f with hμ
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  have hq2 : (2 : ℝ) ≤ q := two_le_card_real K
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hmom : mom 2 F = μ := mom2_eq_avgOn_of_boolean f h01
  have hμ0 : 0 ≤ μ := by
    rw [← hmom]; unfold mom avgOn; positivity
  set M : ℕ → ℝ := fun d => mom 2 (levelPart ψ d F) with hM
  have hMnonneg : ∀ d, 0 ≤ M d := fun d => mom2_levelPart_nonneg ψ d F
  have hmass : (∑ d ∈ Finset.range (min n m + 1), M d) = μ := by
    rw [hM]
    simpa [hmom] using sum_mom2_levelPart (K := K) ψ hψ F
  set a : ℝ := c * μ with ha
  have hMlow : ∀ d, d ≤ r → M d ≤ a :=
    fun d hd => hlow d hd
  have hreal : innerAvg f (rankOnePerturb f) =
      ∑ d ∈ Finset.range (min n m + 1), q ^ (-(d : ℤ)) * M d :=
    innerAvg_rankOnePerturb_eq_sum ψ hψ f
  -- the split at `d = r`
  have hsplit :
      (∑ d ∈ Finset.range (min n m + 1), q ^ (-(d : ℤ)) * M d) ≤
        (r + 1 : ℕ) * a + q ^ (-((r + 1 : ℕ) : ℤ)) * μ := by
    set lo := (Finset.range (min n m + 1)).filter (fun d => d ≤ r) with hlo_def
    set hi := (Finset.range (min n m + 1)).filter (fun d => ¬d ≤ r) with hhi_def
    have hloCard : lo.card ≤ r + 1 := by
      calc
        lo.card ≤ (Finset.range (r + 1)).card := Finset.card_le_card (by
          intro d hd
          have hh := (Finset.mem_filter.mp hd).2
          exact Finset.mem_range.mpr (by omega))
        _ = r + 1 := Finset.card_range _
    have hlo : (∑ d ∈ lo, q ^ (-(d : ℤ)) * M d) ≤ (r + 1 : ℕ) * a := by
      calc
        _ ≤ ∑ _d ∈ lo, a := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hw : q ^ (-(d : ℤ)) ≤ 1 := by
            calc
              _ ≤ q ^ (0 : ℤ) := zpow_le_zpow_right₀ hq1 (by omega)
              _ = 1 := zpow_zero q
          exact (mul_le_mul_of_nonneg_right hw (hMnonneg d)).trans (by
            rw [one_mul]
            exact hMlow d (Finset.mem_filter.mp hd).2)
        _ = (lo.card : ℝ) * a := by simp
        _ ≤ (r + 1 : ℕ) * a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hloCard) (by
            rw [ha]; positivity)
    have hhi : (∑ d ∈ hi, q ^ (-(d : ℤ)) * M d) ≤ q ^ (-((r + 1 : ℕ) : ℤ)) * μ := by
      calc
        _ ≤ ∑ d ∈ hi, q ^ (-((r + 1 : ℕ) : ℤ)) * M d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hh := (Finset.mem_filter.mp hd).2
          exact mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ hq1 (by omega)) (hMnonneg d)
        _ = q ^ (-((r + 1 : ℕ) : ℤ)) * (∑ d ∈ hi, M d) := (Finset.mul_sum _ _ _).symm
        _ ≤ q ^ (-((r + 1 : ℕ) : ℤ)) * μ := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (zpow_pos hqpos _))
          rw [← hmass]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun d _ _ => hMnonneg d)
    have hsplit' := Finset.sum_filter_add_sum_filter_not
      (Finset.range (min n m + 1)) (fun d => d ≤ r) (fun d => q ^ (-(d : ℤ)) * M d)
    exact hsplit'.symm.le.trans (add_le_add hlo hhi)
  rw [hreal]
  calc
    _ ≤ (r + 1 : ℕ) * a + q ^ (-((r + 1 : ℕ) : ℤ)) * μ := hsplit
    _ = _ := by rw [ha]; push_cast; ring


/-- For Boolean `(r, |K|^{-152 r²})`-restriction global `f`,
`⟨f, 𝒯 f⟩ ≤ ((r + 1) |K|^{-8r²} + |K|^{-(r+1)}) 𝔼[f]`. -/
theorem innerAvg_rankOnePerturb_le_split_of_global {n m r : ℕ}
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal r ((Fintype.card K : ℝ) ^ (-(152 * r ^ 2 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤
      ((r + 1 : ℝ) * (Fintype.card K : ℝ) ^ (-(8 * r ^ 2 : ℤ)) +
        (Fintype.card K : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) * avgOn Finset.univ f := by
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (K := K)
  exact innerAvg_rankOnePerturb_le_of_level_bounds ψ hψ f h01
    ((Fintype.card K : ℝ)^(-(8*r^2 : ℤ))) (by positivity)
    (fun d hd => mom2_levelPart_le_of_global ψ hψ f h01 hglobal d hd)

/-- For Boolean `(1, |K|^{-59})`-restriction global `f`,
`⟨f, 𝒯 f⟩ ≤ (2 |K|^{-8} + |K|^{-2}) 𝔼[f]`. -/
theorem innerAvg_rankOnePerturb_le_of_global_one_cubic {n m : ℕ}
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X=0 ∨ f X=1)
    (hglobal : IsRestrictionGlobal 1 ((Fintype.card K : ℝ)^(-(59 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤
      (2*(Fintype.card K : ℝ)^(-(8 : ℤ))+
        (Fintype.card K : ℝ)^(-(2 : ℤ)))*avgOn Finset.univ f := by
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (K := K)
  have h := innerAvg_rankOnePerturb_le_of_level_bounds (r := 1) ψ hψ f h01
    ((Fintype.card K : ℝ)^(-(8 : ℤ))) (by positivity)
    (fun d hd => mom2_levelPart_le_of_global_one_cubic ψ hψ f h01 hglobal d hd)
  simpa only [Nat.cast_one,Nat.cast_add,Nat.cast_ofNat,one_add_one_eq_two] using h

/-- For Boolean `(1, |K|^{-88})`-restriction global `f`,
`⟨f, 𝒯 f⟩ ≤ (2 |K|^{-8} + |K|^{-2}) 𝔼[f]`. -/
theorem innerAvg_rankOnePerturb_le_of_global_one {n m : ℕ}
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal 1 ((Fintype.card K : ℝ)^(-(88 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤
      (2*(Fintype.card K : ℝ)^(-(8 : ℤ))+
        (Fintype.card K : ℝ)^(-(2 : ℤ)))*avgOn Finset.univ f := by
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (K := K)
  have h := innerAvg_rankOnePerturb_le_of_level_bounds (r := 1) ψ hψ f h01
    ((Fintype.card K : ℝ)^(-(8 : ℤ))) (by positivity)
    (fun d hd => mom2_levelPart_le_of_global_one ψ hψ f h01 hglobal d hd)
  simpa only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, one_add_one_eq_two] using h

/-- **Lemma D.5 of TR26-179 for the rank-`≤ 1` operator `𝒯`**, over any finite field and with
globalness at index `r` (not `r + 1`): for `0 < r` and Boolean `(r, |K|^{-512 r²})`-restriction
global `f`, `⟨f, 𝒯 f⟩ ≤ |K|^{-r} 𝔼[f]`.  This is a factor `|K|` stronger than the paper's
`|K|^{-r+1}`. -/
theorem innerAvg_rankOnePerturb_le_of_global {n m r : ℕ} (hr : 0 < r)
    (f : Bil K n m → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal r ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤
      (Fintype.card K : ℝ) ^ (-(r : ℤ)) * avgOn Finset.univ f := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := two_le_card_real K
  set q : ℝ := (Fintype.card K : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  set μ : ℝ := avgOn Finset.univ f
  have hμ0 : 0 ≤ μ := by
    change 0 ≤ avgOn Finset.univ f
    rw [← mom2_eq_avgOn_of_boolean f h01]
    unfold mom avgOn
    positivity
  -- `(r+1)·q^{-8r²} ≤ q^{-(r+1)}`
  have hscalar1 : (r + 1 : ℝ) * q ^ (-(8 * r ^ 2 : ℤ)) ≤ q ^ (-((r + 1 : ℕ) : ℤ)) := by
    have hcount : (r + 1 : ℝ) ≤ q ^ (r + 1) := by
      have hn : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
      have hn' : (r + 1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hn.le
      exact hn'.trans (pow_le_pow_left₀ (by norm_num) hq2 _)
    calc
      _ ≤ q ^ (r + 1) * q ^ (-(8 * r ^ 2 : ℤ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = q ^ ((r + 1 : ℕ) + -(8 * r ^ 2 : ℤ)) := by
        rw [zpow_add₀ hqne, zpow_natCast]
      _ ≤ _ := by
        refine zpow_le_zpow_right₀ hq1 ?_
        push_cast
        have hr' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        nlinarith [sq_nonneg ((r : ℤ) - 1)]
  -- `2·q^{-(r+1)} ≤ q^{-r}`
  have hscalar2 : 2 * q ^ (-((r + 1 : ℕ) : ℤ)) ≤ q ^ (-(r : ℤ)) := by
    calc
      _ ≤ q ^ (1 : ℕ) * q ^ (-((r + 1 : ℕ) : ℤ)) := by
        have : (2 : ℝ) ≤ q ^ (1 : ℕ) := by simpa using hq2
        exact mul_le_mul_of_nonneg_right this (le_of_lt (zpow_pos hqpos _))
      _ = _ := by
        rw [← zpow_natCast, ← zpow_add₀ hqne]
        congr 1
        omega
  calc
    _ ≤ ((r + 1 : ℝ) * q ^ (-(8 * r ^ 2 : ℤ)) +
        q ^ (-((r + 1 : ℕ) : ℤ))) * μ :=
      innerAvg_rankOnePerturb_le_split_of_global f h01 (by
        intro i j hij U V X Y hn
        exact (hglobal i j hij U V X Y hn).trans
          (zpow_le_zpow_right₀ hq1 (by nlinarith [sq_nonneg (r : ℤ)])))
    _ = ((r + 1 : ℝ) * q ^ (-(8 * r ^ 2 : ℤ))) * μ +
        q ^ (-((r + 1 : ℕ) : ℤ)) * μ := by ring
    _ ≤ q ^ (-((r + 1 : ℕ) : ℤ)) * μ + q ^ (-((r + 1 : ℕ) : ℤ)) * μ :=
      add_le_add (mul_le_mul_of_nonneg_right hscalar1 hμ0) le_rfl
    _ = (2 * q ^ (-((r + 1 : ℕ) : ℤ))) * μ := by ring
    _ ≤ q ^ (-(r : ℤ)) * μ := mul_le_mul_of_nonneg_right hscalar2 hμ0

/-- **TR26-179, Lemma D.5**, with the bound `2^{-q+1}` of `Grassmann.EKL.lemmaD5`, but from
restriction globalness instead of Definition D.2: for `0 < q` and Boolean
`(q, 2^{-512 q²})`-restriction global `f` on `𝔽₂`-matrices, `⟨f, 𝒯 f⟩ ≤ 2^{-q+1} 𝔼[f]`.  The two
hypotheses are compared by `Grassmann.EKL.isRestrictionGlobal_of_isPseudorandomFun`. -/
theorem lemmaD5_of_isRestrictionGlobal {n l q : ℕ} (hq : 0 < q)
    (f : Bil (ZMod 2) n l → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hglobal : IsRestrictionGlobal q ((2 : ℝ) ^ (-(512 * q ^ 2 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤ (2 : ℝ) ^ (-(q : ℤ) + 1) * avgOn Finset.univ f := by
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  have hglobal' :
      IsRestrictionGlobal q ((Fintype.card (ZMod 2) : ℝ) ^ (-(512 * q ^ 2 : ℤ))) f := by
    rwa [hcard]
  have h := innerAvg_rankOnePerturb_le_of_global (K := ZMod 2) hq f h01 hglobal'
  rw [hcard] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · refine zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have : mom 2 (fun X : Bil (ZMod 2) n l => (f X : ℂ)) = avgOn Finset.univ f :=
      mom2_eq_avgOn_of_boolean f h01
    rw [← this]
    unfold mom avgOn
    positivity

/-- Lemma D.5 of TR26-179 from Definition D.2: for `0 < q`, a Boolean
`(q, 2^{-512 q²})`-pseudorandom `f` satisfies `⟨f, 𝒯 f⟩ ≤ 2^{-q+1} 𝔼[f]`. -/
theorem lemmaD5_of_isPseudorandomFun {n l q : ℕ} (hq : 0 < q)
    (f : Bil (ZMod 2) n l → ℝ) (h01 : ∀ X, f X = 0 ∨ f X = 1)
    (hf : IsPseudorandomFun q ((2 : ℝ) ^ (-(512 * q ^ 2 : ℤ))) f) :
    innerAvg f (rankOnePerturb f) ≤ (2 : ℝ) ^ (-(q : ℤ) + 1) * avgOn Finset.univ f :=
  lemmaD5_of_isRestrictionGlobal hq f h01 (isRestrictionGlobal_of_isPseudorandomFun h01 hf)

/-- **TR26-179, Lemma D.5** (EKL Theorem 69), in TR26-179's own formulation:
there is `C > 0` such that over `𝔽₂`, every `(q, 2^{-C q²})`-pseudorandom
`f : 𝔽₂^{n×l} → {0,1}` with `q + 1 ≤ l` and `l + q ≤ n` satisfies
`⟨f, 𝒯 f⟩ ≤ 2^{-q+1} 𝔼[f]`.  The proof takes `C = 512`.

TR26-179 writes the dimension hypothesis as `n - q ≥ l ≥ q + 1` with `ℕ` subtraction; we write
the equivalent `q + 1 ≤ l` and `l + q ≤ n`.  The function `f = 0` satisfies the hypotheses;
`exists_pseudorandom_witness` states that a function that is not identically zero does too
(its proof is still a `sorry`). -/
theorem lemmaD5 :
    ∃ C : ℕ, 0 < C ∧
      ∀ n l q : ℕ, q + 1 ≤ l → l + q ≤ n →
        ∀ f : Bil (ZMod 2) n l → ℝ, (∀ X, f X = 0 ∨ f X = 1) →
          IsPseudorandomFun q ((2 : ℝ) ^ (-(C * q ^ 2 : ℤ))) f →
          innerAvg f (rankOnePerturb f) ≤ (2 : ℝ) ^ (-(q : ℤ) + 1) * avgOn Finset.univ f := by
  classical
  refine ⟨512, by norm_num, ?_⟩
  intro n l q _ _ f h01 hf
  by_cases hq : 0 < q
  · exact lemmaD5_of_isPseudorandomFun hq f h01 hf
  · have hq0 : q = 0 := by omega
    subst q
    obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (K := ZMod 2)
    have hμ : 0 ≤ avgOn Finset.univ f := by
      rw [← mom2_eq_avgOn_of_boolean f h01]
      unfold mom avgOn
      positivity
    have hreturn : innerAvg f (rankOnePerturb f) ≤ avgOn Finset.univ f := by
      rw [innerAvg_rankOnePerturb_eq_sum ψ hψ]
      calc
        _ ≤ ∑ d ∈ Finset.range (min n l + 1),
            mom 2 (levelPart ψ d fun X => (f X : ℂ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hw : (Fintype.card (ZMod 2) : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
            calc
              _ ≤ (Fintype.card (ZMod 2) : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 1 := zpow_zero _
          exact (mul_le_mul_of_nonneg_right hw (mom2_levelPart_nonneg ψ d _)).trans_eq
            (one_mul _)
        _ = mom 2 (fun X : Bil (ZMod 2) n l => (f X : ℂ)) :=
          sum_mom2_levelPart ψ hψ _
        _ = avgOn Finset.univ f := mom2_eq_avgOn_of_boolean f h01
    norm_num only [Nat.cast_zero, neg_zero, zero_add, zpow_one]
    linarith

end Grassmann.EKL

end
