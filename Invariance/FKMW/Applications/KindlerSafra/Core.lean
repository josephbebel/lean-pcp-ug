import Invariance.FKMW.Applications.KindlerSafra.Steps

/-!
# Core of the Kindler–Safra proof: conditional variances are small

The variance step of the proof of Theorem 8.5 (Kindler–Safra on the slice) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. If the pairwise influences
`Inf_{ij}[f]` are at most `8ε` for `i, j ∉ J` (the conclusion of the dichotomy, Corollary 8.4) and
every cylinder of `J` has density bounded below, then the `L²` distance from `f` to its cylinder
means is small (`rounding_core`): on each restricted slice a Bourgain-type tail bound bounds the
variance.
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice

open scoped BigOperators
open Invariance.FKMW

noncomputable section

/-- Conditional variances in the proof of Theorem 8.5. Assume `hBour`, a Bourgain-type bound on
slices of density in `[p/2, 1 - p/2]`: a `±1` function `g` with `Var[g] > 0` whose degree-`≤ k`
part has all influences at most `τ`, with `τ ≤ W⁻¹ Var[g]^C` and `n' ≥ W / Var[g]^C`, satisfies
`‖g^{>k}‖² ≥ c Var[g]/√k`. Let `f` be `±1`-valued with `‖f^{>k}‖² ≤ ε`, `Inf_{ij}[f] ≤ 8ε` for
all `i, j ∉ J`, `|J| ≤ M` (`2M ≤ r`, `4M ≤ n`, `M + 1 ≤ n - r`), and let every cylinder
`{S : S ∩ J = x}` have density at least `q0`. Then
`‖f - condMean r J f‖² ≤ max(√k (ε/q0)/c, (8Wε/q0)^{1/C}, (2W/n)^{1/C})`. -/
lemma rounding_core {n r : ℕ} (hr : 0 < r) (hrn : r < n) {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) {k : ℕ} (hk : 0 < k) {c C W : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hW : 0 < W)
    (hBour : ∀ {n' r' : ℕ}, r' ≤ n' → 0 < n' → p / 2 ≤ (r' : ℝ) / n' →
      (r' : ℝ) / n' ≤ 1 - p / 2 →
      ∀ g : Slice n' r' → ℝ, IsPlusMinusOne g → 0 < sliceVar g → ∀ τ : ℝ,
        (∀ i : Fin n', sliceInfluence (lowPart k g) i ≤ τ) → τ ≤ W⁻¹ * sliceVar g ^ C →
        W / sliceVar g ^ C ≤ (n' : ℝ) →
        c * (sliceVar g / Real.sqrt k) ≤ sliceNormSq (highPart k g))
    (J : Finset (Fin n)) {M : ℕ} (hJ : J.card ≤ M) (hM1 : 2 * M ≤ r) (hM2 : 4 * M ≤ n)
    (hM3 : M + 1 ≤ n - r) {q0 : ℝ} (hq0 : 0 < q0)
    (hdens : ∀ x : Finset (Fin n), x ⊆ J →
      q0 * (Nat.choose n r : ℝ) ≤ ((fiber r J x).card : ℝ))
    {f : Slice n r → ℝ} (hf : IsPlusMinusOne f) {ε : ℝ}
    (hε : sliceNormSq (highPart k f) ≤ ε) (hε0 : 0 ≤ ε)
    (hpair : ∀ i j : Fin n, i ∉ J → j ∉ J → pairwiseSliceInfluence f i j ≤ 8 * ε) :
    sliceNormSq (fun S => f S - condMean r J f S) ≤
      max (Real.sqrt k * (ε / q0) / c)
        (max ((W * (8 * ε / q0)) ^ (1 / C)) ((2 * W / n) ^ (1 / C))) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hr hrn.le)
  have hV : 0 ≤ max (Real.sqrt k * (ε / q0) / c)
        (max ((W * (8 * ε / q0)) ^ (1 / C)) ((2 * W / n) ^ (1 / C))) :=
    le_max_of_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hε0 hq0.le)) hc.le)
  refine normSq_sub_condMean_le J f hV ?_ hrn.le
  intro x hx hxr hcpos
  have hxJ : x.card ≤ J.card := Finset.card_le_card hx
  have hqdef : q0 * (Nat.choose n r : ℝ) ≤
      (Nat.choose (n - J.card) (r - x.card) : ℝ) := by
    have := hdens x hx
    rwa [card_fiber J x hx hxr] at this
  have hr' : 0 < r - x.card := by omega
  have hrn' : r - x.card < n - J.card := by omega
  have hn' : 0 < n - J.card := by omega
  have hn'R : (0 : ℝ) < ((n - J.card : ℕ) : ℝ) := by exact_mod_cast hn'
  have hr'R : ((r - x.card : ℕ) : ℝ) = (r : ℝ) - x.card := by
    rw [Nat.cast_sub hxr]
  have hn'R' : ((n - J.card : ℕ) : ℝ) = (n : ℝ) - J.card := by
    rw [Nat.cast_sub (by omega)]
  have hxJR : (x.card : ℝ) ≤ J.card := by exact_mod_cast hxJ
  have hJM : (J.card : ℝ) ≤ M := by exact_mod_cast hJ
  have hM1R : 2 * (M : ℝ) ≤ r := by exact_mod_cast hM1
  have hM2R : 4 * (M : ℝ) ≤ n := by exact_mod_cast hM2
  have hrp : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hlo : p / 2 ≤ ((r - x.card : ℕ) : ℝ) / ((n - J.card : ℕ) : ℝ) := by
    rw [le_div_iff₀ hn'R, hr'R, hn'R']
    nlinarith [Nat.cast_nonneg (α := ℝ) x.card, Nat.cast_nonneg (α := ℝ) J.card]
  have hhi : ((r - x.card : ℕ) : ℝ) / ((n - J.card : ℕ) : ℝ) ≤ 1 - p / 2 := by
    rw [div_le_iff₀ hn'R, hr'R, hn'R']
    nlinarith [Nat.cast_nonneg (α := ℝ) x.card, Nat.cast_nonneg (α := ℝ) J.card]
  set g := restrictFn J x hx hxr f with hg
  have hg_pm : IsPlusMinusOne g := restrict_pm J x hx hxr hf
  have hinfl := restrict_sliceInfluence_le J x hx hxr hrn'.le hrn.le f hq0
    (by linarith : (0 : ℝ) ≤ 8 * ε) hqdef hpair k
  have htail := restrict_tail_le J x hx hxr hr hrn hr' hrn' f hq0 hqdef k
  have hA : sliceNormSq (highPart k g) ≤ ε / q0 :=
    htail.trans (div_le_div_of_nonneg_right hε hq0.le)
  have hτ0 : (0 : ℝ) ≤ 8 * ε / q0 := by positivity
  have hmain := var_le_of_bourgain hn' hc hC hW hk
    (fun g' hg' hv τ hτ h1 h2 => hBour hrn'.le hn' hlo hhi g' hg' hv τ hτ h1 h2) hg_pm hτ0 hinfl hA
  refine hmain.trans ?_
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [div_le_div_iff₀ hn'R hnR]
  rw [hn'R']
  have h2J : (J.card : ℝ) * 2 ≤ n := by linarith
  nlinarith [mul_nonneg hW.le (sub_nonneg.2 h2J)]

end

end Applications

end

end Invariance.FKMW
