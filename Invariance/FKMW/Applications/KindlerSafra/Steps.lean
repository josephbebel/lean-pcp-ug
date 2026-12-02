import Invariance.FKMW.Applications.KindlerSafra.Cond
import Invariance.FKMW.Applications.Intersecting.MeasuresClose

/-!
# Steps of the Kindler–Safra proof

Quantitative steps of the proof of Theorem 8.5 (Kindler–Safra on the slice) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*:

* `var_le_of_bourgain`: a Bourgain-type tail bound turns small low-degree influences and a small
  tail into a variance bound;
* `restrict_sliceInfluence_le`, `restrict_tail_le`: influences and tail mass of a restriction `g_x`
  to a cylinder are at most those of `f` divided by the density `q` of the cylinder;
* `fiber_density_lower`: every cylinder of `J` has density at least `p^M/2` when `p ≤ 1/2`;
* `signRound` and its properties: rounding a function to `±1`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators
open Invariance.FKMW

noncomputable section

section Bourgain

/-- The Bourgain step. Assume `hB`, a Bourgain-type bound on `Slice n' r'`: a `±1` function `g`
with `Var[g] > 0` whose degree-`≤ k` part has all influences at most `τ`, with
`τ ≤ W⁻¹ Var[g]^C` and `n' ≥ W/Var[g]^C`, has `‖g^{>k}‖² ≥ c Var[g]/√k`. Then a `±1` function
whose degree-`≤ k` part has influences at most `τ` and with `‖g^{>k}‖² ≤ A` satisfies
`Var[g] ≤ max(√k A/c, (Wτ)^{1/C}, (W/n')^{1/C})`. -/
lemma var_le_of_bourgain {n' r' : ℕ} (hn' : 0 < n') {c C W : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hW : 0 < W) {k : ℕ} (hk : 0 < k)
    (hB : ∀ g : Slice n' r' → ℝ, IsPlusMinusOne g → 0 < sliceVar g → ∀ τ : ℝ,
      (∀ i : Fin n', sliceInfluence (lowPart k g) i ≤ τ) → τ ≤ W⁻¹ * sliceVar g ^ C →
      W / sliceVar g ^ C ≤ (n' : ℝ) →
      c * (sliceVar g / Real.sqrt k) ≤ sliceNormSq (highPart k g))
    {g : Slice n' r' → ℝ} (hg : IsPlusMinusOne g) {τ A : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ i, sliceInfluence (lowPart k g) i ≤ τ) (hA : sliceNormSq (highPart k g) ≤ A) :
    sliceVar g ≤ max (Real.sqrt k * A / c) (max ((W * τ) ^ (1 / C)) ((W / n') ^ (1 / C))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hcon
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h2
  set V := sliceVar g with hVdef
  have hV : 0 < V := lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) h2
  have hn'R : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hVC : 0 < V ^ C := Real.rpow_pos_of_pos hV C
  have hinv : (1 / C) = C⁻¹ := one_div C
  have e1 : W * τ < V ^ C := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h2 hC
    rwa [hinv, Real.rpow_inv_rpow (by positivity) hC.ne'] at this
  have e2 : W / n' < V ^ C := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h3 hC
    rwa [hinv, Real.rpow_inv_rpow (by positivity) hC.ne'] at this
  have hτ' : τ ≤ W⁻¹ * V ^ C := by
    rw [← div_eq_inv_mul, le_div_iff₀ hW]; linarith
  have hn'' : W / V ^ C ≤ n' := by
    rw [div_le_iff₀ hVC]
    have := (div_lt_iff₀ hn'R).1 e2
    linarith
  have hb := hB g hg hV τ hτ hτ' hn''
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have : A < c * (V / Real.sqrt k) := by
    have h4 : Real.sqrt k * A < c * V := by
      have := (div_lt_iff₀ hc).1 h1
      linarith
    rw [← mul_div_assoc, lt_div_iff₀ hsk]
    linarith
  linarith

end Bourgain

section RestrictData

variable {n r : ℕ}

lemma restrict_pm (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r) {f : Slice n r → ℝ}
    (hf : IsPlusMinusOne f) : IsPlusMinusOne (restrictFn J x hx hxr f) :=
  fun T => hf _

/-- Influences of the low-degree part of a restriction: if the cylinder of `x` has density at
least `q` and `Inf_{ij}[f] ≤ B` for all `i, j ∉ J`, then every single-coordinate influence of
`(g_x)^{≤k}` is at most `B/q`. -/
lemma restrict_sliceInfluence_le (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (hrn' : r - x.card ≤ n - J.card) (hrn : r ≤ n) (f : Slice n r → ℝ) {q B : ℝ} (hq : 0 < q)
    (hB0 : 0 ≤ B)
    (hqdef : q * (Nat.choose n r : ℝ) ≤ (Nat.choose (n - J.card) (r - x.card) : ℝ))
    (hB : ∀ i j : Fin n, i ∉ J → j ∉ J → pairwiseSliceInfluence f i j ≤ B) (k : ℕ)
    (i' : Fin (n - J.card)) :
    sliceInfluence (lowPart k (restrictFn J x hx hxr f)) i' ≤ B / q := by
  classical
  set g := restrictFn J x hx hxr f with hg
  have hcpos : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos hrn
  have hc'pos : (0 : ℝ) < Nat.choose (n - J.card) (r - x.card) :=
    lt_of_lt_of_le (mul_pos hq hcpos) hqdef
  have hpair : ∀ j' : Fin (n - J.card), pairwiseSliceInfluence g i' j' ≤ B / q := by
    intro j'
    have h1 := pairwise_restrict_le J x hx hxr f i' j'
    have h2 := hB (compEmb J i') (compEmb J j') (compEmb_not_mem J _) (compEmb_not_mem J _)
    have h3 : (Nat.choose (n - J.card) (r - x.card) : ℝ) * pairwiseSliceInfluence g i' j' ≤
        (Nat.choose n r : ℝ) * B :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hcpos.le)
    rw [le_div_iff₀ hq]
    have h4 : q * (Nat.choose n r : ℝ) * pairwiseSliceInfluence g i' j' ≤
        (Nat.choose (n - J.card) (r - x.card) : ℝ) * pairwiseSliceInfluence g i' j' :=
      mul_le_mul_of_nonneg_right hqdef (pairwise_nonneg' g i' j')
    nlinarith [mul_pos hq hcpos]
  have hlow : ∀ j', pairwiseSliceInfluence (lowPart k g) i' j' ≤ B / q := fun j' =>
    ((pairwiseInfluence_lowPart_le hrn' k g i' j').1).trans (hpair j')
  unfold sliceInfluence
  have hsum : ∑ j' : Fin (n - J.card), pairwiseSliceInfluence (lowPart k g) i' j' ≤
      (n - J.card : ℕ) * (B / q) := by
    calc _ ≤ ∑ _j' : Fin (n - J.card), B / q := Finset.sum_le_sum fun j' _ => hlow j'
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (n - J.card) with h0 | hpos
  · exact absurd i'.2 (by omega)
  · have hposR : (0 : ℝ) < (n - J.card : ℕ) := by exact_mod_cast hpos
    calc (1 / ((n - J.card : ℕ) : ℝ)) * ∑ j', pairwiseSliceInfluence (lowPart k g) i' j'
        ≤ (1 / ((n - J.card : ℕ) : ℝ)) * (((n - J.card : ℕ) : ℝ) * (B / q)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B / q := by field_simp

/-- Tail mass of a restriction: if the cylinder of `x` has density at least `q`, then
`‖(g_x)^{>k}‖² ≤ ‖f^{>k}‖²/q`. -/
lemma restrict_tail_le (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (hr : 0 < r) (hrn : r < n) (hr' : 0 < r - x.card) (hrn' : r - x.card < n - J.card)
    (f : Slice n r → ℝ) {q : ℝ} (hq : 0 < q)
    (hqdef : q * (Nat.choose n r : ℝ) ≤ (Nat.choose (n - J.card) (r - x.card) : ℝ)) (k : ℕ) :
    sliceNormSq (highPart k (restrictFn J x hx hxr f)) ≤ sliceNormSq (highPart k f) / q := by
  classical
  set g := restrictFn J x hx hxr f with hg
  set G := restrictFn J x hx hxr (lowPart k f) with hG
  set D := restrictFn J x hx hxr (highPart k f) with hD
  have hcpos : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos hrn.le
  have hdegG : HasDegreeAtMost k G :=
    hasDegreeAtMost_restrict J x hx hxr hr hrn hr' hrn' (k := k) (F := lowPart k f)
      (fun s hs => degreeProj_lowPart_of_gt hr hrn k f s hs)
  have hgDG : g = fun T => D T + G T := by
    funext T
    simp [hg, hD, hG, restrictFn, highPart]
  have hhi : highPart k g = highPart k D := by
    rw [hgDG, highPart_add hr' hrn' k D G, highPart_eq_zero_of_degree_le hr' hrn' k G hdegG]
    funext T; simp
  rw [hhi]
  refine (highPart_contraction hr' hrn' k D).trans ?_
  have h1 := normSq_restrict_le J x hx hxr (highPart k f)
  rw [le_div_iff₀ hq]
  have h2 : 0 ≤ sliceNormSq D := by
    unfold sliceNormSq; exact avg_nonneg' fun S => sq_nonneg _
  have h3 : 0 ≤ sliceNormSq (highPart k f) := by
    unfold sliceNormSq; exact avg_nonneg' fun S => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hqdef h2, mul_pos hq hcpos]

end RestrictData

section Density

variable {n r : ℕ}

lemma avg_indicator_fiber (hrn : r ≤ n) (J x : Finset (Fin n)) :
    avg (fun S : Slice n r => if S.1 ∩ J = x then (1 : ℝ) else 0) =
      ((fiber r J x).card : ℝ) / (Nat.choose n r : ℝ) := by
  classical
  have h := card_mul_avg (fun S : Slice n r => if S.1 ∩ J = x then (1 : ℝ) else 0)
  rw [Finset.sum_boole, card_slice_real] at h
  have hc : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos hrn
  rw [eq_div_iff hc.ne', mul_comm]
  exact h.trans (by simp [fiber])

lemma fiber_density (hn : 0 < n) (hrn : r ≤ n) {p : ℝ} (hp : p = (r : ℝ) / n) (hp0 : 0 < p)
    (hp1 : p < 1) (J x : Finset (Fin n)) (hx : x ⊆ J)
    (hJ : (J.card : ℝ) ^ 2 ≤ p * (1 - p) * n) :
    (p ^ x.card * (1 - p) ^ (J.card - x.card) / 2) * (Nat.choose n r : ℝ) ≤
      ((fiber r J x).card : ℝ) := by
  classical
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hJn : J.card ^ 2 ≤ n := by
    have : (J.card : ℝ) ^ 2 ≤ n := by
      have : p * (1 - p) ≤ 1 := by nlinarith
      nlinarith
    exact_mod_cast this
  have h := measures_close_pattern (r := r) hn hp hp0 hp1 (coords := J) (B := x) hx hJn
  rw [avg_indicator_fiber hrn] at h
  set μ := p ^ x.card * (1 - p) ^ (J.card - x.card) with hμ
  have hμ0 : 0 ≤ μ := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hcoef : ((J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcpos : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos hrn
  have hlow : μ - (1 / 2) * μ ≤ ((fiber r J x).card : ℝ) / (Nat.choose n r : ℝ) := by
    have h2 := (abs_le.1 h).2
    have h3 := (abs_le.1 h).1
    have h4 : ((J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) * μ ≤ (1 / 2) * μ :=
      mul_le_mul_of_nonneg_right hcoef hμ0
    linarith
  rw [le_div_iff₀ hcpos] at hlow
  nlinarith

lemma pow_lower_of_le_half {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) {b c M : ℕ}
    (hbc : b + c ≤ M) : p ^ M ≤ p ^ b * (1 - p) ^ c := by
  have h1 : p ^ c ≤ (1 - p) ^ c := pow_le_pow_left₀ hp0.le (by linarith) c
  have h2 : p ^ M ≤ p ^ (b + c) := pow_le_pow_of_le_one hp0.le (by linarith) hbc
  calc p ^ M ≤ p ^ (b + c) := h2
    _ = p ^ b * p ^ c := pow_add _ _ _
    _ ≤ p ^ b * (1 - p) ^ c := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Density of every cylinder of `J`, `|J| ≤ M`, when `p ≤ 1/2` and `M² ≤ p(1-p)n`: each
`{S : S ∩ J = x}`, `x ⊆ J`, has at least `(p^M/2) C(n,r)` elements. -/
lemma fiber_density_lower (hn : 0 < n) (hrn : r ≤ n) {p : ℝ} (hp : p = (r : ℝ) / n) (hp0 : 0 < p)
    (hp12 : p ≤ 1 / 2) {M : ℕ} (J : Finset (Fin n)) (hJ : J.card ≤ M)
    (hreg : (M : ℝ) ^ 2 ≤ p * (1 - p) * n) (x : Finset (Fin n)) (hx : x ⊆ J) :
    (p ^ M / 2) * (Nat.choose n r : ℝ) ≤ ((fiber r J x).card : ℝ) := by
  have hp1 : p < 1 := by linarith
  have hJM : (J.card : ℝ) ^ 2 ≤ p * (1 - p) * n := by
    have : (J.card : ℝ) ≤ M := by exact_mod_cast hJ
    have h0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    nlinarith
  refine le_trans ?_ (fiber_density hn hrn hp hp0 hp1 J x hx hJM)
  have hxJ : x.card ≤ J.card := Finset.card_le_card hx
  have := pow_lower_of_le_half hp0 hp12 (b := x.card) (c := J.card - x.card) (M := M) (by omega)
  have hc : (0 : ℝ) ≤ Nat.choose n r := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by linarith) hc

end Density

section Round

variable {n r : ℕ}

/-- Rounding to `±1`: `1` where `g ≥ 0`, `-1` elsewhere. -/
def signRound (g : Slice n r → ℝ) : Slice n r → ℝ := fun S => if 0 ≤ g S then 1 else -1

lemma signRound_pm (g : Slice n r → ℝ) : IsPlusMinusOne (signRound g) := by
  intro S; unfold signRound; split_ifs <;> simp

lemma signRound_dependsOnInter {J : Finset (Fin n)} {g : Slice n r → ℝ}
    (hg : DependsOnInter J g) : DependsOnInter J (signRound g) := by
  intro S T h; unfold signRound; rw [hg S T h]

lemma sq_sub_signRound_le {f : Slice n r → ℝ} (hf : IsPlusMinusOne f) (g : Slice n r → ℝ)
    (S : Slice n r) : (f S - signRound g S) ^ 2 ≤ 4 * (f S - g S) ^ 2 := by
  unfold signRound
  rcases hf S with h | h <;> rw [h] <;> split_ifs with hg <;> nlinarith [sq_nonneg (g S)]

lemma sliceDependsOn_of_dependsOnInter {J : Finset (Fin n)} {h : Slice n r → ℝ}
    (hd : DependsOnInter J h) : SliceDependsOn J h := by
  classical
  intro σ hσ S
  apply hd
  ext a
  simp only [Finset.mem_inter, permOnSlice_mem]
  constructor
  · rintro ⟨h1, h2⟩
    have : σ⁻¹ a = a := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hσ a h2).symm
    rw [this] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have : σ⁻¹ a = a := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hσ a h2).symm
    rw [this]
    exact ⟨h1, h2⟩

end Round

end

end Applications

end

end Invariance.FKMW
