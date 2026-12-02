import Invariance.FKMW.Applications.HarmonicProjection.Main
import Invariance.FKMW.Theorem.Complement
import Boolean.Polynomial.OneSub

/-!
# Theorem 4.3 (harmonic projection) for every `p ∈ (0,1)`

`harmonic_projection` (Theorem 4.3 of Filmus–Kindler–Mossel–Wimmer) is stated, like the paper
(`d ≤ pn ≤ n/2`), for `p ≤ 1/2`. The complement symmetry `x ↦ 1 - x`, `r ↦ n - r` removes that
restriction:

* `harmonicProjectionFn_oneSub`: the harmonic projection of `F(1 - x)` onto the slice
  `([n] choose n-r)` is `f̃(1 - x)` (`harmonicExtension_complFun`);
* `endpointNormSq_comp_oneSub`: `‖G(1 - ·)‖_{π_{1-p}} = ‖G‖_{π_p}` for both `π ∈ {μ_p, 𝒢_p}`
  (bit flip on the cube, `z ↦ -z` on Gaussian space);
* `p(1-p)` and the conditions `d ≤ r`, `d ≤ n - r` are symmetric.

`harmonic_projection_all_p` is then `harmonic_projection` with `p ≤ 1/2` replaced by `p < 1`, with
the same absolute constant.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Boolean Slice

open scoped BigOperators

noncomputable section

open Invariance.FKMW

variable {n : ℕ}

/-- The slice restriction of `F(1 - x)` to `([n] choose n-r)` is the complement of that of `F`. -/
lemma sliceRestrict_oneSub {r : ℕ} (hrn : r ≤ n) (F : MultilinearPoly n) :
    sliceRestrict (r := n - r) (MultilinearPoly.oneSub F) =
      Slice.complFun (n := n) (m := r) hrn (sliceRestrict (r := r) F) := by
  funext T
  unfold sliceRestrict Slice.complFun
  rw [MultilinearPoly.eval_oneSub]
  congr 1
  funext i
  by_cases hi : i ∈ T.1 <;> simp [Slice.complInv, hi]

/-- The harmonic projection of `F(1 - x)` onto `([n] choose n-r)` is `f̃(1 - x)`. -/
lemma harmonicProjectionFn_oneSub {r : ℕ} (hrn : r ≤ n) (F : MultilinearPoly n)
    (x : Fin n → ℝ) :
    harmonicProjectionFn (n - r) (MultilinearPoly.oneSub F) x =
      harmonicProjectionFn r F (fun i => 1 - x i) := by
  unfold harmonicProjectionFn
  rw [sliceRestrict_oneSub hrn F]
  exact harmonicExtension_complFun hrn _ x

/-- `‖G(1 - ·)‖²_{π_{1-p}} = ‖G‖²_{π_p}` for both endpoints. -/
lemma endpointNormSq_comp_oneSub (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) :
    endpointNormSq n ep (1 - p) (fun x => G (fun i => 1 - x i)) = endpointNormSq n ep p G := by
  cases ep with
  | cube =>
    simp only [endpointNormSq]
    rw [← cubeMeanP_sq_eq_cubeL2Sq, ← cubeMeanP_sq_eq_cubeL2Sq,
      cubeMeanP_boolCompl n p (fun b => G (fun i => if b i then 1 else 0) ^ 2)]
    unfold cubeMeanP
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : (fun i => 1 - (if b i then (1 : ℝ) else 0)) =
        fun i => if boolCompl b i then 1 else 0 := by
      funext i
      cases h : b i <;> simp [boolCompl, h]
    simp only [hb]
  | gaussian =>
    simp only [endpointNormSq, gaussianMeanP]
    have hs : Real.sqrt ((1 - p) * (1 - (1 - p))) = Real.sqrt (p * (1 - p)) := by
      congr 1; ring
    rw [hs]
    rw [← gaussianMean_comp_neg n (fun z => G (fun i => p + Real.sqrt (p * (1 - p)) * z i) ^ 2)]
    congr 1
    funext z
    congr 2
    funext i
    ring

/-- **Theorem 4.3 for every `p ∈ (0,1)`** (both endpoints). There is an absolute `C > 0` such
that for `p = r/n ∈ (0,1)`, a multilinear `F` depending only on a set of `d` coordinates, with
`d ≤ min(r, n-r)` and `n ≥ d²2^d/(p(1-p))`, the harmonic projection `f̃` of `F` satisfies
`‖F - f̃‖²_π ≤ C · d²2^d/(p(1-p)n) · ‖F‖²_π` for `π ∈ {μ_p, 𝒢_p}`. -/
theorem harmonic_projection_all_p :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, 0 < n → r ≤ n → d ≤ r → d ≤ n - r →
      ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p < 1 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      ∀ ep : Endpoint,
        endpointNormSq n ep p (fun x => F.eval x - harmonicProjectionFn r F x) ≤
          C * ((d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) * n)) *
            endpointNormSq n ep p F.eval := by
  obtain ⟨C, hC, h⟩ := harmonic_projection
  refine ⟨C, hC, ?_⟩
  intro n r d hn hrn hd hd' p hp hp0 hp1 hnl F coords hcoords hdep ep
  rcases le_or_gt p (1 / 2) with hhalf | hhalf
  · exact h hn hrn hd hd' p hp hp0 hhalf hnl F coords hcoords hdep ep
  -- `p > 1/2`: pass to `1 - p = (n-r)/n` and `F(1 - x)`
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : 1 - p = ((n - r : ℕ) : ℝ) / n := by
    rw [hp, Nat.cast_sub hrn]; field_simp
  have hq : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  set F' := MultilinearPoly.oneSub F with hF'
  have hdep' : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F'.eval x = F'.eval y := by
    intro x y hxy
    rw [hF', MultilinearPoly.eval_oneSub, MultilinearPoly.eval_oneSub]
    exact hdep _ _ fun i hi => by rw [hxy i hi]
  have hd2 : d ≤ n - (n - r) := by omega
  have key := h hn (Nat.sub_le n r) hd' hd2 (1 - p) hp' (by linarith) (by linarith)
    (by rw [hq]; exact hnl) F' coords hcoords hdep' ep
  rw [hq] at key
  have e1 : (fun x => F'.eval x - harmonicProjectionFn (n - r) F' x) =
      fun x => (fun y => F.eval y - harmonicProjectionFn r F y) (fun i => 1 - x i) := by
    funext x
    rw [hF', MultilinearPoly.eval_oneSub, harmonicProjectionFn_oneSub hrn]
  have e2 : F'.eval = fun x => F.eval (fun i => 1 - x i) := by
    funext x; rw [hF', MultilinearPoly.eval_oneSub]
  have k1 := endpointNormSq_comp_oneSub ep p (fun y => F.eval y - harmonicProjectionFn r F y)
  have k2 := endpointNormSq_comp_oneSub ep p F.eval
  rw [e1, e2] at key
  beta_reduce at key k1 k2
  rw [k1, k2] at key
  exact key

end

end Applications

end

end Invariance.FKMW
