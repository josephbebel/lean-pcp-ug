import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
import Invariance.FKMW.SliceToCube.Telescope
import Slice.Johnson.DegreeProjEquivariant
import Slice.PermAction
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-! # Slice-to-cube influence transfer

Comparisons between influences of a function `f` on the `r`-slice and influences of its harmonic
extension on the `p`-biased cube, `p = r/n`, for `f` of degree at most `d`:
* the cube swap-influence of coordinates `i, j` is at most `(1 + 4d²/(p(1-p)n))` times the slice
  pairwise influence (`cubeSwapInfluenceBool_harmonicExtensionBool_le_mul_pairwiseSliceInfluence`),
  and likewise for the averaged influence of `i`
  (`cubeSliceInfluenceBool_harmonicExtensionBool_le_mul_sliceInfluence`);
* on a p-like `ℓ`-slice, the derivative energy `E_S[1_{i ∉ S} (∂ᵢ P(1_S))²]` at a fixed coordinate
  `i` is `O_p(d)` (`slice_influence_approx_cube_harmonicExtension`).
The swap comparisons use the permutation action on slices (`Slice.PermAction`) and the L²
comparison `harmonicExtension_norm_cube_comparable`.
-/

/-! ### Pairwise influence via the transposition action -/


/-- The pairwise slice influence of `f` at `i, j` is `avg_S (f(S) - f(σ • S))²` for the
transposition `σ = swap i j` acting on slices.

The slice `σ • S` agrees with the swap step of `pairwiseSliceInfluence` when exactly one of `i, j`
is in `S`, and equals `S` otherwise. -/
lemma pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (n := n) (r := r) f i j =
      avg (fun S : Slice n r => (f S - f ((Equiv.swap i j) • S)) ^ (2 : ℕ)) := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  unfold pairwiseSliceInfluence
  congr 1
  funext S
  by_cases h₁ : i ∈ S.val ∧ j ∉ S.val
  · have hi : i ∈ S.val := h₁.1
    have hj : j ∉ S.val := h₁.2
    have hij : i ≠ j := by
      intro h
      subst h
      exact hj hi
    have hswap : (Equiv.swap i j) • S = Slice.swap S i hi j hj := by
      ext x
      by_cases hx_i : x = i
      · subst hx_i
        -- `i` leaves the set under the transposition.
        simp [_root_.Slice.permOnSlice_mem, Slice.swap, hi, hj, hij]
      · by_cases hx_j : x = j
        · subst hx_j
          -- `j` enters the set under the transposition.
          simp [_root_.Slice.permOnSlice_mem, Slice.swap, hi, hj]
        · -- Other coordinates are fixed by the transposition.
          have hfix : Equiv.swap i j x = x := by
            simpa [Equiv.swap_apply_def] using (Equiv.swap_apply_of_ne_of_ne hx_i hx_j)
          simp [_root_.Slice.permOnSlice_mem, Slice.swap, hx_i, hx_j, hfix]
    simp [h₁, hswap]
  · by_cases h₂ : j ∈ S.val ∧ i ∉ S.val
    · have hj : j ∈ S.val := h₂.1
      have hi : i ∉ S.val := h₂.2
      have hij : i ≠ j := by
        intro h
        subst h
        exact hi hj
      have hswap : (Equiv.swap i j) • S = Slice.swap S j hj i hi := by
        ext x
        by_cases hx_i : x = i
        · subst hx_i
          simp [_root_.Slice.permOnSlice_mem, Slice.swap, hi, hj, hij]
        · by_cases hx_j : x = j
          · subst hx_j
            simp [_root_.Slice.permOnSlice_mem, Slice.swap, hi, hj, hx_i]
          · have hfix : Equiv.swap i j x = x := by
              simpa [Equiv.swap_apply_def] using (Equiv.swap_apply_of_ne_of_ne hx_i hx_j)
            simp [_root_.Slice.permOnSlice_mem, Slice.swap, hx_i, hx_j, hfix]
      simp [h₂, hswap]
    · -- If neither asymmetric membership case holds, then `swap i j` fixes the slice.
      have hsame : (i ∈ S.val ↔ j ∈ S.val) := by
        constructor
        · intro hi
          by_contra hj
          exact h₁ ⟨hi, hj⟩
        · intro hj
          by_contra hi
          exact h₂ ⟨hj, hi⟩
      have hfixSlice : (Equiv.swap i j) • S = S := by
        ext x
        by_cases hx_i : x = i
        · subst hx_i
          -- `i ∈ swap • S` iff `j ∈ S`.
          simpa [_root_.Slice.permOnSlice_mem] using hsame.symm
        · by_cases hx_j : x = j
          · subst hx_j
            -- `j ∈ swap • S` iff `i ∈ S`.
            simpa [_root_.Slice.permOnSlice_mem] using hsame
          · have hfix : Equiv.swap i j x = x := by
              simpa [Equiv.swap_apply_def] using (Equiv.swap_apply_of_ne_of_ne hx_i hx_j)
            simp [_root_.Slice.permOnSlice_mem, hfix]
      -- The integrand is `0` on both sides.
      simp [h₁, h₂, hfixSlice]

/-!
### Slice-to-cube swap-influence transfer

The cube swap-influence of `harmonicExtensionBool f` is compared with the slice pairwise influence
of `f`, by the L² comparison `harmonicExtension_norm_cube_comparable` applied to the slice function
`g = f - (swap i j) · f`, whose harmonic extension is the swap difference on the cube.
-/

/-- Composing `boolToReal x` with a permutation is `boolToReal` of the permuted vector. -/
lemma boolToReal_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (fun t => boolToReal x (σ t)) = boolToReal (fun t => x (σ t)) := by
  funext t
  simp [boolToReal]

/-- For `f` on the `r`-slice of degree at most `d` (with `d ≤ min(r, n-r)`), `p = r/n ∈ (0, 1)` and
`n ≥ d²/(p(1-p))`, the `p`-biased cube swap-influence of the harmonic extension at `i, j` is at
most `(1 + 4d²/(p(1-p)n))` times the slice pairwise influence `pairwiseSliceInfluence f i j`. -/
lemma cubeSwapInfluenceBool_harmonicExtensionBool_le_mul_pairwiseSliceInfluence
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : n ≥ d ^ 2 / (p * (1 - p)))
    (i j : Fin n) :
    MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j ≤
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
        pairwiseSliceInfluence (n := n) (r := r) f i j := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) :=
    (Fintype.card_pos_iff.1 (card_slice_pos (n := n) (m := r) hrn))
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let g : Slice n r → ℝ := f + (-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f

  have hdeg_g : ∀ s : ℕ, d < s → degreeProj s g = 0 := by
    intro s hs
    -- `degreeProj` is linear and commutes with `permAct`.
    have hperm :
        degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) =
          _root_.Slice.permAct (m := n) (k := r) σ (degreeProj s f) := by
      simpa using (degreeProj_permAct (m := n) (k := r) (σ := σ) s f)
    have hproj_perm : degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) = 0 := by
      -- `degreeProj s f = 0` by hypothesis, and `permAct` preserves it.
      calc
        degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f)
            = _root_.Slice.permAct (m := n) (k := r) σ (degreeProj s f) := hperm
        _ = _root_.Slice.permAct (m := n) (k := r) σ 0 := by simp [hdeg s hs]
        _ = 0 := by
            funext S
            simp [_root_.Slice.permAct]
    have hproj_perm_smul :
        degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) = 0 := by
      calc
        degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f)
            = (-1 : ℝ) • degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) := by
                simpa using
                  (degreeProj_map_smul (n := n) (r := r) (d := s) (-1 : ℝ)
                    (_root_.Slice.permAct (m := n) (k := r) σ f))
        _ = (-1 : ℝ) • 0 := by simp [hproj_perm]
        _ = 0 := by simp
    -- `g = f + (-1) • permAct σ f`
    have hproj_add :
        degreeProj s g =
          degreeProj s f +
            degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa [g] using (degreeProj_map_add (n := n) (r := r) (d := s) f
        ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f))
    calc
      degreeProj s g
          = degreeProj s f +
              degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := hproj_add
      _ = 0 := by
          rw [hdeg s hs, hproj_perm_smul]
          simp

  -- The harmonic extension of `g` is the swap difference on the cube.
  have hcube_fun :
      harmonicExtensionBool (n := n) (r := r) g =
        fun x : Fin n → Bool =>
          harmonicExtensionBool (n := n) (r := r) f x -
            harmonicExtensionBool (n := n) (r := r) f (fun t => x (σ t)) := by
    -- Linearity and `harmonicExtension_permAct`.
    have hhrn : r ≤ n := hrn
    funext x
    have hhe_add :
        harmonicExtension (n := n) (r := r) g =
          harmonicExtension (n := n) (r := r) f +
            harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa [g] using
        (harmonicExtension_add (n := n) (r := r) hhrn f
          ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f))
    have hhe_smul :
        harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) =
          (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa using
        (harmonicExtension_smul (n := n) (r := r) hhrn (-1 : ℝ)
          (_root_.Slice.permAct (m := n) (k := r) σ f))
    have hperm :
        harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) =
          fun y => harmonicExtension (n := n) (r := r) f (fun t => y (σ t)) := by
      simpa using harmonicExtension_permAct (n := n) (r := r) hhrn σ f
    have :
        harmonicExtension (n := n) (r := r) g (boolToReal x) =
          harmonicExtension (n := n) (r := r) f (boolToReal x) +
            (-1 : ℝ) *
              harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) (boolToReal x) := by
      have hhe_lin :
          harmonicExtension (n := n) (r := r) g =
            harmonicExtension (n := n) (r := r) f +
              (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
        calc
          harmonicExtension (n := n) (r := r) g
              =
            harmonicExtension (n := n) (r := r) f +
              harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := hhe_add
          _ =
            harmonicExtension (n := n) (r := r) f +
              (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
                rw [hhe_smul]
      have hval := congrArg (fun F => F (boolToReal x)) hhe_lin
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hval
    simp [harmonicExtensionBool, this, hperm, boolToReal_comp_perm, sub_eq_add_neg]

  -- L² comparison for `g`.
  have hd_g : d ≤ harmonicExtensionDegree g := by
    simpa [harmonicExtensionDegree] using hd
  have hcomp :=
    harmonicExtension_norm_cube_comparable (n := n) (r := r) (f := g) (d := d)
      hd_g hdeg_g (p := p) hp (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large

  -- `cubeSwapInfluenceBool` is exactly the cube L2 square of the swap-difference.
  have hcube_id :
      MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j =
        cubeL2Sq n p (harmonicExtensionBool (n := n) (r := r) g) := by
    classical
    unfold MultilinearPoly.cubeSwapInfluenceBool MultilinearPoly.swapFn
    have hfun :
        (fun x : Fin n → Bool =>
            harmonicExtensionBool (n := n) (r := r) f x -
              harmonicExtensionBool (n := n) (r := r) f (MultilinearPoly.swapBool (n := n) i j x))
          =
        harmonicExtensionBool (n := n) (r := r) g := by
      funext x
      simp [MultilinearPoly.swapBool, MultilinearPoly.permuteBool, hcube_fun, σ,
        sub_eq_add_neg]
    rw [hfun]

  have hslice_id :
      avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) = pairwiseSliceInfluence (n := n) (r := r) f i j := by
    -- `g S = f S - f (σ • S)` by definition (`σ⁻¹ = σ` for a swap).
    have hg : ∀ S : Slice n r, g S = f S - f (σ • S) := by
      intro S
      -- `permAct` uses `permOnSlice σ⁻¹`, and `σ⁻¹ = σ` for a transposition.
      simp [g, _root_.Slice.permAct, σ, sub_eq_add_neg]
    have h1 :
        avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) =
          avg (fun S : Slice n r => (f S - f (σ • S)) ^ (2 : ℕ)) := by
      congr 1
      funext S
      simp [hg S]
    -- The pairwise influence is this average for the transposition `σ`.
    simpa [h1] using
      (pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq (n := n) (r := r) f i j).symm

  have hδ_nonneg : 0 ≤ (4 * (d ^ 2 / (p * (1 - p) * n))) := by
    have : 0 ≤ (d ^ 2 : ℝ) := by positivity
    have : 0 ≤ p * (1 - p) * n := by
      have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
      have : 0 ≤ p * (1 - p) := mul_nonneg (le_of_lt hp_pos) (le_of_lt hp1_pos)
      exact mul_nonneg this (Nat.cast_nonneg n)
    positivity
  have hslice_nonneg : 0 ≤ avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) := by
    exact avg_nonneg (fun S => by positivity)
  -- From `|slice - cube| ≤ δ · slice`, `cube ≤ (1 + δ) · slice`.
  have hcub_le :
      cubeL2Sq n p (harmonicExtensionBool (n := n) (r := r) g) ≤
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
          avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) := by
    let δ : ℝ := 4 * ((d : ℝ) * (d : ℝ) / (p * (1 - p) * n))
    have habs :
        |avg (fun S : Slice n r => g S * g S) -
            cubeL2Sq n p (fun x => harmonicExtension g (fun i => if x i then 1 else 0))|
          ≤ δ * avg (fun S : Slice n r => g S * g S) := by
      simpa [δ, pow_two] using hcomp
    have hineq := abs_sub_le_iff.mp habs
    have hcub_le' :
        cubeL2Sq n p (fun x => harmonicExtension g (boolToReal x)) ≤
          avg (fun S : Slice n r => g S * g S) + δ * avg (fun S : Slice n r => g S * g S) := by
      show cubeL2Sq n p (fun x => harmonicExtension g (fun i => if x i then 1 else 0)) ≤ _
      linarith [hineq.2]
    have hcub_le'' :
        cubeL2Sq n p (harmonicExtensionBool (n := n) (r := r) g) ≤
          avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) +
            δ * avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) := by
      simpa [harmonicExtensionBool, boolToReal, cubeL2Sq, pow_two, mul_assoc, mul_left_comm, mul_comm,
        add_assoc, add_left_comm, add_comm] using hcub_le'
    have hcub_le''' :
        cubeL2Sq n p (harmonicExtensionBool (n := n) (r := r) g) ≤
          (1 + δ) * avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) := by
      simpa [mul_add, add_mul, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
        using hcub_le''
    have : (1 + δ) = (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
      simp [δ, pow_two, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
    simpa [this, mul_assoc] using hcub_le'''

  -- Rewrite both sides as influences.
  have hcub_le' :
      MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j ≤
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
          avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) := by
    simpa [hcube_id] using hcub_le
  simpa [hslice_id] using hcub_le'

/-- Under the hypotheses of
`cubeSwapInfluenceBool_harmonicExtensionBool_le_mul_pairwiseSliceInfluence`, the cube slice
influence `cubeSliceInfluenceBool` of the harmonic extension at `i` (the average over `j` of the
swap-influences) is at most `(1 + 4d²/(p(1-p)n))` times `sliceInfluence f i`. -/
lemma cubeSliceInfluenceBool_harmonicExtensionBool_le_mul_sliceInfluence
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : n ≥ d ^ 2 / (p * (1 - p)))
    (i : Fin n) :
    MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i ≤
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
        sliceInfluence (n := n) (r := r) f i := by
  classical
  -- Average the pairwise bound over `j`.
  unfold MultilinearPoly.cubeSliceInfluenceBool sliceInfluence
  have hconst : (1 / (n : ℝ)) * ∑ j : Fin n,
      MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j
      ≤ (1 / (n : ℝ)) * ∑ j : Fin n,
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
          pairwiseSliceInfluence (n := n) (r := r) f i j := by
    gcongr with j
    exact cubeSwapInfluenceBool_harmonicExtensionBool_le_mul_pairwiseSliceInfluence
      (n := n) (r := r) (hrn := hrn) (f := f)
      (d := d) hd hdeg (p := p) hp hp_pos hp_lt_one hn_large i j
  have hpull :
      (∑ j : Fin n,
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
            pairwiseSliceInfluence (n := n) (r := r) f i j)
        =
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
        (∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j) := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
        (a := (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)))
        (f := fun j : Fin n => pairwiseSliceInfluence (n := n) (r := r) f i j)).symm
  have hfactor :
      (1 / (n : ℝ)) * ∑ j : Fin n,
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
            pairwiseSliceInfluence (n := n) (r := r) f i j
        =
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
        ((1 / (n : ℝ)) * ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j) := by
    rw [hpull]
    ring
  calc
    (1 / (n : ℝ)) * ∑ j : Fin n,
        MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j
        ≤ (1 / (n : ℝ)) * ∑ j : Fin n,
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
            pairwiseSliceInfluence (n := n) (r := r) f i j := hconst
    _ = (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j) := hfactor

/-- Fixed-coordinate derivative energy of a harmonic extension. Under the hypotheses of
`harmonicExtension_derivative_sq_avg_bound` (in particular `ℓ` p-like and `p = r/n ≤ 1/2`), for
each coordinate `i`,
  `E_{S ∼ ν_ℓ}[1_{i ∉ S} · (∂ᵢ P(1_S))²]
    ≤ plikeScalarFactor n p d · d/(p(1-p)) · (1 + 4d²/(p(1-p)n)) · 2`,
where `P` is the harmonic extension of `f`. The term at `i` is at most `n - ℓ` times the average
over `j ∉ S`, and the latter is bounded by `harmonicExtension_derivative_sq_avg_bound`; the factor
`n - ℓ` cancels.
-/
lemma slice_influence_approx_cube_harmonicExtension {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (i : Fin n) :
    avg (fun S : Slice n ℓ =>
        if i ∉ S.1 then
          (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2
        else 0) ≤
      plikeScalarFactor n p d * (d : ℝ) / (p * (1 - p)) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
  classical
  have hnℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
  have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
  have : Nonempty (Slice n ℓ) := by
    exact ⟨⟨(Finset.univ : Finset (Fin ℓ)).map (Fin.castLEEmb hℓ_le),
      by simp [Finset.card_map]⟩⟩
  have hden_pos : (0 : ℝ) < (n : ℝ) - (ℓ : ℝ) := by
    exact sub_pos.mpr (Nat.cast_lt.mpr hℓn)
  have hden_ne : (n : ℝ) - (ℓ : ℝ) ≠ 0 := ne_of_gt hden_pos

  -- For `i ∉ S`, the `i`-term is at most `(n-ℓ)` times the average over `Sᶜ`.
  have hpoint :
      ∀ S : Slice n ℓ,
        (if i ∉ S.1 then
            (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2
          else 0)
          ≤ (n - ℓ : ℝ) *
              avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2) := by
    intro S
    by_cases hi : i ∉ S.1
    · have hcard : (S.1ᶜ : Finset (Fin n)).card = n - ℓ := by
        rw [Finset.card_compl]; simp [Fintype.card_fin, S.2]
      have hcard_ne : (S.1ᶜ : Finset (Fin n)).card ≠ 0 := by
        rw [hcard]
        exact Nat.pos_iff_ne_zero.mp hnℓ_pos
      have havgOn :
          avgOn (S.1ᶜ : Finset (Fin n))
              (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2)
            =
            (∑ j ∈ (S.1ᶜ : Finset (Fin n)),
                (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2) / ((n : ℝ) - ℓ) := by
        unfold avgOn
        rw [dite_eq_right hcard_ne, hcard, Nat.cast_sub (Nat.le_of_lt hℓn)]
      rw [ite_eq_left hi, havgOn]
      have hmem : i ∈ (S.1ᶜ : Finset (Fin n)) := by
        simpa [Finset.mem_compl] using hi
      have hsum_ge :
          (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2 ≤
            ∑ j ∈ (S.1ᶜ : Finset (Fin n)),
              (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2 := by
        simpa using Finset.single_le_sum
          (fun j hj => sq_nonneg (discreteDerivative (harmonicExtension f) j (sliceIndicator S)))
          hmem
      have : (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2 ≤
          ((n : ℝ) - (ℓ : ℝ)) *
            ((∑ j ∈ (S.1ᶜ : Finset (Fin n)),
                (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2) / ((n : ℝ) - (ℓ : ℝ))) := by
        simpa [mul_div_cancel₀ _ hden_ne] using hsum_ge
      simpa using this
    · -- For `i ∈ S` the left side is `0` and the right side is nonnegative.
      have havg_nonneg :
          0 ≤ avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2) := by
        unfold avgOn
        by_cases hcard0 : (S.1ᶜ : Finset (Fin n)).card = 0
        · simp [hcard0]
        · have hsum_nonneg :
            0 ≤ ∑ j ∈ (S.1ᶜ : Finset (Fin n)),
                (discreteDerivative (harmonicExtension f) j (sliceIndicator S)) ^ 2 := by
              apply Finset.sum_nonneg
              intro j hj
              exact sq_nonneg (discreteDerivative (harmonicExtension f) j (sliceIndicator S))
          have hcard_pos : 0 < ((S.1ᶜ : Finset (Fin n)).card : ℝ) := by
            have : 0 < (S.1ᶜ : Finset (Fin n)).card := Nat.pos_of_ne_zero hcard0
            exact Nat.cast_pos.mpr this
          simp [hcard0, div_nonneg hsum_nonneg (le_of_lt hcard_pos)]
      have hscalar_nonneg : 0 ≤ (n - ℓ : ℝ) := by exact_mod_cast (Nat.zero_le (n - ℓ))
      simp [hi, mul_nonneg hscalar_nonneg havg_nonneg]

  have havg_le :
      avg (fun S : Slice n ℓ =>
          if i ∉ S.1 then
            (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2
          else 0)
        ≤ (n - ℓ : ℝ) *
            avg (fun S : Slice n ℓ =>
              avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2)) := by
    -- Average the pointwise inequality and pull the constant out.
    have havg_point := avg_le_avg_of_forall_le hpoint
    have havg_const :
        avg (fun S : Slice n ℓ =>
            (n - ℓ : ℝ) *
              avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2))
          =
          (n - ℓ : ℝ) *
            avg (fun S : Slice n ℓ =>
              avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (avg_const_mul
          (α := Slice n ℓ)
          (f := fun S : Slice n ℓ =>
              avgOn (S.1ᶜ : Finset (Fin n))
                (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2))
          (c := (n - ℓ : ℝ)))
    simpa [havg_const, mul_assoc, mul_left_comm, mul_comm] using havg_point

  have hderiv :=
    harmonicExtension_derivative_sq_avg_bound (n := n) (r := r) (ℓ := ℓ)
      hrn hℓn hℓ_pos hn_pos f d hd hdeg p hp hp_pos hp_le_half hn_large hℓ_plike hVar hMean

  have hnℓ_posR : (0 : ℝ) < (n - ℓ : ℕ) := Nat.cast_pos.mpr hnℓ_pos
  have hnℓ_neR : ((n - ℓ : ℕ) : ℝ) ≠ 0 := ne_of_gt hnℓ_posR

  have hscaled :
      (n - ℓ : ℝ) *
          avg (fun S : Slice n ℓ =>
            avgOn (S.1ᶜ : Finset (Fin n))
              (fun j => (discreteDerivative (harmonicExtension f) j (sliceIndicator S))^2))
        ≤ plikeScalarFactor n p d * (d : ℝ) / (p * (1 - p)) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    have hmul :=
      mul_le_mul_of_nonneg_left hderiv (Nat.cast_nonneg (n - ℓ))
    -- Cancel the factor `n - ℓ` against the denominator.
    have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
    have hp1p_ne : p * (1 - p) ≠ 0 := ne_of_gt hp1p_pos
    have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
    have hnℓ_neR' : ((n : ℝ) - (ℓ : ℝ)) ≠ 0 := by
      simpa [Nat.cast_sub hℓ_le] using hnℓ_neR
    -- Cancellation `a · (a⁻¹ · x) = x` for `a = n - ℓ`.
    have hcancel (x : ℝ) :
        ((n : ℝ) - (ℓ : ℝ)) * (((n : ℝ) - (ℓ : ℝ))⁻¹ * x) = x := by
      calc
        ((n : ℝ) - (ℓ : ℝ)) * (((n : ℝ) - (ℓ : ℝ))⁻¹ * x)
            = (((n : ℝ) - (ℓ : ℝ)) * ((n : ℝ) - (ℓ : ℝ))⁻¹) * x := by
              simp [mul_assoc]
        _ = 1 * x := by simp [hnℓ_neR']
        _ = x := by simp
    set X : ℝ :=
        (↑d *
            ((1 - p)⁻¹ *
              (2 *
                ((1 + p⁻¹ * ((↑n)⁻¹ * (↑d ^ 2 * ((1 - p)⁻¹ * 4)))) *
                    plikeScalarFactor n p d)))) with hX
    have hcancelX : ((n : ℝ) - (ℓ : ℝ)) * (((n : ℝ) - (ℓ : ℝ))⁻¹ * X) = X := hcancel X
    -- `(n-ℓ) / ((n-ℓ) · p(1-p)) = 1/(p(1-p))`.
    simpa [Nat.cast_sub hℓ_le, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hnℓ_neR, hnℓ_neR',
      hp1p_ne, hX, hcancelX] using hmul

  exact le_trans havg_le hscaled
end Invariance.FKMW
