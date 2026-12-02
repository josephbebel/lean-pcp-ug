import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.Gaussian.PureDegree
open Slice.MultilinearPoly
open Finset

namespace Slice
open ForMathlib Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Slice Parseval and norm-comparison lemmas

This file computes the diagonalization constants implicit in
`exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul` in closed form
(`degreeDiagConst`), and derives the exact slice `L²` norm formula for harmonic pure-degree
polynomials.

This is the norm comparison used for Lemma 6.3 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (CCC 2016).
-/

/-- The scalar by which the Gaussian quadratic form of the harmonic extension acts on the
degree-`d` layer: `(p(1-p))^d · choose n r / choose (n-2d) (r-d)`. -/
noncomputable def degreeDiagConst (n r : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  (p * (1 - p)) ^ d * (Nat.choose n r : ℝ) / (Nat.choose (n - 2 * d) (r - d) : ℝ)

@[simp] lemma degreeDiagConst_zero (n r : ℕ) (p : ℝ) :
    degreeDiagConst n r p 0 = (Nat.choose n r : ℝ) / (Nat.choose n r : ℝ) := by
  simp [degreeDiagConst]

/-! ### Coarse upper bound on `degreeDiagConst` when `p = r/n` -/

/-- For `p = r/n`, `0 < r < n` and `s² ≤ min r (n - r)`, the diagonalization constant is at most
`(1 + s²/r)(1 + s²/(n-r))`. -/
lemma degreeDiagConst_le_mul_one_add_sq_div_mul_one_add_sq_div
    {n r s : ℕ} (hn_pos : 0 < n) (hrn : r ≤ n)
    (hr_pos : 0 < r) (hnr_pos : 0 < n - r)
    (hs_le_r : s ≤ r) (hs_le_nr : s ≤ n - r)
    (hs_sq_r : s ^ 2 ≤ r) (hs_sq_nr : s ^ 2 ≤ n - r)
    (p : ℝ) (hp : p = r / n) :
    degreeDiagConst n r p s ≤
      (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / (n - r)) := by
  classical
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_neR : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hnr_posR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr_pos
  have hnr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  have hp_rw : (p * (1 - p)) ^ s = ((r : ℝ) ^ s * ((n - r : ℕ) : ℝ) ^ s) / (n : ℝ) ^ (2 * s) := by
    -- `(p*(1-p)) = (r/n)*((n-r)/n)`
    have h1 : p * (1 - p) = (r : ℝ) * ((n - r : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
      rw [hp]
      -- `1 - r/n = (n-r)/n`
      have h1sub : (1 : ℝ) - (r : ℝ) / (n : ℝ) = ((n : ℝ) - (r : ℝ)) / (n : ℝ) := by
        simpa using (one_sub_div (a := (r : ℝ)) (b := (n : ℝ)) hn_neR)
      have h1sub' : (1 : ℝ) - (r : ℝ) / (n : ℝ) = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
        simpa [hnr_cast.symm] using h1sub
      rw [h1sub']
      field_simp [hn_neR]
    simp [h1, div_pow, mul_pow, pow_mul, pow_two, mul_comm]
  -- Rewrite `degreeDiagConst` using descFactorial factorization:
  -- choose(n,r)/choose(n-2s,r-s) = (n)_{2s}/((r)_s * (n-r)_s)
  have hchoose :
      (Nat.choose n r : ℝ) / (Nat.choose (n - 2 * s) (r - s) : ℝ) =
        (n.descFactorial (2 * s) : ℝ) /
          ((r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ)) := by
    have hnat :
        Nat.choose (n - 2 * s) (r - s) * n.descFactorial (2 * s) =
          Nat.choose n r * r.descFactorial s * (n - r).descFactorial s :=
      choose_mul_descFactorial_eq (n := n) (r := r) (d := s) hrn hs_le_r hs_le_nr
    have hcast :
        (Nat.choose (n - 2 * s) (r - s) : ℝ) * (n.descFactorial (2 * s) : ℝ) =
          (Nat.choose n r : ℝ) * (r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ) := by
      exact_mod_cast hnat
    have hden_choose : (Nat.choose (n - 2 * s) (r - s) : ℝ) ≠ 0 := by
      have : r - s ≤ n - 2 * s := by omega
      have hpos : 0 < Nat.choose (n - 2 * s) (r - s) := Nat.choose_pos this
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hden_df :
        (r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ) ≠ 0 := by
      have hrdf_pos : 0 < r.descFactorial s := Nat.descFactorial_pos.mpr hs_le_r
      have hnrdf_pos : 0 < (n - r).descFactorial s := Nat.descFactorial_pos.mpr hs_le_nr
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hrdf_pos))
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hnrdf_pos))
    have hcross :
        (Nat.choose n r : ℝ) * ((r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ)) =
          (n.descFactorial (2 * s) : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcast.symm
    refine (div_eq_div_iff ?_ ?_).2 ?_
    · exact hden_choose
    · exact hden_df
    · -- the cross-multiplied identity
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcross
  have hfactor_n :
      (n.descFactorial (2 * s) : ℝ) / (n : ℝ) ^ (2 * s) ≤ 1 := by
    -- `(n)_{2s} / n^{2s} ≤ 1`
    have h2s_le_n : 2 * s ≤ n := by
      have hs_le : s + s ≤ r + (n - r) := Nat.add_le_add hs_le_r hs_le_nr
      have hs_le' : s + s ≤ n := by
        simpa [Nat.add_sub_of_le hrn] using hs_le
      simpa [Nat.two_mul] using hs_le'
    simpa [div_eq_mul_inv] using
      (falling_factorial_ratio_upper (k := n) (d := 2 * s) hn_pos h2s_le_n)
  have hfactor_r :
      ((r : ℝ) ^ s) / (r.descFactorial s : ℝ) ≤ 1 + (s : ℝ) ^ 2 / r := by
    simpa using
      (pow_div_descFactorial_le_one_add_sq_div (k := r) (d := s) hr_pos hs_sq_r)
  have hfactor_nr :
      ((n - r : ℕ) : ℝ) ^ s / ((n - r).descFactorial s : ℝ) ≤
        1 + (s : ℝ) ^ 2 / (n - r) := by
    simpa [hnr_cast] using
      (pow_div_descFactorial_le_one_add_sq_div (k := n - r) (d := s) hnr_pos hs_sq_nr)
  -- Rewrite `degreeDiagConst` into the product of the three factors.
  have hrepr :
      degreeDiagConst n r p s =
        ((n.descFactorial (2 * s) : ℝ) / (n : ℝ) ^ (2 * s)) *
          (((r : ℝ) ^ s) / (r.descFactorial s : ℝ)) *
          ((((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ)) := by
    have hrdf_ne : (r.descFactorial s : ℝ) ≠ 0 := by
      have hpos : 0 < r.descFactorial s := Nat.descFactorial_pos.mpr hs_le_r
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hnrdf_ne : ((n - r).descFactorial s : ℝ) ≠ 0 := by
      have hpos : 0 < (n - r).descFactorial s := Nat.descFactorial_pos.mpr hs_le_nr
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    unfold degreeDiagConst
    rw [mul_div_assoc]
    rw [hp_rw, hchoose]
    field_simp [hn_neR, hrdf_ne, hnrdf_ne]
  -- Bound each factor.
  have hB_nonneg : 0 ≤ ((r : ℝ) ^ s) / (r.descFactorial s : ℝ) := by
    have : 0 ≤ (r : ℝ) ^ s := by positivity
    have : 0 < (r.descFactorial s : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs_le_r)
    exact div_nonneg (by positivity) (le_of_lt this)
  have hC_nonneg :
      0 ≤ (((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ) := by
    have : 0 ≤ ((n - r : ℕ) : ℝ) ^ s := by positivity
    have : 0 < ((n - r).descFactorial s : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs_le_nr)
    exact div_nonneg (by positivity) (le_of_lt this)
  calc
    degreeDiagConst n r p s
        = ((n.descFactorial (2 * s) : ℝ) / (n : ℝ) ^ (2 * s)) *
            (((r : ℝ) ^ s) / (r.descFactorial s : ℝ)) *
            ((((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ)) := hrepr
    _ ≤ 1 * (((r : ℝ) ^ s) / (r.descFactorial s : ℝ)) *
            ((((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ)) := by
          gcongr
    _ = (((r : ℝ) ^ s) / (r.descFactorial s : ℝ)) *
            ((((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ)) := by ring
    _ ≤ (1 + (s : ℝ) ^ 2 / r) *
            ((((n - r : ℕ) : ℝ) ^ s) / ((n - r).descFactorial s : ℝ)) := by
          gcongr
    _ ≤ (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / (n - r)) := by
          gcongr

section ExplicitDiagonalization

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma two_mul_le_of_le_min {d a b : ℕ} (hd : d ≤ min a b) : 2 * d ≤ a + b := by
  have hda : d ≤ a := le_trans hd (min_le_left a b)
  have hdb : d ≤ b := le_trans hd (min_le_right a b)
  -- `2*d ≤ a + b` follows from `d ≤ a` and `d ≤ b`.
  nlinarith

/-- For `0 < p < 1`, the Gaussian `p`-mean of the square of the harmonic extension of `f` is
`∑_s degreeDiagConst n r p s · ‖f^{=s}‖²`, a sum over the degree components of `f`. -/
lemma gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
    (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∀ f : Slice n r → ℝ,
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
        ∑ s ∈ Finset.range (maxDeg n r + 1),
          (degreeDiagConst n r p s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
  classical
  -- Normalize `DecidableEq` so downstream `simp` doesn't get stuck on instance mismatch.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hrn_le : r ≤ n := le_of_lt hrn
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr hrn⟩⟩

  rcases
      exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul (n := n) (r := r)
        (hr := hr) (hrn := hrn) (p := p) hp_pos hp_lt_one with
    ⟨c, hc⟩

  have hc_explicit :
      ∀ s, s ≤ maxDeg n r → c s = degreeDiagConst n r p s := by
    intro s hs_le
    -- Pick disjoint `A,B` of size `s` to evaluate the diagonalization constant.
    have hs_le_r : s ≤ r := le_trans hs_le (min_le_left r (n - r))
    have hs_le_nr : s ≤ n - r := le_trans hs_le (min_le_right r (n - r))
    have h2s_le_n : 2 * s ≤ n := by
      have : 2 * s ≤ r + (n - r) := two_mul_le_of_le_min (d := s) (a := r) (b := n - r) hs_le
      simpa [Nat.add_sub_cancel' hrn_le] using this
    rcases YoungBasis.exists_disjoint_finsets_card_eq_of_two_mul_le (n := n) (s := s) h2s_le_n with
      ⟨A, B, hAcard, hBcard, hdisj⟩
    have hcardAB : A.card = B.card := by simp [hAcard, hBcard]
    -- Use `g = restrictSlice chiAB` which lies in the `s`-th Johnson eigenspace.
    let g : Slice n r → ℝ := restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)
    have hg_mem :
        g ∈ _root_.Slice.Fourier.Edeg n r s := by
      have hsdeg : s ≤ min r (n - r) := by
        simpa [maxDeg] using hs_le
      -- `chiAB` is harmonic and pure degree `A.card = s`.
      have hharm : MultilinearPoly.harmonicOp (n := n) (YoungBasis.chiAB A B) = 0 := by
        simpa using YoungBasis.chiAB_harmonic (n := n) A B
      have hpure : _root_.Slice.MultilinearPoly.hasPureDegree (YoungBasis.chiAB A B) s := by
        simpa [hAcard] using (YoungBasis.chiAB_hasPureDegree (n := n) A B)
      simpa [g] using
        (YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree (n := n) (r := r) (d := s) hr hrn
          (p := YoungBasis.chiAB A B) hharm hpure hsdeg)

    -- Collapse the diagonalization sum to the `s` term.
    have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := by
      exact Finset.mem_range.2 (Nat.lt_succ_iff.2 hs_le)
    have hdiag_g :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) =
          (c s) * l2NormSq (n := n) (m := r) g := by
      have hgauss := hc g
      have hsum :
          (∑ t ∈ Finset.range (maxDeg n r + 1),
                (c t) * l2NormSq (n := n) (m := r) (degreeProj t g)) =
            (c s) * l2NormSq (n := n) (m := r) g := by
        classical
        refine (Finset.sum_eq_single s ?_ ?_).trans ?_
        · intro t ht htne
          have ht_le : t ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hproj :
              degreeProj (m := n) (k := r) t g = 0 :=
            degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := t) (d := s)
              hr hrn ht_le hs_le htne g hg_mem
          simp [hproj, l2NormSq, l2Inner, avg]
        · intro hs_not
          exact (hs_not hs_mem).elim
        · -- `degreeProj s g = g`
          have hproj_self :
              degreeProj (m := n) (k := r) s g = g :=
            degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := s) hr hrn hs_le g hg_mem
          simp [hproj_self]
      simpa [hsum] using hgauss

    -- Compute the slice and Gaussian norms for `g`.
    have hslic_g :
        l2NormSq (n := n) (m := r) g =
          ((2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ)) / (Nat.choose n r : ℝ) := by
      have hA_le_r : A.card ≤ r := by simpa [hAcard] using hs_le_r
      simpa [g, l2NormSq, l2Inner, sq, hAcard] using
        (YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := r) (A := A) (B := B)
          hcardAB hdisj hA_le_r)
    have hsdeg : A.card ≤ min r (n - r) := by
      have : s ≤ min r (n - r) := by simpa [maxDeg] using hs_le
      simpa [hAcard] using this
    have hcube_g :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) =
          (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
      simpa [g, hAcard, hBcard] using
        (gaussianMeanP_harmonicExtension_sq_restrictChiAB (n := n) (r := r) (A := A) (B := B)
          hrn_le hsdeg hcardAB hdisj p hp_pos hp_lt_one)

    -- Solve for `c s`.
    have hchoose_pos : 0 < Nat.choose (n - 2 * s) (r - s) := by
      have hle : r - s ≤ n - 2 * s := by omega
      exact Nat.choose_pos hle
    have hden_ne : (Nat.choose n r : ℝ) ≠ 0 := by
      have : 0 < Nat.choose n r := Nat.choose_pos hrn_le
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp this)
    have hnum_ne : (Nat.choose (n - 2 * s) (r - s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hchoose_pos)
    have hslic_ne :
        l2NormSq (n := n) (m := r) g ≠ 0 := by
      have hpow_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
      have hchoose_pos' : (0 : ℝ) < (Nat.choose (n - 2 * s) (r - s) : ℝ) :=
        Nat.cast_pos.mpr hchoose_pos
      have hden_pos : (0 : ℝ) < (Nat.choose n r : ℝ) := by
        have : 0 < Nat.choose n r := Nat.choose_pos hrn_le
        exact Nat.cast_pos.mpr this
      have : 0 < l2NormSq (n := n) (m := r) g := by
        simpa [hslic_g] using div_pos (mul_pos hpow_pos hchoose_pos') hden_pos
      exact ne_of_gt this
    have hc_s :
        c s =
          ((2 ^ s : ℝ) * (p * (1 - p)) ^ s) / l2NormSq (n := n) (m := r) g := by
      have hmul :
          (c s) * l2NormSq (n := n) (m := r) g = (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
        calc
          (c s) * l2NormSq (n := n) (m := r) g =
              gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) := by
                simpa using hdiag_g.symm
          _ = (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
                simp [hcube_g]
      exact (eq_div_iff hslic_ne).2 hmul
    have hslic_g' :
        l2NormSq (n := n) (m := r) g =
          (2 ^ s : ℝ) * ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ)) := by
      have : ((2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ)) / (Nat.choose n r : ℝ) =
          (2 ^ s : ℝ) * ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ)) := by
        field_simp [hden_ne]
      simp [hslic_g, this]
    have hcancel :
        ((2 ^ s : ℝ) * (p * (1 - p)) ^ s) / l2NormSq (n := n) (m := r) g =
          (p * (1 - p)) ^ s * (Nat.choose n r : ℝ) / (Nat.choose (n - 2 * s) (r - s) : ℝ) := by
      rw [hslic_g']
      have hpow_ne : (2 ^ s : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
        exact ne_of_gt this
      field_simp [hpow_ne, hden_ne, hnum_ne]
    calc
      c s =
          ((2 ^ s : ℝ) * (p * (1 - p)) ^ s) / l2NormSq (n := n) (m := r) g := hc_s
      _ =
          (p * (1 - p)) ^ s * (Nat.choose n r : ℝ) /
            (Nat.choose (n - 2 * s) (r - s) : ℝ) := hcancel
      _ = degreeDiagConst n r p s := by
          simp [degreeDiagConst]

  intro f
  have h := hc f
  refine (h.trans ?_)
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hs_le : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp [hc_explicit s hs_le, degreeDiagConst]

end ExplicitDiagonalization

section SliceL2Exact

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-- Exact slice `L²` norm of a harmonic polynomial of pure degree `d ≤ min r (n - r)` restricted
to the slice: `‖p|_{Slice n r}‖² = choose (n-2d) (r-d) / choose n r · ∑_S (coeff_S p)²`.

Both sides scale by `(q(1-q))^d` under `gaussianMeanP n q`, so the Gaussian parameter `q` cancels
and the slice norm is a pure binomial ratio. -/
lemma l2NormSq_restrictSlice_eq_choose_ratio_mul_sum_coeff_sq_of_harmonic_pureDegree
    (hr : 0 < r) (hrn : r < n)
    (p : MultilinearPoly n)
    (hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0)
    (hp_deg : p.hasDegreeAtMost (min r (n - r)))
    (hp_pure : _root_.Slice.MultilinearPoly.hasPureDegree p d)
    (hd : d ≤ min r (n - r)) :
    l2NormSq (n := n) (m := r) (restrictSlice (n := n) (r := r) p) =
      ((Nat.choose (n - 2 * d) (r - d) : ℝ) / (Nat.choose n r : ℝ)) *
        ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
  classical
  -- Normalize `DecidableEq` so we can reuse results proved under the canonical instance.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hrn_le : r ≤ n := le_of_lt hrn
  -- Work with a convenient Gaussian parameter `q = 1/2`.
  set q : ℝ := (1 / 2 : ℝ)
  have hq_pos : 0 < q := by norm_num [q]
  have hq_lt_one : q < 1 := by norm_num [q]
  have hq_nonneg : 0 ≤ q * (1 - q) := by nlinarith [show (0 : ℝ) ≤ q from le_of_lt hq_pos]

  let f : Slice n r → ℝ := restrictSlice (n := n) (r := r) p
  have hf_mem : f ∈ _root_.Slice.Fourier.Edeg n r d := by
    simpa [f] using
      (YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree (n := n) (r := r) (d := d) hr hrn
        (p := p) hp_harm hp_pure hd)

  -- `gaussianMeanP` diagonalizes degreewise with the explicit constant.
  have hdiag :=
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) (hr := hr) (hrn := hrn) (p := q) hq_pos hq_lt_one f
  -- Collapse the RHS sum to the `d`-term since `f ∈ Edeg d`.
  have hd_mem : d ∈ Finset.range (maxDeg n r + 1) := by
    have hd_le : d ≤ maxDeg n r := by simpa [maxDeg] using hd
    exact Finset.mem_range.2 (Nat.lt_succ_iff.2 hd_le)
  have hsum :
      (∑ s ∈ Finset.range (maxDeg n r + 1),
            degreeDiagConst n r q s * l2NormSq (n := n) (m := r) (degreeProj s f)) =
        degreeDiagConst n r q d * l2NormSq (n := n) (m := r) f := by
    classical
    refine (Finset.sum_eq_single d ?_ ?_).trans ?_
    · intro s hs hsne
      have hs_le : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hd_le : d ≤ maxDeg n r := by simpa [maxDeg] using hd
      have hproj :
          degreeProj (m := n) (k := r) s f = 0 :=
        degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := s) (d := d)
          hr hrn hs_le hd_le hsne f hf_mem
      simp [hproj, l2NormSq, l2Inner, avg]
    · intro hd_not
      exact (hd_not hd_mem).elim
    · have hd_le : d ≤ maxDeg n r := by simpa [maxDeg] using hd
      have hproj_self :
          degreeProj (m := n) (k := r) d f = f :=
        degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := d) hr hrn hd_le f hf_mem
      simp [hproj_self]

  have hdiag' :
      gaussianMeanP n q (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
        degreeDiagConst n r q d * l2NormSq (n := n) (m := r) f := by
    simp [hdiag, hsum]

  -- Compute the same Gaussian mean directly from harmonic pure-degree scaling.
  have hgauss :
      gaussianMeanP n q (fun x => (p.eval x) ^ 2) =
        (q * (1 - q)) ^ d * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
    simpa [q] using
      (gaussianMeanP_eval_sq_of_harmonic_pureDegree (n := n) (r := r) (d := d)
        (p := p) hrn_le hp_harm hp_deg hp_pure q hq_nonneg)
  -- Identify `harmonicExtension f` with `p.eval`.
  have hext :
      harmonicExtension (n := n) (r := r) f = p.eval := by
    simpa [f] using
      (harmonicExtension_restrictSlice_eq_eval (n := n) (r := r) hrn_le p hp_harm hp_deg)
  -- Substitute and cancel the common factor in `degreeDiagConst`.
  have hconst :
      degreeDiagConst n r q d =
        (q * (1 - q)) ^ d * (Nat.choose n r : ℝ) / (Nat.choose (n - 2 * d) (r - d) : ℝ) := by
    simp [degreeDiagConst, q]

  have hdiag_eval :
      gaussianMeanP n q (fun x => (p.eval x) ^ 2) =
        degreeDiagConst n r q d * l2NormSq (n := n) (m := r) f := by
    simpa [hext] using hdiag'
  have hEq :
      (q * (1 - q)) ^ d * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 =
        degreeDiagConst n r q d * l2NormSq (n := n) (m := r) f := by
    exact hgauss.symm.trans hdiag_eval

  -- Solve for the slice norm.
  have hchoose_pos : 0 < Nat.choose (n - 2 * d) (r - d) := by
    have hle : r - d ≤ n - 2 * d := by omega
    exact Nat.choose_pos hle
  have hchoose_ne : (Nat.choose (n - 2 * d) (r - d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hchoose_pos)
  have hchoose_nr_ne : (Nat.choose n r : ℝ) ≠ 0 := by
    have : 0 < Nat.choose n r := Nat.choose_pos hrn_le
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp this)

  -- Cancel `(q(1-q))^d` and rearrange to isolate `l2NormSq f`.
  have hq1q_ne : (q * (1 - q)) ^ d ≠ 0 := by
    have : (q * (1 - q)) ≠ 0 := by
      have : q * (1 - q) = (1 / 4 : ℝ) := by
        simp [q]; ring
      simp [this]
    exact pow_ne_zero d this
  have hEq' :
      (q * (1 - q)) ^ d * ∑ S : Finset (Fin n), (p.coeff S) ^ 2 =
        ((q * (1 - q)) ^ d * (Nat.choose n r : ℝ) / (Nat.choose (n - 2 * d) (r - d) : ℝ)) *
          l2NormSq (n := n) (m := r) f := by
    simpa [hconst] using hEq
  have hcancel :
      (∑ S : Finset (Fin n), (p.coeff S) ^ 2) =
        ((Nat.choose n r : ℝ) / (Nat.choose (n - 2 * d) (r - d) : ℝ)) *
          l2NormSq (n := n) (m := r) f := by
    have hEq'' :
        (q * (1 - q)) ^ d * (∑ S : Finset (Fin n), (p.coeff S) ^ 2) =
          (q * (1 - q)) ^ d *
            (((Nat.choose n r : ℝ) / (Nat.choose (n - 2 * d) (r - d) : ℝ)) *
              l2NormSq (n := n) (m := r) f) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hEq'
    exact (mul_left_cancel₀ hq1q_ne hEq'')
  have hmul :
      (∑ S : Finset (Fin n), (p.coeff S) ^ 2) * (Nat.choose (n - 2 * d) (r - d) : ℝ) =
        (Nat.choose n r : ℝ) * l2NormSq (n := n) (m := r) f := by
    have hmul' :=
      congrArg (fun t : ℝ => t * (Nat.choose (n - 2 * d) (r - d) : ℝ)) hcancel
    have hmul'' := hmul'
    field_simp [hchoose_ne] at hmul''
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul''
  have hdiv :
      l2NormSq (n := n) (m := r) f =
        ((∑ S : Finset (Fin n), (p.coeff S) ^ 2) *
            (Nat.choose (n - 2 * d) (r - d) : ℝ)) / (Nat.choose n r : ℝ) := by
    apply (eq_div_iff hchoose_nr_ne).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.symm
  have :
      l2NormSq (n := n) (m := r) f =
        ((Nat.choose (n - 2 * d) (r - d) : ℝ) / (Nat.choose n r : ℝ)) *
          ∑ S : Finset (Fin n), (p.coeff S) ^ 2 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  simpa [f] using this

end SliceL2Exact

end Slice
