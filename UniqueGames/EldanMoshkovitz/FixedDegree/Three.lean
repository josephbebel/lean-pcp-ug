import UniqueGames.EldanMoshkovitz.LowerLeakage.Basic
import UniqueGames.EldanMoshkovitz.LowDegreeConsistency
import UniqueGames.EldanMoshkovitz.Frame.SphereBridge
import UniqueGames.EldanMoshkovitz.Radial.Weighted
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.OU.Differentiation.TimeSpaceSemigroup

/-!
# Lower-level leakage of the degree-three restriction defect

The case of source degree `k = 3` and target level `r = 1` of the lower-leakage estimate in
the proof of Theorem 6.1 of Eldan–Moshkovitz (ECCC TR20-093).  For a co-isometry `A` whose row
space is the hyperplane `θ^⊥`, the level-`0` and level-`2` components of the restriction of
`f^{=3}` vanish by parity, and the level-`1` coefficients are computed by Gaussian integration
by parts against the degree-three Hermite tensor, without expanding the Hermite coefficient
first.  The expectation over a uniform frame law then becomes an integral over the unit normal
`θ` on the sphere (`lintegral_lower_level_three_frame_eq_sphere`), which is evaluated with the
fourth moments of the uniform sphere law.

## Main results

* `lintegral_lower_level_three_frame_eq_sphere`: the expected lower-level mass of
  `levelDefect 3 f A` as a sphere integral.
* `lintegral_lower_level_three_frame_le`: for `0`-homogeneous `f`, that expectation is at most
  `(1/6)² · 117 / (n (n + 2)) · ‖f‖²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite
open Gaussian

namespace UniqueGames.EldanMoshkovitz

noncomputable section

set_option maxHeartbeats 1000000 in
lemma hermiteTensorEntry_three {n : ℕ} (x : Fin n → ℝ) (I : Fin 3 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * x (I 1) * x (I 2)
        - (if I 0 = I 1 then x (I 2) else 0)
        - (if I 0 = I 2 then x (I 1) else 0)
        - (if I 1 = I 2 then x (I 0) else 0) := by
  let z : Fin 3 → Fin n → ℝ := fun j i => if i = I j then 1 else 0
  have hz : hermiteTensorForm x z = hermiteTensorEntry x I := by
    exact hermiteTensorForm_basis x I
  have hrec := hermiteTensorForm_succ_succ (k := 1) x z
  calc
    hermiteTensorEntry x I = hermiteTensorForm x z := hz.symm
    _ = (x ⬝ᵥ z 0) * hermiteTensorForm x (Fin.tail z)
        - ∑ j : Fin 2, z 0 ⬝ᵥ z j.succ
            * hermiteTensorForm x (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 2 => fun i : Fin n => if i = (Fin.tail I) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 2) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 1 => fun i : Fin n =>
            if i = (Fin.removeNth j (Fin.tail I)) l then 1 else 0) := by
        funext l i
        rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp [z, dotProduct, Fin.sum_univ_two, hermiteTensorEntry_one,
        hermiteTensorEntry_two, Fin.tail, Fin.removeNth]
      have h01' : (I 1 = I 0) = (I 0 = I 1) := propext eq_comm
      have h02' : (I 2 = I 0) = (I 0 = I 2) := propext eq_comm
      simp only [h01', h02']
      by_cases h01 : I 0 = I 1 <;> by_cases h02 : I 0 = I 2 <;>
        by_cases h12 : I 1 = I 2 <;> simp [h01, h02, h12, eq_comm] <;> ring

lemma gradient_embed_coord {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (a : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ => (embed A z) i) y a = A a i := by
  have hfun : (fun z : Fin m → ℝ => (embed A z) i) =
      (fun z => Gaussian.linearFunctional (fun r : Fin m => A r i) z) := by
    funext z
    simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  rw [hfun]
  simp only [gradient']
  set g : ℝ → ℝ := fun t =>
    Gaussian.linearFunctional (fun r : Fin m => A r i) (Function.update y a t)
  have hg : g = fun t => A a i * t +
      (∑ r : Fin m, A r i * y r - A a i * y a) := by
    funext t
    unfold g Gaussian.linearFunctional
    have hfun : (fun r : Fin m => A r i * (Function.update y a t) r) =
        Function.update (fun r : Fin m => A r i * y r) a (A a i * t) := by
      funext r
      by_cases h : r = a
      · subst h
        simp
      · simp [Function.update, h]
    change (∑ r : Fin m, A r i * (Function.update y a t) r) =
      A a i * t + (∑ r : Fin m, A r i * y r - A a i * y a)
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ a)]
    rw [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.sum_erase_add univ (fun r : Fin m => A r i * y r)
      (Finset.mem_univ a)]
    ring
  change fderiv ℝ g (y a) 1 = A a i
  rw [hg]
  simp

set_option maxHeartbeats 1000000 in
lemma gradient_hermiteTensorEntry_three {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) (a : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
      A a (I 0) * ((embed A y) (I 1) * (embed A y) (I 2) -
        (if I 1 = I 2 then 1 else 0)) +
      A a (I 1) * ((embed A y) (I 0) * (embed A y) (I 2) -
        (if I 0 = I 2 then 1 else 0)) +
      A a (I 2) * ((embed A y) (I 0) * (embed A y) (I 1) -
        (if I 0 = I 1 then 1 else 0)) := by
  have hcoord (i : Fin n) : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (embed A z) i) y := by
    have hfun : (fun z : Fin m → ℝ => (embed A z) i) =
        (fun z => Gaussian.linearFunctional (fun r : Fin m => A r i) z) := by
      funext z
      simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [hfun]
    change DifferentiableAt ℝ
      (fun (w : Fin m → ℝ) => ∑ r : Fin m, A r i * w r) y
    fun_prop
  have hgrad (i : Fin n) :
      gradient' (fun z : Fin m → ℝ => (embed A z) i) y a = A a i :=
    gradient_embed_coord A i a y
  have hentry : (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) =
      (fun z =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)
          - (if I 0 = I 1 then (embed A z) (I 2) else 0)
          - (if I 0 = I 2 then (embed A z) (I 1) else 0)
          - (if I 1 = I 2 then (embed A z) (I 0) else 0)) := by
    funext z
    exact hermiteTensorEntry_three (embed A z) I
  rw [hentry]
  have hmul01 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) y :=
    (hcoord (I 0)).mul (hcoord (I 1))
  have hmul012 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) y :=
    hmul01.mul (hcoord (I 2))
  have hconst2 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (if I 0 = I 1 then (embed A z) (I 2) else 0)) y := by
    by_cases h : I 0 = I 1
    · simp [h, hcoord (I 2)]
    · simp [h]
  have hconst3 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (if I 0 = I 2 then (embed A z) (I 1) else 0)) y := by
    by_cases h : I 0 = I 2
    · simp [h, hcoord (I 1)]
    · simp [h]
  have hconst4 : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => (if I 1 = I 2 then (embed A z) (I 0) else 0)) y := by
    by_cases h : I 1 = I 2
    · simp [h, hcoord (I 0)]
    · simp [h]
  have hgrad012 : gradient'
      (fun z : Fin m → ℝ =>
        (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)) y a =
      A a (I 0) * (embed A y) (I 1) * (embed A y) (I 2) +
      (embed A y) (I 0) * A a (I 1) * (embed A y) (I 2) +
      (embed A y) (I 0) * (embed A y) (I 1) * A a (I 2) := by
    change gradient'
        ((fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) *
          (fun z : Fin m → ℝ => (embed A z) (I 2))) y a = _
    have hprod01 := Gaussian.gradient'_mul
      (fun z : Fin m → ℝ => (embed A z) (I 0))
      (fun z : Fin m → ℝ => (embed A z) (I 1)) y
      (hcoord (I 0)) (hcoord (I 1)) a
    have hprod012 := Gaussian.gradient'_mul
      (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1))
      (fun z : Fin m → ℝ => (embed A z) (I 2)) y hmul01 (hcoord (I 2)) a
    rw [hprod012]
    have hprod01' : gradient'
        (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) y a =
        gradient' (fun z : Fin m → ℝ => (embed A z) (I 0)) y a *
          (embed A y) (I 1) +
        (embed A y) (I 0) *
          gradient' (fun z : Fin m → ℝ => (embed A z) (I 1)) y a := by
      have hfun :
          (fun z : Fin m → ℝ => (embed A z) (I 0) * (embed A z) (I 1)) =
            (fun z : Fin m → ℝ => (embed A z) (I 0)) *
              (fun z : Fin m → ℝ => (embed A z) (I 1)) := by
        funext z
        rfl
      rw [hfun]
      exact hprod01
    rw [hprod01']
    simp only [hgrad]
    ring
  have hgrad2 : gradient'
      (fun z : Fin m → ℝ => (if I 0 = I 1 then (embed A z) (I 2) else 0)) y a =
      if I 0 = I 1 then A a (I 2) else 0 := by
    by_cases h : I 0 = I 1
    · simp [h, hgrad]
    · simp [h]
  have hgrad3 : gradient'
      (fun z : Fin m → ℝ => (if I 0 = I 2 then (embed A z) (I 1) else 0)) y a =
      if I 0 = I 2 then A a (I 1) else 0 := by
    by_cases h : I 0 = I 2
    · simp [h, hgrad]
    · simp [h]
  have hgrad4 : gradient'
      (fun z : Fin m → ℝ => (if I 1 = I 2 then (embed A z) (I 0) else 0)) y a =
      if I 1 = I 2 then A a (I 0) else 0 := by
    by_cases h : I 1 = I 2
    · simp [h, hgrad]
    · simp [h]
  have hgrad_sub {f g : (Fin m → ℝ) → ℝ}
      (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
      gradient' (fun z => f z - g z) y a = gradient' f y a - gradient' g y a := by
    have hfun : (fun z => f z - g z) = f + (-g) := by
      funext z
      simp [sub_eq_add_neg]
    rw [hfun]
    have h := Gaussian.gradient'_add f (-g) y hf hg.neg a
    have hneg : gradient' (-g) y a = -gradient' g y a := by
      have hneg' := Gaussian.gradient'_const_smul (-1 : ℝ) g y hg a
      simpa [Pi.smul_apply, smul_eq_mul] using hneg'
    rw [hneg] at h
    simpa [sub_eq_add_neg] using h
  let f012 : (Fin m → ℝ) → ℝ := fun z =>
    (embed A z) (I 0) * (embed A z) (I 1) * (embed A z) (I 2)
  let f2 : (Fin m → ℝ) → ℝ := fun z =>
    if I 0 = I 1 then (embed A z) (I 2) else 0
  let f3 : (Fin m → ℝ) → ℝ := fun z =>
    if I 0 = I 2 then (embed A z) (I 1) else 0
  let f4 : (Fin m → ℝ) → ℝ := fun z =>
    if I 1 = I 2 then (embed A z) (I 0) else 0
  change gradient' (fun z => f012 z - f2 z - f3 z - f4 z) y a = _
  have hf012 : DifferentiableAt ℝ f012 y := by simpa [f012] using hmul012
  have hf2 : DifferentiableAt ℝ f2 y := by simpa [f2] using hconst2
  have hf3 : DifferentiableAt ℝ f3 y := by simpa [f3] using hconst3
  have hf4 : DifferentiableAt ℝ f4 y := by simpa [f4] using hconst4
  have hgrad2' : gradient' f2 y a = if I 0 = I 1 then A a (I 2) else 0 := by
    simpa [f2] using hgrad2
  have hgrad3' : gradient' f3 y a = if I 0 = I 2 then A a (I 1) else 0 := by
    simpa [f3] using hgrad3
  have hgrad4' : gradient' f4 y a = if I 1 = I 2 then A a (I 0) else 0 := by
    simpa [f4] using hgrad4
  have hfirst : gradient' (fun z => f012 z - f2 z - f3 z - f4 z) y a =
      gradient' (fun z => f012 z - f2 z - f3 z) y a - gradient' f4 y a := by
    exact hgrad_sub ((hf012.sub hf2).sub hf3) hf4
  have hsecond : gradient' (fun z => f012 z - f2 z - f3 z) y a =
      gradient' (fun z => f012 z - f2 z) y a - gradient' f3 y a := by
    exact hgrad_sub (hf012.sub hf2) hf3
  have hthird : gradient' (fun z => f012 z - f2 z) y a =
      gradient' f012 y a - gradient' f2 y a := by
    exact hgrad_sub hf012 hf2
  rw [hfirst, hsecond, hthird, hgrad012, hgrad2', hgrad3', hgrad4']
  by_cases h01 : I 0 = I 1 <;> by_cases h02 : I 0 = I 2 <;>
    by_cases h12 : I 1 = I 2 <;> simp [h01, h02, h12, eq_comm] <;> ring


end
end UniqueGames.EldanMoshkovitz

namespace UniqueGames.EldanMoshkovitz

noncomputable section

lemma embed_coord_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Fin m → ℝ, ‖(embed A y) i‖ ≤ C * (1 + ‖y‖) := by
  let S : ℝ := ∑ r : Fin m, ‖A r i‖
  refine ⟨S + 1, by dsimp [S]; positivity, ?_⟩
  intro y
  have hsum :
      ‖(embed A y) i‖ ≤ ∑ r : Fin m, ‖A r i‖ * ‖y‖ := by
    calc
      ‖(embed A y) i‖ = ‖∑ r : Fin m, A r i * y r‖ := by
        simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      _ ≤ ∑ r : Fin m, ‖A r i * y r‖ := by
        simpa using
          (norm_sum_le (s := (Finset.univ : Finset (Fin m)))
            (f := fun r : Fin m => A r i * y r))
      _ = ∑ r : Fin m, ‖A r i‖ * ‖y r‖ := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [norm_mul]
      _ ≤ ∑ r : Fin m, ‖A r i‖ * ‖y‖ := by
        apply Finset.sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y r) (norm_nonneg _)
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  calc
    ‖(embed A y) i‖ ≤ S * ‖y‖ := by simpa [S, Finset.sum_mul] using hsum
    _ ≤ (S + 1) * (1 + ‖y‖) := by nlinarith

lemma one_add_cube_bound {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ (3 : ℕ) ≤ 8 * (1 + r ^ (3 : ℕ)) := by
  nlinarith [sq_nonneg (r - 1), mul_nonneg hr (sq_nonneg (r - 1))]

lemma norm_sub_sub_sub_le (a b c d : ℝ) :
    ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  calc
    ‖a - b - c - d‖ = ‖(a + (-b) + (-c)) + (-d)‖ := by
      congr 1
    _ ≤ ‖a + (-b) + (-c)‖ + ‖-d‖ := norm_add_le _ _
    _ ≤ (‖a + (-b)‖ + ‖-c‖) + ‖-d‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ((‖a‖ + ‖-b‖) + ‖-c‖) + ‖-d‖ := by
      gcongr
      exact norm_add_le _ _
    _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by simp [norm_neg, add_assoc]

lemma hermiteTensorEntry_three_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ p) := by
  obtain ⟨C0, hC0, h0⟩ := embed_coord_polynomial_growth A (I 0)
  obtain ⟨C1, hC1, h1⟩ := embed_coord_polynomial_growth A (I 1)
  obtain ⟨C2, hC2, h2⟩ := embed_coord_polynomial_growth A (I 2)
  let cprod : ℝ := C0 * C1 * C2
  let csum : ℝ := C0 + C1 + C2
  refine ⟨8 * (cprod + csum), 3, ?_, by norm_num, ?_⟩
  · dsimp [cprod, csum]
    positivity
  intro y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have h0y : ‖(embed A y) (I 0)‖ ≤ C0 * (1 + ‖y‖) := h0 y
  have h1y : ‖(embed A y) (I 1)‖ ≤ C1 * (1 + ‖y‖) := h1 y
  have h2y : ‖(embed A y) (I 2)‖ ≤ C2 * (1 + ‖y‖) := h2 y
  have hd2 :
      ‖(if I 0 = I 1 then (embed A y) (I 2) else 0)‖ ≤ C2 * (1 + ‖y‖) := by
    by_cases h : I 0 = I 1
    · simpa [h, Real.norm_eq_abs] using h2y
    · simp [h]
      positivity
  have hd3 :
      ‖(if I 0 = I 2 then (embed A y) (I 1) else 0)‖ ≤ C1 * (1 + ‖y‖) := by
    by_cases h : I 0 = I 2
    · simpa [h, Real.norm_eq_abs] using h1y
    · simp [h]
      positivity
  have hd4 :
      ‖(if I 1 = I 2 then (embed A y) (I 0) else 0)‖ ≤ C0 * (1 + ‖y‖) := by
    by_cases h : I 1 = I 2
    · simpa [h, Real.norm_eq_abs] using h0y
    · simp [h]
      positivity
  have hprod :
      ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2)‖ ≤
        (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) * (C2 * (1 + ‖y‖)) := by
    calc
      ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2)‖ =
          ‖(embed A y) (I 0)‖ * ‖(embed A y) (I 1)‖ * ‖(embed A y) (I 2)‖ := by
            simp [norm_mul]
      _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) * (C2 * (1 + ‖y‖)) := by
            gcongr
  rw [hermiteTensorEntry_three]
  have hmain :
      ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) -
          (if I 0 = I 1 then (embed A y) (I 2) else 0) -
          (if I 0 = I 2 then (embed A y) (I 1) else 0) -
          (if I 1 = I 2 then (embed A y) (I 0) else 0)‖ ≤
        cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := by
    calc
      _ ≤ ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2)‖ +
          ‖if I 0 = I 1 then (embed A y) (I 2) else 0‖ +
          ‖if I 0 = I 2 then (embed A y) (I 1) else 0‖ +
          ‖if I 1 = I 2 then (embed A y) (I 0) else 0‖ :=
            norm_sub_sub_sub_le _ _ _ _
      _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) * (C2 * (1 + ‖y‖)) +
          C2 * (1 + ‖y‖) + C1 * (1 + ‖y‖) + C0 * (1 + ‖y‖) := by
            gcongr
      _ = cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := by
            dsimp [cprod, csum]
            ring
  have hpow : (1 + ‖y‖) ^ (3 : ℕ) ≤ 8 * (1 + ‖y‖ ^ (3 : ℕ)) :=
    one_add_cube_bound hy
  have hlin : 1 + ‖y‖ ≤ 8 * (1 + ‖y‖ ^ (3 : ℕ)) := by
    have hbase : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ (3 : ℕ) := by
      nlinarith [sq_nonneg ‖y‖, mul_nonneg hy (sq_nonneg ‖y‖)]
    exact hbase.trans hpow
  have hP : 0 ≤ cprod := by dsimp [cprod]; positivity
  have hS : 0 ≤ csum := by dsimp [csum]; positivity
  have hbound :
      ‖(embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2) -
          (if I 0 = I 1 then (embed A y) (I 2) else 0) -
          (if I 0 = I 2 then (embed A y) (I 1) else 0) -
          (if I 1 = I 2 then (embed A y) (I 0) else 0)‖ ≤
        8 * (cprod + csum) * (1 + ‖y‖ ^ (3 : ℕ)) := by
    calc
      _ ≤ cprod * (1 + ‖y‖) ^ (3 : ℕ) + csum * (1 + ‖y‖) := hmain
      _ ≤ cprod * (8 * (1 + ‖y‖ ^ (3 : ℕ))) +
          csum * (8 * (1 + ‖y‖ ^ (3 : ℕ))) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hpow hP)
              (mul_le_mul_of_nonneg_left hlin hS)
      _ ≤ 8 * (cprod + csum) * (1 + ‖y‖ ^ (3 : ℕ)) := by
        ring_nf
        exact le_rfl
  simpa [Real.rpow_natCast] using hbound

lemma contDiff_hermiteTensorEntry_three {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) :
    ContDiff ℝ 1 (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) := by
  have hentry : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
      (fun y =>
        (embed A y) (I 0) * (embed A y) (I 1) * (embed A y) (I 2)
          - (if I 0 = I 1 then (embed A y) (I 2) else 0)
          - (if I 0 = I 2 then (embed A y) (I 1) else 0)
          - (if I 1 = I 2 then (embed A y) (I 0) else 0)) := by
    funext y
    exact hermiteTensorEntry_three (embed A y) I
  rw [hentry]
  have hlin (i : Fin n) (y : Fin m → ℝ) :
      (embed A y) i = ∑ r : Fin m, A r i * y r := by
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [hlin]
  by_cases h01 : I 0 = I 1 <;> by_cases h02 : I 0 = I 2 <;>
    by_cases h12 : I 1 = I 2 <;> simp [h01, h02, h12, eq_comm] <;> fun_prop

set_option maxHeartbeats 2000000 in
lemma hermiteTensorEntry_three_fderiv_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
  obtain ⟨C0, hC0, h0⟩ := embed_coord_polynomial_growth A (I 0)
  obtain ⟨C1, hC1, h1⟩ := embed_coord_polynomial_growth A (I 1)
  obtain ⟨C2, hC2, h2⟩ := embed_coord_polynomial_growth A (I 2)
  let D : Fin m → ℝ := fun a =>
    ‖A a (I 0)‖ * (C1 * C2 + 1) +
      ‖A a (I 1)‖ * (C0 * C2 + 1) +
      ‖A a (I 2)‖ * (C0 * C1 + 1)
  let Dsum : ℝ := ∑ a : Fin m, D a
  have hD_nonneg (a : Fin m) : 0 ≤ D a := by
    dsimp [D]
    positivity
  have hDsum_nonneg : 0 ≤ Dsum := by
    dsimp [Dsum]
    exact Finset.sum_nonneg (fun a _ => hD_nonneg a)
  refine ⟨8 * (Dsum + 1), 3, ?_, by norm_num, ?_⟩
  · positivity
  intro y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hcont : ContDiff ℝ 1
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) :=
    contDiff_hermiteTensorEntry_three A I
  have hbracket (j k : Fin 3) (Cj Ck : ℝ)
      (hCj : 0 < Cj) (hCk : 0 < Ck)
      (hj : ∀ z : Fin m → ℝ, ‖(embed A z) (I j)‖ ≤ Cj * (1 + ‖z‖))
      (hk : ∀ z : Fin m → ℝ, ‖(embed A z) (I k)‖ ≤ Ck * (1 + ‖z‖)) :
      ∀ z : Fin m → ℝ,
        ‖(embed A z) (I j) * (embed A z) (I k) -
            (if I j = I k then 1 else 0)‖ ≤
          (Cj * Ck + 1) * (1 + ‖z‖) ^ (2 : ℕ) := by
    intro z
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    have hprod :
        ‖(embed A z) (I j) * (embed A z) (I k)‖ ≤
          (Cj * (1 + ‖z‖)) * (Ck * (1 + ‖z‖)) := by
      calc
        ‖(embed A z) (I j) * (embed A z) (I k)‖ =
            ‖(embed A z) (I j)‖ * ‖(embed A z) (I k)‖ := by simp [norm_mul]
        _ ≤ (Cj * (1 + ‖z‖)) * (Ck * (1 + ‖z‖)) := by
          exact mul_le_mul (hj z) (hk z) (norm_nonneg _) (by positivity)
    have hite : ‖(if I j = I k then (1 : ℝ) else 0)‖ ≤ 1 := by
      by_cases h : I j = I k <;> simp [h]
    have hbase : 1 ≤ (1 + ‖z‖) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg ‖z‖, hz]
    calc
      ‖(embed A z) (I j) * (embed A z) (I k) -
          (if I j = I k then 1 else 0)‖ ≤
          ‖(embed A z) (I j) * (embed A z) (I k)‖ +
            ‖if I j = I k then (1 : ℝ) else 0‖ := by
              simpa using (norm_sub_sub_sub_le
                ((embed A z) (I j) * (embed A z) (I k))
                (if I j = I k then (1 : ℝ) else 0) 0 0)
      _ ≤ (Cj * (1 + ‖z‖)) * (Ck * (1 + ‖z‖)) + 1 := by
            exact add_le_add hprod hite
      _ = Cj * Ck * (1 + ‖z‖) ^ (2 : ℕ) + 1 := by ring
      _ ≤ (Cj * Ck + 1) * (1 + ‖z‖) ^ (2 : ℕ) := by
            calc
              Cj * Ck * (1 + ‖z‖) ^ (2 : ℕ) + 1 ≤
                  Cj * Ck * (1 + ‖z‖) ^ (2 : ℕ) +
                    (1 + ‖z‖) ^ (2 : ℕ) :=
                add_le_add (le_refl _) hbase
              _ = (Cj * Ck + 1) * (1 + ‖z‖) ^ (2 : ℕ) := by ring
  have hgrad (a : Fin m) :
      ∀ z : Fin m → ℝ,
        ‖gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a‖ ≤
          D a * (1 + ‖z‖) ^ (2 : ℕ) := by
    intro z
    rw [gradient_hermiteTensorEntry_three]
    have hb0 := hbracket 1 2 C1 C2 hC1 hC2 h1 h2 z
    have hb1 := hbracket 0 2 C0 C2 hC0 hC2 h0 h2 z
    have hb2 := hbracket 0 1 C0 C1 hC0 hC1 h0 h1 z
    have hsum :
        ‖A a (I 0) * ((embed A z) (I 1) * (embed A z) (I 2) -
            (if I 1 = I 2 then 1 else 0)) +
          A a (I 1) * ((embed A z) (I 0) * (embed A z) (I 2) -
            (if I 0 = I 2 then 1 else 0)) +
          A a (I 2) * ((embed A z) (I 0) * (embed A z) (I 1) -
            (if I 0 = I 1 then 1 else 0))‖ ≤
        ‖A a (I 0) * ((embed A z) (I 1) * (embed A z) (I 2) -
            (if I 1 = I 2 then 1 else 0))‖ +
          ‖A a (I 1) * ((embed A z) (I 0) * (embed A z) (I 2) -
            (if I 0 = I 2 then 1 else 0))‖ +
          ‖A a (I 2) * ((embed A z) (I 0) * (embed A z) (I 1) -
            (if I 0 = I 1 then 1 else 0))‖ := by
      calc
        _ ≤ ‖A a (I 0) * ((embed A z) (I 1) * (embed A z) (I 2) -
            (if I 1 = I 2 then 1 else 0)) +
              A a (I 1) * ((embed A z) (I 0) * (embed A z) (I 2) -
                (if I 0 = I 2 then 1 else 0))‖ +
            ‖A a (I 2) * ((embed A z) (I 0) * (embed A z) (I 1) -
              (if I 0 = I 1 then 1 else 0))‖ := norm_add_le _ _
        _ ≤ (‖A a (I 0) * ((embed A z) (I 1) * (embed A z) (I 2) -
              (if I 1 = I 2 then 1 else 0))‖ +
            ‖A a (I 1) * ((embed A z) (I 0) * (embed A z) (I 2) -
              (if I 0 = I 2 then 1 else 0))‖) +
            ‖A a (I 2) * ((embed A z) (I 0) * (embed A z) (I 1) -
              (if I 0 = I 1 then 1 else 0))‖ := by
                gcongr
                exact norm_add_le _ _
    calc
      _ ≤ _ := hsum
      _ ≤ (‖A a (I 0)‖ * (C1 * C2 + 1) +
          ‖A a (I 1)‖ * (C0 * C2 + 1) +
          ‖A a (I 2)‖ * (C0 * C1 + 1)) * (1 + ‖z‖) ^ (2 : ℕ) := by
            have ha0 := mul_le_mul_of_nonneg_left hb0 (norm_nonneg (A a (I 0)))
            have ha1 := mul_le_mul_of_nonneg_left hb1 (norm_nonneg (A a (I 1)))
            have ha2 := mul_le_mul_of_nonneg_left hb2 (norm_nonneg (A a (I 2)))
            simp only [norm_mul] at ha0 ha1 ha2 ⊢
            calc
              _ ≤ ‖A a (I 0)‖ * ((C1 * C2 + 1) * (1 + ‖z‖) ^ (2 : ℕ)) +
                  ‖A a (I 1)‖ * ((C0 * C2 + 1) * (1 + ‖z‖) ^ (2 : ℕ)) +
                  ‖A a (I 2)‖ * ((C0 * C1 + 1) * (1 + ‖z‖) ^ (2 : ℕ)) := by
                    exact add_le_add (add_le_add ha0 ha1) ha2
              _ = _ := by ring
      _ = D a * (1 + ‖z‖) ^ (2 : ℕ) := by rfl
  have hfd : ∀ z : Fin m → ℝ,
      ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z‖ ≤
        Dsum * (1 + ‖z‖) ^ (2 : ℕ) := by
    intro z
    calc
      _ ≤ ∑ a : Fin m,
          ‖gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) hcont z
      _ ≤ ∑ a : Fin m, D a * (1 + ‖z‖) ^ (2 : ℕ) := by
        exact Finset.sum_le_sum (fun a _ => hgrad a z)
      _ = Dsum * (1 + ‖z‖) ^ (2 : ℕ) := by
        simp [Dsum, Finset.sum_mul]
  have hpow : (1 + ‖y‖) ^ (2 : ℕ) ≤ 8 * (1 + ‖y‖ ^ (3 : ℕ)) := by
    have hbase : (1 + ‖y‖) ^ (2 : ℕ) ≤ (1 + ‖y‖) ^ (3 : ℕ) := by
      nlinarith [sq_nonneg ‖y‖, mul_nonneg hy (sq_nonneg ‖y‖)]
    exact hbase.trans (one_add_cube_bound hy)
  calc
    ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) y‖ ≤
        Dsum * (1 + ‖y‖) ^ (2 : ℕ) := hfd y
    _ ≤ Dsum * (8 * (1 + ‖y‖ ^ (3 : ℕ))) :=
      mul_le_mul_of_nonneg_left hpow hDsum_nonneg
    _ ≤ 8 * (Dsum + 1) * (1 + ‖y‖ ^ (3 : ℕ)) := by
      have hfactor : 0 ≤ 1 + ‖y‖ ^ (3 : ℕ) := by positivity
      nlinarith
    _ ≤ 8 * (Dsum + 1) * (1 + ‖y‖ ^ (3 : ℝ)) := by
      simp

set_option maxHeartbeats 2000000 in
lemma integral_hermiteTensorEntry_three_mul_coord_gaussianIBP {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a
          ∂(_root_.gaussianPi m) := by
  obtain ⟨C, p, hC, hp, hgrowth⟩ := hermiteTensorEntry_three_polynomial_growth A I
  obtain ⟨C', p', hC', hp', hgrad_growth⟩ :=
    hermiteTensorEntry_three_fderiv_polynomial_growth A I
  have hgrowth' : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ, ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ p) :=
    ⟨C, p, hC, hp, hgrowth⟩
  have hgrad_growth' : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
          C * (1 + ‖y‖ ^ p) :=
    ⟨C', p', hC', hp', hgrad_growth⟩
  have hcont : ContDiff ℝ 1
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) :=
    contDiff_hermiteTensorEntry_three A I
  have h := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I)
    (i := a) hcont.differentiable_one hgrowth' hgrad_growth'
  have h' :
      ∫ y : Fin m → ℝ, y a * hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using h
  simpa [mul_comm] using h'

lemma integral_hermiteTensorEntry_two_pair {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    ∫ y : Fin m → ℝ,
        (embed A y) i * (embed A y) j - (if i = j then 1 else 0)
          ∂(_root_.gaussianPi m) =
      (∑ r : Fin m, A r i * A r j) - (if i = j then 1 else 0) := by
  let pair : Fin 2 → Fin n := Fin.cases i (fun _ : Fin 1 => j)
  have h := integral_hermiteTensorEntry_embed_two A pair
  have hp0 : pair 0 = i := by
    simp [pair]
  have hp1 : pair 1 = j := by
    dsimp [pair]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]
  have hentry : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) pair) =
      (fun y => (embed A y) i * (embed A y) j - (if i = j then 1 else 0)) := by
    funext y
    rw [hermiteTensorEntry_two]
    rw [hp0, hp1]
  rw [hentry] at h
  rw [hp0, hp1] at h
  exact h

lemma integrable_hermiteTensorEntry_two_pair {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    Integrable
      (fun y : Fin m → ℝ =>
        (embed A y) i * (embed A y) j - (if i = j then 1 else 0))
      (_root_.gaussianPi m) := by
  have hcoord (k : Fin n) :
      (fun y : Fin m → ℝ => (embed A y) k) =
        (fun y => Gaussian.linearFunctional (fun r : Fin m => A r k) y) := by
    funext y
    simp [embed, Gaussian.linearFunctional, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hmem_i : MemLp
      (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r i) y) 2
      (_root_.gaussianPi m) :=
    (memLp_two_iff_integrable_sq
      (Gaussian.linearFunctional_measurable (fun r : Fin m => A r i)).aestronglyMeasurable).2
      (Gaussian.integrable_sq_linearFunctional (fun r : Fin m => A r i))
  have hmem_j : MemLp
      (fun y : Fin m → ℝ => Gaussian.linearFunctional (fun r : Fin m => A r j) y) 2
      (_root_.gaussianPi m) :=
    (memLp_two_iff_integrable_sq
      (Gaussian.linearFunctional_measurable (fun r : Fin m => A r j)).aestronglyMeasurable).2
      (Gaussian.integrable_sq_linearFunctional (fun r : Fin m => A r j))
  have hprod : Integrable
      (fun y : Fin m → ℝ => (embed A y) i * (embed A y) j)
      (_root_.gaussianPi m) := by
    rw [show (fun y : Fin m → ℝ => (embed A y) i * (embed A y) j) =
      (fun y => Gaussian.linearFunctional (fun r : Fin m => A r i) y *
        Gaussian.linearFunctional (fun r : Fin m => A r j) y) by
          funext y
          rw [congrFun (hcoord i) y, congrFun (hcoord j) y]]
    exact hmem_i.integrable_mul hmem_j
  have hsub :
      (fun y : Fin m → ℝ =>
        (embed A y) i * (embed A y) j - (if i = j then 1 else 0)) =
      (fun y => (embed A y) i * (embed A y) j) -
        (fun _ => (if i = j then 1 else 0)) := by
    funext y
    rfl
  rw [hsub]
  exact hprod.sub (integrable_const _)

set_option maxHeartbeats 2000000 in
lemma integral_gradient_hermiteTensorEntry_three {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a
          ∂(_root_.gaussianPi m) =
      A a (I 0) * ((∑ r : Fin m, A r (I 1) * A r (I 2)) -
        (if I 1 = I 2 then 1 else 0)) +
      A a (I 1) * ((∑ r : Fin m, A r (I 0) * A r (I 2)) -
        (if I 0 = I 2 then 1 else 0)) +
      A a (I 2) * ((∑ r : Fin m, A r (I 0) * A r (I 1)) -
        (if I 0 = I 1 then 1 else 0)) := by
  let b0 : (Fin m → ℝ) → ℝ := fun y =>
    (embed A y) (I 1) * (embed A y) (I 2) - (if I 1 = I 2 then 1 else 0)
  let b1 : (Fin m → ℝ) → ℝ := fun y =>
    (embed A y) (I 0) * (embed A y) (I 2) - (if I 0 = I 2 then 1 else 0)
  let b2 : (Fin m → ℝ) → ℝ := fun y =>
    (embed A y) (I 0) * (embed A y) (I 1) - (if I 0 = I 1 then 1 else 0)
  have hb0 : Integrable b0 (_root_.gaussianPi m) := by
    simpa [b0] using integrable_hermiteTensorEntry_two_pair A (I 1) (I 2)
  have hb1 : Integrable b1 (_root_.gaussianPi m) := by
    simpa [b1] using integrable_hermiteTensorEntry_two_pair A (I 0) (I 2)
  have hb2 : Integrable b2 (_root_.gaussianPi m) := by
    simpa [b2] using integrable_hermiteTensorEntry_two_pair A (I 0) (I 1)
  have hterm0 : Integrable (fun y => A a (I 0) * b0 y) (_root_.gaussianPi m) :=
    hb0.const_mul _
  have hterm1 : Integrable (fun y => A a (I 1) * b1 y) (_root_.gaussianPi m) :=
    hb1.const_mul _
  have hterm2 : Integrable (fun y => A a (I 2) * b2 y) (_root_.gaussianPi m) :=
    hb2.const_mul _
  have hpoint :
      (fun y : Fin m → ℝ =>
        gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a) =
      (fun y => A a (I 0) * b0 y + A a (I 1) * b1 y + A a (I 2) * b2 y) := by
    funext y
    simpa [b0, b1, b2] using gradient_hermiteTensorEntry_three A I a y
  rw [hpoint]
  have hsumfun :
      (fun y : Fin m → ℝ =>
        A a (I 0) * b0 y + A a (I 1) * b1 y + A a (I 2) * b2 y) =
      ((fun y : Fin m → ℝ => A a (I 0) * b0 y) +
        (fun y : Fin m → ℝ => A a (I 1) * b1 y)) +
        (fun y : Fin m → ℝ => A a (I 2) * b2 y) := by
    funext y
    rfl
  rw [hsumfun]
  calc
    ∫ y : Fin m → ℝ,
        (((fun y : Fin m → ℝ => A a (I 0) * b0 y) +
          (fun y : Fin m → ℝ => A a (I 1) * b1 y)) +
          (fun y : Fin m → ℝ => A a (I 2) * b2 y)) y
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
          ((fun y : Fin m → ℝ => A a (I 0) * b0 y) +
            (fun y : Fin m → ℝ => A a (I 1) * b1 y)) y
            ∂(_root_.gaussianPi m) +
        ∫ y : Fin m → ℝ, A a (I 2) * b2 y ∂(_root_.gaussianPi m) := by
          simpa only [Pi.add_apply] using
            (MeasureTheory.integral_add (hterm0.add hterm1) hterm2)
    _ = (∫ y : Fin m → ℝ, A a (I 0) * b0 y ∂(_root_.gaussianPi m) +
          ∫ y : Fin m → ℝ, A a (I 1) * b1 y ∂(_root_.gaussianPi m)) +
        ∫ y : Fin m → ℝ, A a (I 2) * b2 y ∂(_root_.gaussianPi m) := by
          have h01 :
              ∫ y : Fin m → ℝ,
                  ((fun y : Fin m → ℝ => A a (I 0) * b0 y) +
                    (fun y : Fin m → ℝ => A a (I 1) * b1 y)) y
                    ∂(_root_.gaussianPi m) =
                ∫ y : Fin m → ℝ, A a (I 0) * b0 y ∂(_root_.gaussianPi m) +
                  ∫ y : Fin m → ℝ, A a (I 1) * b1 y ∂(_root_.gaussianPi m) := by
            simpa only [Pi.add_apply] using
              (MeasureTheory.integral_add hterm0 hterm1)
          rw [h01]
    _ = A a (I 0) * (∫ y : Fin m → ℝ, b0 y ∂(_root_.gaussianPi m)) +
          A a (I 1) * (∫ y : Fin m → ℝ, b1 y ∂(_root_.gaussianPi m)) +
        A a (I 2) * (∫ y : Fin m → ℝ, b2 y ∂(_root_.gaussianPi m)) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
    _ = _ := by
          rw [integral_hermiteTensorEntry_two_pair, integral_hermiteTensorEntry_two_pair, integral_hermiteTensorEntry_two_pair]

lemma integral_hermiteTensorEntry_three_mul_coord_eq_covariance {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 3 → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a
          ∂(_root_.gaussianPi m) =
      A a (I 0) * ((∑ r : Fin m, A r (I 1) * A r (I 2)) -
        (if I 1 = I 2 then 1 else 0)) +
      A a (I 1) * ((∑ r : Fin m, A r (I 0) * A r (I 2)) -
        (if I 0 = I 2 then 1 else 0)) +
      A a (I 2) * ((∑ r : Fin m, A r (I 0) * A r (I 1)) -
        (if I 0 = I 1 then 1 else 0)) := by
  exact (integral_hermiteTensorEntry_three_mul_coord_gaussianIBP A I a).trans
    (integral_gradient_hermiteTensorEntry_three A I a)

/-! ## The co-isometric hyperplane specialization -/

set_option maxHeartbeats 1000000 in
lemma integral_hermiteTensorEntry_three_mul_coord_eq_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (I : Fin 3 → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a
          ∂(_root_.gaussianPi m) =
      -(A a (I 0) * (θ (I 1) * θ (I 2)) +
        A a (I 1) * (θ (I 0) * θ (I 2)) +
        A a (I 2) * (θ (I 0) * θ (I 1))) := by
  rw [integral_hermiteTensorEntry_three_mul_coord_eq_covariance]
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hentry (i j : Fin n) :
      (∑ r : Fin m, A r i * A r j) - (if i = j then 1 else 0) =
        -(θ i * θ j) := by
    have hmatI := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hmatI
    rw [hmatI]
    simp only [projPerpMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hentry (I 1) (I 2), hentry (I 0) (I 2), hentry (I 0) (I 1)]
  ring

/-! ## The degree-one coefficient of the restricted degree-three source -/

lemma hermiteCoeff_one_restrictPoly_levelTruncMv_three {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (a : Fin m) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
        (unitMultiIndex (n := m) a) =
      (6 : ℝ)⁻¹ *
        ∑ I : Fin 3 → Fin n, barycenter 3 f I * (
          A a (I 0) * ((∑ r : Fin m, A r (I 1) * A r (I 2)) -
            (if I 1 = I 2 then 1 else 0)) +
          A a (I 1) * ((∑ r : Fin m, A r (I 0) * A r (I 2)) -
            (if I 0 = I 2 then 1 else 0)) +
          A a (I 2) * ((∑ r : Fin m, A r (I 0) * A r (I 1)) -
            (if I 0 = I 1 then 1 else 0))) := by
  have hcoeff :
      hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
          (unitMultiIndex (n := m) a) =
        ∫ y : Fin m → ℝ,
          mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)) y * y a
            ∂(_root_.gaussianPi m) := by
    unfold hermiteCoeff
    have hden :
        (∏ j : Fin m,
          Real.sqrt (((unitMultiIndex (n := m) a j).factorial : ℕ) : ℝ)) = 1 := by
      classical
      have hsqrt : ∀ j : Fin m,
          Real.sqrt (((unitMultiIndex (n := m) a j).factorial : ℕ) : ℝ) = 1 := by
        intro j
        by_cases haj : a = j
        · subst haj
          simp [unitMultiIndex]
        · simp [unitMultiIndex, haj]
      simp [hsqrt]
    simp [hermiteMulti_unitMultiIndex (n := m) a, hden, mul_comm]
  rw [hcoeff, ← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
  change (∫ y : Fin m → ℝ,
      mvEval (tensorPolyOfBarycenter (barycenter 3 f)) (embed A y) * y a
        ∂(_root_.gaussianPi m)) = _
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (tensorPolyOfBarycenter (barycenter 3 f)) (embed A y) * y a) =
      (fun y : Fin m → ℝ =>
        (6 : ℝ)⁻¹ * ∑ I : Fin 3 → Fin n,
          barycenter 3 f I * (hermiteTensorEntry (embed A y) I * y a)) := by
    funext y
    rw [mvEval_tensorPolyOfBarycenter]
    calc
      ((Nat.factorial 3 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n, barycenter 3 f I *
            hermiteTensorEntry (embed A y) I) * y a =
          (6 : ℝ)⁻¹ *
            ((∑ I : Fin 3 → Fin n, barycenter 3 f I *
              hermiteTensorEntry (embed A y) I) * y a) := by
              norm_num [Nat.factorial]
              ring
      _ = (6 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n,
            (barycenter 3 f I * hermiteTensorEntry (embed A y) I) * y a := by
              rw [Finset.sum_mul]
      _ = (6 : ℝ)⁻¹ * ∑ I : Fin 3 → Fin n,
          barycenter 3 f I * (hermiteTensorEntry (embed A y) I * y a) := by
            congr 1
            apply Finset.sum_congr rfl
            intro I hI
            ring
  rw [hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_three_mul_coord_eq_covariance]
  · intro I hI
    have hpoly : MemLp
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) 2
        (_root_.gaussianPi m) := by
      have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx I)))
      have hfun :
          (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
            mvEval (restrictPoly A (hermiteMv (multIdx I))) := by
        funext y
        rw [mvEval_restrictPoly]
        simpa [hermiteTensorEntry] using
          (congrFun (mvEval_hermiteMv (n := n) (multIdx I)) (embed A y)).symm
      rw [hfun]
      exact hmem
    have hcoord : MemLp (fun y : Fin m → ℝ => y a) 2 (_root_.gaussianPi m) := by
      let c : Fin m → ℝ := fun r => if r = a then 1 else 0
      have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) 2
          (_root_.gaussianPi m) :=
        (memLp_two_iff_integrable_sq
          (Gaussian.linearFunctional_measurable c).aestronglyMeasurable).2
          (Gaussian.integrable_sq_linearFunctional c)
      have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional c y) =
          (fun y : Fin m → ℝ => y a) := by
        funext y
        simp [c, Gaussian.linearFunctional]
      rw [← hfun]
      exact hmem
    have hprod := hpoly.integrable_mul hcoord
    exact hprod.const_mul (barycenter 3 f I)

set_option maxHeartbeats 1000000 in
lemma hermiteCoeff_one_restrictPoly_levelTruncMv_three_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a : Fin m) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
        (unitMultiIndex (n := m) a) =
      -(6 : ℝ)⁻¹ *
        ∑ I : Fin 3 → Fin n, barycenter 3 f I * (
          A a (I 0) * (θ (I 1) * θ (I 2)) +
          A a (I 1) * (θ (I 0) * θ (I 2)) +
          A a (I 2) * (θ (I 0) * θ (I 1))) := by
  rw [hermiteCoeff_one_restrictPoly_levelTruncMv_three]
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  have hentry (i j : Fin n) :
      (∑ r : Fin m, A r i * A r j) - (if i = j then 1 else 0) =
        -(θ i * θ j) := by
    have hmatI := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hmatI
    rw [hmatI]
    simp only [projPerpMatrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have hsum : ∀ I : Fin 3 → Fin n,
      (A a (I 0) * ((∑ r : Fin m, A r (I 1) * A r (I 2)) -
          (if I 1 = I 2 then 1 else 0)) +
        A a (I 1) * ((∑ r : Fin m, A r (I 0) * A r (I 2)) -
          (if I 0 = I 2 then 1 else 0)) +
        A a (I 2) * ((∑ r : Fin m, A r (I 0) * A r (I 1)) -
          (if I 0 = I 1 then 1 else 0))) =
        -(A a (I 0) * (θ (I 1) * θ (I 2)) +
          A a (I 1) * (θ (I 0) * θ (I 2)) +
          A a (I 2) * (θ (I 0) * θ (I 1))) := by
    intro I
    rw [hentry (I 1) (I 2), hentry (I 0) (I 2), hentry (I 0) (I 1)]
    ring
  simp_rw [hsum]
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib]
  ring

lemma levelMultiIndexFinset_one_eq_image_unitMultiIndex {n : ℕ} :
    levelMultiIndexFinset n 1 =
      (Finset.univ.image (unitMultiIndex (n := n))) := by
  classical
  ext α
  constructor
  · intro hα
    have hdeg : multiDegree (n := n) α = 1 :=
      mem_levelMultiIndexFinset_iff.1 hα
    have hsum_ne : (∑ i : Fin n, α i) ≠ 0 := by
      rw [show (∑ i : Fin n, α i) = 1 by exact hdeg]
      exact one_ne_zero
    obtain ⟨a, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hsubdeg : multiDegree (n := n) (subUnit (n := n) α a) = 0 := by
      have h := multiDegree_subUnit (n := n) α a
        (Nat.one_le_iff_ne_zero.2 ha.2)
      simpa [hdeg] using h
    have hsum0 : ∑ j : Fin n, subUnit (n := n) α a j = 0 := by
      exact hsubdeg
    have hterm0 :=
      (Finset.sum_eq_zero_iff (s := Finset.univ)
        (f := fun j : Fin n => subUnit (n := n) α a j)).1 hsum0
    have hsubzero : subUnit (n := n) α a = 0 := by
      funext j
      simpa [Pi.zero_apply] using hterm0 j (Finset.mem_univ j)
    rcases (subUnit_eq_zero_iff (n := n) α a).1 hsubzero with hzero | hunit
    · exfalso
      rw [hzero, multiDegree_zero] at hdeg
      omega
    · exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, hunit.symm⟩
  · intro hα
    rcases Finset.mem_image.1 hα with ⟨a, ha, rfl⟩
    exact mem_levelMultiIndexFinset_iff.2 (multiDegree_unitMultiIndex a)

lemma norm_sq_levelProjL2_one_mvL2_eq_sum_unit_coeff {m : ℕ}
    (p : MvPolynomial (Fin m) ℝ) :
    ‖levelProjL2 (n := m) 1 (mvL2 p)‖ ^ 2 =
      ∑ a : Fin m,
        (hermiteCoeff (n := m) (mvEval p) (unitMultiIndex (n := m) a)) ^ 2 := by
  rw [norm_sq_levelProjL2]
  have hcoeff (α : Fin m → ℕ) :
      ⟪hermiteL2 (n := m) α, mvL2 p⟫_ℝ =
        hermiteCoeff (n := m) (mvEval p) α := by
    symm
    exact hermiteCoeff_eq_inner_hermiteL2_toLp (mvEval p)
      (memLp_mvEval p) α
  simp_rw [hcoeff]
  rw [levelMultiIndexFinset_one_eq_image_unitMultiIndex]
  rw [Finset.sum_image]
  · intro a ha b hb hab
    by_contra hne
    have hval := congrFun hab a
    simp [unitMultiIndex, Ne.symm hne] at hval

set_option maxHeartbeats 1000000 in
lemma norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_three_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f)))‖ ^ 2 =
      ∑ a : Fin m,
        (-(6 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n, barycenter 3 f I * (
            A a (I 0) * (θ (I 1) * θ (I 2)) +
            A a (I 1) * (θ (I 0) * θ (I 2)) +
            A a (I 2) * (θ (I 0) * θ (I 1)))) ^ 2 := by
  rw [norm_sq_levelProjL2_one_mvL2_eq_sum_unit_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hermiteCoeff_one_restrictPoly_levelTruncMv_three_of_normal
    hmn A hA hθ hAθ f a]

lemma mvEval_levelTruncMv_neg_of_odd {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hk : Odd k) (x : Fin n → ℝ) :
    mvEval (levelTruncMv (n := n) k f) (-x) =
      -mvEval (levelTruncMv (n := n) k f) x := by
  classical
  rw [mvEval_levelTruncMv]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro α hα
  rw [hermiteNormalizedMulti_neg]
  have hdeg : multiDegree (n := n) α = k :=
    mem_levelMultiIndexFinset_iff.1 hα
  rw [hdeg, hk.neg_one_pow]
  ring

lemma embed_neg_of_linear {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) :
    embed A (-x) = -(embed A x) := by
  funext i
  simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma mvEval_restrictPoly_levelTruncMv_neg_of_odd {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (hk : Odd k)
    (x : Fin m → ℝ) :
    mvEval (restrictPoly A (levelTruncMv (n := n) k f)) (-x) =
      -mvEval (restrictPoly A (levelTruncMv (n := n) k f)) x := by
  rw [mvEval_restrictPoly]
  change mvEval (levelTruncMv (n := n) k f) (embed A (-x)) =
    -mvEval (levelTruncMv (n := n) k f) (embed A x)
  rw [embed_neg_of_linear]
  exact mvEval_levelTruncMv_neg_of_odd f hk (embed A x)

lemma hermiteCoeff_zero_restrictPoly_levelTruncMv_three
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f))) (0 : Fin m → ℕ) = 0 := by
  apply hermiteCoeff_eq_zero_of_even_of_antisymm
    (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
    (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
  · exact Filter.Eventually.of_forall
      (mvEval_restrictPoly_levelTruncMv_neg_of_odd A f (by decide))
  · refine ⟨0, ?_⟩
    simp [multiDegree]

lemma levelProjL2_zero_restrictPoly_levelTruncMv_three
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f))) = 0 := by
  have hcoeff := hermiteCoeff_zero_restrictPoly_levelTruncMv_three A f
  have hnorm :
      ‖levelProjL2 (n := m) 0
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f)))‖ ^ 2 = 0 := by
    rw [norm_sq_levelProjL2_zero_mvL2_eq_hermiteCoeff_zero, hcoeff]
    norm_num
  have hzero : ‖levelProjL2 (n := m) 0
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f)))‖ = 0 := by
    nlinarith [hnorm]
  exact norm_eq_zero.mp hzero

lemma levelProjL2_two_restrictPoly_levelTruncMv_three
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f))) = 0 := by
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hcoeff :
      hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f))) α = 0 := by
    apply hermiteCoeff_eq_zero_of_even_of_antisymm
      (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
      (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
    · exact Filter.Eventually.of_forall
        (mvEval_restrictPoly_levelTruncMv_neg_of_odd A f (by decide))
    · have hdeg : multiDegree (n := m) α = 2 :=
        mem_levelMultiIndexFinset_iff.1 hα
      rw [hdeg]
      exact ⟨1, by norm_num⟩
  have hinner :
      ⟪hermiteL2 (n := m) α,
        mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f))⟫_ℝ = 0 := by
    calc
      ⟪hermiteL2 (n := m) α,
          mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f))⟫_ℝ =
          hermiteCoeff (n := m)
            (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f))) α := by
        symm
        exact hermiteCoeff_eq_inner_hermiteL2_toLp
          (mvEval (restrictPoly A (levelTruncMv (n := n) 3 f)))
          (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 3 f))) α
      _ = 0 := hcoeff
  simp [hinner]

set_option maxHeartbeats 1000000 in
lemma norm_sq_lower_levelProjL2_levelDefect_three_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 3,
        ‖levelProjL2 (n := m) r (levelDefect 3 f A hres)‖ ^ 2 =
      ∑ a : Fin m,
        (-(6 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n, barycenter 3 f I * (
            A a (I 0) * (θ (I 1) * θ (I 2)) +
            A a (I 1) * (θ (I 0) * θ (I 2)) +
            A a (I 2) * (θ (I 0) * θ (I 1)))) ^ 2 := by
  rw [show (∑ r ∈ Finset.range 3,
        ‖levelProjL2 (n := m) r (levelDefect 3 f A hres)‖ ^ 2) =
      ‖levelProjL2 (n := m) 0 (levelDefect 3 f A hres)‖ ^ 2 +
        (‖levelProjL2 (n := m) 1 (levelDefect 3 f A hres)‖ ^ 2 +
          ‖levelProjL2 (n := m) 2 (levelDefect 3 f A hres)‖ ^ 2) by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [add_assoc]]
  have hzero : levelProjL2 (n := m) 0 (levelDefect 3 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [levelProjL2_zero_restrictPoly_levelTruncMv_three]
    simp
  have hone :
      ‖levelProjL2 (n := m) 1 (levelDefect 3 f A hres)‖ ^ 2 =
        ‖levelProjL2 (n := m) 1
            (mvL2 (restrictPoly A (levelTruncMv (n := n) 3 f)))‖ ^ 2 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [norm_neg]
  have htwo : levelProjL2 (n := m) 2 (levelDefect 3 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
    rw [levelProjL2_two_restrictPoly_levelTruncMv_three]
    simp
  rw [hzero, hone, htwo]
  simpa [pow_two] using
    (norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_three_of_normal
      hmn A hA hθ hAθ f)

/-- The vector `j ↦ ∂_j (∑_I b_I θ_{I₀} θ_{I₁} θ_{I₂})`, the gradient at `θ` of the cubic form
with coefficient tensor `b`. -/
def degreeThreeLowerVector {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ I : Fin 3 → Fin n, b I * (
    (if I 0 = j then θ (I 1) * θ (I 2) else 0) +
    (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
    (if I 2 = j then θ (I 0) * θ (I 1) else 0))

lemma measurable_degreeThreeLowerVector {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) :
    Measurable (fun θ : Fin n → ℝ => degreeThreeLowerVector b θ j) := by
  unfold degreeThreeLowerVector
  apply Finset.measurable_sum
  intro I hI
  apply measurable_const.mul
  have h0 : Measurable (fun θ : Fin n → ℝ =>
      if I 0 = j then θ (I 1) * θ (I 2) else 0) := by
    by_cases h : I 0 = j
    · simp [h]
      fun_prop
    · simp [h]
  have h1 : Measurable (fun θ : Fin n → ℝ =>
      if I 1 = j then θ (I 0) * θ (I 2) else 0) := by
    by_cases h : I 1 = j
    · simp [h]
      fun_prop
    · simp [h]
  have h2 : Measurable (fun θ : Fin n → ℝ =>
      if I 2 = j then θ (I 0) * θ (I 1) else 0) := by
    by_cases h : I 2 = j
    · simp [h]
      fun_prop
    · simp [h]
  exact (h0.add h1).add h2

lemma degreeThreeLowerContraction_eq_row_mul_vector {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) (a : Fin m) :
    ∑ I : Fin 3 → Fin n, b I * (
        A a (I 0) * (θ (I 1) * θ (I 2)) +
        A a (I 1) * (θ (I 0) * θ (I 2)) +
        A a (I 2) * (θ (I 0) * θ (I 1))) =
      ∑ j : Fin n, A a j * degreeThreeLowerVector b θ j := by
  classical
  unfold degreeThreeLowerVector
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  simp only [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

lemma sum_rows_sq_eq_projection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ a : Fin m, (∑ j : Fin n, A a j * v j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (A.transpose * A) i j := by
  classical
  simp only [pow_two]
  calc
    ∑ a : Fin m, (∑ i : Fin n, A a i * v i) *
        (∑ j : Fin n, A a j * v j) =
      ∑ a : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        (A a i * v i) * (A a j * v j) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m,
        (A a i * v i) * (A a j * v j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (A.transpose * A) i j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        ∑ a : Fin m, (A a i * v i) * (A a j * v j) =
            ∑ a : Fin m, v i * v j * (A a i * A a j) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = v i * v j * ∑ a : Fin m, A a i * A a j := by
          rw [Finset.mul_sum]
        _ = v i * v j * (A.transpose * A) i j := by
          congr 2

lemma sum_normal_degreeThree_contraction_sq_eq_projection {m n : ℕ}
    (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (b : (Fin 3 → Fin n) → ℝ) :
    ∑ a : Fin m,
        (-(6 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n, b I * (
            A a (I 0) * (θ (I 1) * θ (I 2)) +
            A a (I 1) * (θ (I 0) * θ (I 2)) +
            A a (I 2) * (θ (I 0) * θ (I 1)))) ^ 2 =
      (-(6 : ℝ)⁻¹) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n,
          degreeThreeLowerVector b θ i * degreeThreeLowerVector b θ j *
            projPerpMatrix θ i j) := by
  have hmat : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  calc
    ∑ a : Fin m,
        (-(6 : ℝ)⁻¹ *
          ∑ I : Fin 3 → Fin n, b I * (
            A a (I 0) * (θ (I 1) * θ (I 2)) +
            A a (I 1) * (θ (I 0) * θ (I 2)) +
            A a (I 2) * (θ (I 0) * θ (I 1)))) ^ 2 =
      ∑ a : Fin m,
        (-(6 : ℝ)⁻¹ * ∑ j : Fin n,
          A a j * degreeThreeLowerVector b θ j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [degreeThreeLowerContraction_eq_row_mul_vector]
    _ = (-(6 : ℝ)⁻¹) ^ 2 *
        ∑ a : Fin m, (∑ j : Fin n,
          A a j * degreeThreeLowerVector b θ j) ^ 2 := by
      simp only [mul_pow]
      rw [← Finset.mul_sum]
    _ = (-(6 : ℝ)⁻¹) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n,
          degreeThreeLowerVector b θ i * degreeThreeLowerVector b θ j *
            (A.transpose * A) i j) := by
      rw [sum_rows_sq_eq_projection]
    _ = (-(6 : ℝ)⁻¹) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n,
          degreeThreeLowerVector b θ i * degreeThreeLowerVector b θ j *
            projPerpMatrix θ i j) := by
      rw [hmat]

/-- `degreeThreeLowerVector` with every product `θ_p θ_q` replaced by `δ_{pq} - Pm p q`; at
`Pm = projPerpMatrix θ = 1 - θθᵀ` it is `degreeThreeLowerVector b θ`. -/
def degreeThreeLowerVectorOfProj {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ I : Fin 3 → Fin n, b I * (
    (if I 0 = j then (if I 1 = I 2 then 1 else 0) - Pm (I 1) (I 2) else 0) +
    (if I 1 = j then (if I 0 = I 2 then 1 else 0) - Pm (I 0) (I 2) else 0) +
    (if I 2 = j then (if I 0 = I 1 then 1 else 0) - Pm (I 0) (I 1) else 0))

/-- The quadratic form `(1/6)² · vᵀ Pm v` with `v = degreeThreeLowerVectorOfProj b Pm`.  At
`Pm = 1 - θθᵀ` it is the lower-level mass of the degree-three defect for a hyperplane with unit
normal `θ`. -/
def degreeThreeLowerProjectionForm {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (-(6 : ℝ)⁻¹) ^ 2 *
    (∑ i : Fin n, ∑ j : Fin n,
      degreeThreeLowerVectorOfProj b Pm i * degreeThreeLowerVectorOfProj b Pm j * Pm i j)

lemma degreeThreeLowerVectorOfProj_projPerpMatrix {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) {θ : Fin n → ℝ} (j : Fin n) :
    degreeThreeLowerVectorOfProj b (projPerpMatrix θ) j =
      degreeThreeLowerVector b θ j := by
  unfold degreeThreeLowerVectorOfProj degreeThreeLowerVector
  simp only [projPerpMatrix_apply]
  apply Finset.sum_congr rfl
  intro I hI
  ring_nf

lemma measurable_degreeThreeLowerVectorOfProj {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      degreeThreeLowerVectorOfProj b Pm j) := by
  classical
  unfold degreeThreeLowerVectorOfProj
  apply Finset.measurable_sum
  intro I hI
  have h0 : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      if I 0 = j then (if I 1 = I 2 then (1 : ℝ) else 0) - Pm (I 1) (I 2)
      else 0) := by
    by_cases h : I 0 = j
    · convert (measurable_const : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          (if I 1 = I 2 then (1 : ℝ) else 0))).sub
        (measurable_matrix_entry (I 1) (I 2)) using 1
      funext Pm
      simp [h]
    · simp [h]
  have h1 : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      if I 1 = j then (if I 0 = I 2 then (1 : ℝ) else 0) - Pm (I 0) (I 2)
      else 0) := by
    by_cases h : I 1 = j
    · convert (measurable_const : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          (if I 0 = I 2 then (1 : ℝ) else 0))).sub
        (measurable_matrix_entry (I 0) (I 2)) using 1
      funext Pm
      simp [h]
    · simp [h]
  have h2 : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      if I 2 = j then (if I 0 = I 1 then (1 : ℝ) else 0) - Pm (I 0) (I 1)
      else 0) := by
    by_cases h : I 2 = j
    · convert (measurable_const : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
          (if I 0 = I 1 then (1 : ℝ) else 0))).sub
        (measurable_matrix_entry (I 0) (I 1)) using 1
      funext Pm
      simp [h]
    · simp [h]
  exact measurable_const.mul ((h0.add h1).add h2)

lemma measurable_degreeThreeLowerProjectionForm {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) :
    Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      degreeThreeLowerProjectionForm b Pm) := by
  classical
  unfold degreeThreeLowerProjectionForm
  exact (Finset.measurable_fun_sum Finset.univ fun i _ =>
    Finset.measurable_fun_sum Finset.univ fun j _ =>
      ((measurable_degreeThreeLowerVectorOfProj b i).mul
        (measurable_degreeThreeLowerVectorOfProj b j)).mul
        (measurable_matrix_entry i j)).const_mul ((-(6 : ℝ)⁻¹) ^ 2)

lemma degreeThreeLowerProjectionForm_projPerpMatrix {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    degreeThreeLowerProjectionForm b (projPerpMatrix θ) =
      (-(6 : ℝ)⁻¹) ^ 2 *
        (∑ i : Fin n, ∑ j : Fin n,
          degreeThreeLowerVector b θ i * degreeThreeLowerVector b θ j *
            projPerpMatrix θ i j) := by
  unfold degreeThreeLowerProjectionForm
  simp_rw [degreeThreeLowerVectorOfProj_projPerpMatrix]

lemma degreeThreeLowerProjectionForm_le_sum_sq {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) :
    degreeThreeLowerProjectionForm b (projPerpMatrix θ) ≤
      (-(6 : ℝ)⁻¹) ^ 2 *
        ∑ i : Fin n, (degreeThreeLowerVector b θ i) ^ 2 := by
  rw [degreeThreeLowerProjectionForm_projPerpMatrix]
  let v : Fin n → ℝ := fun i => degreeThreeLowerVector b θ i
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (if i = j then (1 : ℝ) else 0)) =
        ∑ i : Fin n, v i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.sum_ite_eq, Finset.mem_univ]
    ring
  have hcross :
      (∑ i : Fin n, ∑ j : Fin n, v i * v j * (θ i * θ j)) =
        (∑ i : Fin n, v i * θ i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n,
        v i * v j * projPerpMatrix θ i j) =
        ∑ i : Fin n, v i ^ 2 - (∑ i : Fin n, v i * θ i) ^ 2 := by
    simp_rw [projPerpMatrix_apply]
    simp_rw [mul_sub]
    simp_rw [Finset.sum_sub_distrib]
    rw [hdiag, hcross]
  rw [hquad]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

/-- The expected lower-level mass of `levelDefect 3 f A` under a uniform hyperplane frame law
equals the sphere integral of `(1/6)² · vᵀ (1 - θθᵀ) v`, where `v` is the gradient at `θ` of
the cubic form of the degree-three barycenter. -/
theorem lintegral_lower_level_three_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 3,
          ‖levelProjL2 (n := m) r (levelDefect 3 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        ((-(6 : ℝ)⁻¹) ^ 2 *
          (∑ i : Fin n, ∑ j : Fin n,
            degreeThreeLowerVector (barycenter 3 f) θ i *
              degreeThreeLowerVector (barycenter 3 f) θ j *
              projPerpMatrix θ i j)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (degreeThreeLowerProjectionForm (barycenter 3 f) Pm)) :=
    (measurable_degreeThreeLowerProjectionForm (barycenter 3 f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (∑ r ∈ Finset.range 3,
            ‖levelProjL2 (n := m) r (levelDefect 3 f A (hres A))‖ ^ 2) =
        ENNReal.ofReal (degreeThreeLowerProjectionForm
          (barycenter 3 f) (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    have hfixed := norm_sq_lower_levelProjL2_levelDefect_three_of_normal
      hmn A hA hθ hAθ f (hres A)
    have hcontract := sum_normal_degreeThree_contraction_sq_eq_projection
      hmn A hA hθ hAθ (barycenter 3 f)
    rw [hfixed, hcontract]
    rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]
    rw [degreeThreeLowerProjectionForm]
    simp_rw [degreeThreeLowerVectorOfProj_projPerpMatrix]
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 3,
          ‖levelProjL2 (n := m) r (levelDefect 3 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (degreeThreeLowerProjectionForm (barycenter 3 f) (A.transpose * A)) ∂ν :=
      lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (degreeThreeLowerProjectionForm (barycenter 3 f) (projPerpMatrix θ))
          ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas
    _ = ∫⁻ θ, ENNReal.ofReal
        ((-(6 : ℝ)⁻¹) ^ 2 *
          (∑ i : Fin n, ∑ j : Fin n,
            degreeThreeLowerVector (barycenter 3 f) θ i *
              degreeThreeLowerVector (barycenter 3 f) θ j *
              projPerpMatrix θ i j)) ∂(sphereLaw n) := by
      apply lintegral_congr
      intro θ
      rw [degreeThreeLowerProjectionForm_projPerpMatrix]

lemma integral_sq_mul_mul_sphereLaw_aux {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) :
    ∫ θ, θ i ^ 2 * θ j * θ k ∂(sphereLaw n) = 0 := by
  classical
  set G : (Fin n → ℝ) → ℝ := fun θ => θ i ^ 2 * θ j * θ k with hG
  have hGmeas : Measurable G := by
    rw [hG]
    fun_prop
  have hflip := integral_comp_mulVec_sphereLaw (isCoIsometry_signFlipMatrix j) hGmeas
  have hpoint : ∀ θ : Fin n → ℝ, G (signFlipMatrix j *ᵥ θ) = -G θ := by
    intro θ
    have hi : (signFlipMatrix j *ᵥ θ) i = θ i := by
      rw [signFlipMatrix_mulVec]
      simp [hij]
    have hj : (signFlipMatrix j *ᵥ θ) j = -θ j := by
      rw [signFlipMatrix_mulVec]
      simp
    have hk : (signFlipMatrix j *ᵥ θ) k = θ k := by
      rw [signFlipMatrix_mulVec]
      simp [Ne.symm hjk]
    simp only [hG, hi, hj, hk]
    ring
  rw [show (fun θ : Fin n → ℝ => G (signFlipMatrix j *ᵥ θ)) = fun θ => -G θ from
    funext hpoint, integral_neg] at hflip
  linarith [hflip]

lemma integral_four_distinct_sphereLaw_aux {n : ℕ} {i j k l : Fin n}
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ θ, θ i * θ j * θ k * θ l ∂(sphereLaw n) = 0 := by
  classical
  set G : (Fin n → ℝ) → ℝ := fun θ => θ i * θ j * θ k * θ l with hG
  have hGmeas : Measurable G :=
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
      (measurable_pi_apply k)).mul (measurable_pi_apply l)
  have hflip := integral_comp_mulVec_sphereLaw (isCoIsometry_signFlipMatrix l) hGmeas
  have hpoint : ∀ θ : Fin n → ℝ, G (signFlipMatrix l *ᵥ θ) = -G θ := by
    intro θ
    have hi : (signFlipMatrix l *ᵥ θ) i = θ i := by
      rw [signFlipMatrix_mulVec]
      simp [hil]
    have hj : (signFlipMatrix l *ᵥ θ) j = θ j := by
      rw [signFlipMatrix_mulVec]
      simp [hjl]
    have hk : (signFlipMatrix l *ᵥ θ) k = θ k := by
      rw [signFlipMatrix_mulVec]
      simp [hkl]
    have hl : (signFlipMatrix l *ᵥ θ) l = -θ l := by
      rw [signFlipMatrix_mulVec]
      simp
    simp only [hG, hi, hj, hk, hl]
    ring
  rw [show (fun θ : Fin n → ℝ => G (signFlipMatrix l *ᵥ θ)) = fun θ => -G θ from
    funext hpoint, integral_neg] at hflip
  linarith [hflip]

/-- Fourth moments of the uniform sphere law: `𝔼[θ_i θ_j θ_k θ_l] = (𝔼[θ_i⁴] / 3) ·
(δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk)`. -/
theorem integral_coord_four_sphereLaw {n : ℕ} (hn : 0 < n)
    (i j k l : Fin n) :
    ∫ θ, θ i * θ j * θ k * θ l ∂(sphereLaw n) =
      (∫ θ, θ i ^ 4 ∂(sphereLaw n)) / 3 *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  classical
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      by_cases hil : i = l
      · subst l
        simp only [ite_true, one_mul, add_assoc]
        have hpow : (fun θ : Fin n → ℝ => θ i * θ i * θ i * θ i) =
            fun θ => θ i ^ 4 := by
          funext θ
          ring
        rw [hpow]
        ring
      · have h := integral_pow_three_mul_sphereLaw (i := i) (j := l) hil
        rw [show (fun θ : Fin n → ℝ => θ i * θ i * θ i * θ l) =
            fun θ => θ i ^ 3 * θ l by funext θ; ring, h]
        simp [hil]
    · by_cases hil : i = l
      · subst l
        have h := integral_pow_three_mul_sphereLaw (i := i) (j := k) hik
        rw [show (fun θ : Fin n → ℝ => θ i * θ i * θ k * θ i) =
            fun θ => θ i ^ 3 * θ k by funext θ; ring, h]
        simp [hik, Ne.symm hik]
      · by_cases hkl : k = l
        · subst l
          have h := integral_sq_mul_sq_eq_third hn (i := i) (j := k) hik
          rw [show (fun θ : Fin n → ℝ => θ i * θ i * θ k * θ k) =
              fun θ => θ i ^ 2 * θ k ^ 2 by funext θ; ring]
          simp [hik]
          linarith [h]
        · have h := integral_sq_mul_mul_sphereLaw_aux hik hkl
          rw [show (fun θ : Fin n → ℝ => θ i * θ i * θ k * θ l) =
              fun θ => θ i ^ 2 * θ k * θ l by funext θ; ring, h]
          simp [hik, hil, hkl]
  · by_cases hik : i = k
    · subst k
      by_cases hil : i = l
      · subst l
        have h := integral_pow_three_mul_sphereLaw (i := i) (j := j) hij
        rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ i * θ i) =
            fun θ => θ i ^ 3 * θ j by funext θ; ring, h]
        simp [hij, Ne.symm hij]
      · by_cases hjl : j = l
        · subst l
          have h := integral_sq_mul_sq_eq_third hn (i := i) (j := j) hij
          rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ i * θ j) =
              fun θ => θ i ^ 2 * θ j ^ 2 by funext θ; ring]
          simp [hij, Ne.symm hij]
          linarith [h]
        · have h := integral_sq_mul_mul_sphereLaw_aux hij hjl
          rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ i * θ l) =
              fun θ => θ i ^ 2 * θ j * θ l by funext θ; ring, h]
          simp [hij, Ne.symm hij, hil, hjl]
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          have h := integral_sq_mul_sq_eq_third hn (i := i) (j := j) hij
          rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ j * θ i) =
              fun θ => θ i ^ 2 * θ j ^ 2 by funext θ; ring]
          simp [hij, Ne.symm hij]
          linarith [h]
        · have h := integral_sq_mul_mul_sphereLaw_aux hij hjk
          rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ k * θ i) =
              fun θ => θ i ^ 2 * θ j * θ k by funext θ; ring, h]
          simp [hij, Ne.symm hij, hik, Ne.symm hik, hjk]
      · by_cases hjk : j = k
        · subst k
          by_cases hjl : j = l
          · subst l
            have h := integral_pow_three_mul_sphereLaw (i := j) (j := i) (Ne.symm hij)
            rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ j * θ j) =
                fun θ => θ j ^ 3 * θ i by funext θ; ring, h]
            simp [hij]
          · have h := integral_sq_mul_mul_sphereLaw_aux (Ne.symm hij) hil
            rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ j * θ l) =
                fun θ => θ j ^ 2 * θ i * θ l by funext θ; ring, h]
            simp [hij, hil, hjl]
        · by_cases hjl : j = l
          · subst l
            have h := integral_sq_mul_mul_sphereLaw_aux (i := j) (j := i) (k := k)
              (Ne.symm hij) hik
            rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ k * θ j) =
                fun θ => θ j ^ 2 * θ i * θ k by funext θ; ring, h]
            simp [hij, hik, hjk, Ne.symm hjk]
          · by_cases hkl : k = l
            · subst l
              have h := integral_sq_mul_mul_sphereLaw_aux (Ne.symm hik) hij
              rw [show (fun θ : Fin n → ℝ => θ i * θ j * θ k * θ k) =
                  fun θ => θ k ^ 2 * θ i * θ j by funext θ; ring, h]
              simp [hij, hik, hjk]
            · have h := integral_four_distinct_sphereLaw_aux hil hjl hkl
              simpa [hij, Ne.symm hij, hik, Ne.symm hik, hil, Ne.symm hil,
                hjk, Ne.symm hjk, hjl, Ne.symm hjl, hkl, Ne.symm hkl] using h

lemma integrable_coord_four_sphereLaw {n : ℕ} (hn : 0 < n)
    (i j k l : Fin n) :
    Integrable (fun θ : Fin n → ℝ => θ i * θ j * θ k * θ l) (sphereLaw n) := by
  refine integrable_of_ae_bound (C := 1) ?_ ?_
  · fun_prop
  · filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc
      |θ i| * |θ j| * |θ k| * |θ l| ≤ 1 * 1 * 1 * 1 := by
        gcongr
        all_goals exact hθ _
      _ = 1 := by norm_num

/-- For symmetric `M`, the second moment of the quadratic form `θᵀ M θ` under the uniform sphere
law is `(𝔼[θ_r⁴] / 3) · (2 ‖M‖_F² + (tr M)²)`. -/
theorem integral_sq_quadraticForm_sphereLaw {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (r : Fin n) :
    ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * ∑ i, ∑ j, (M i j) ^ 2 + (∑ i, M i i) ^ 2) := by
  classical
  have h_expand :
      (fun θ : Fin n → ℝ => (∑ i, ∑ j, M i j * θ i * θ j) ^ 2) =
        fun θ => ∑ i, ∑ j, ∑ k, ∑ l,
          (M i k * M j l) * (θ i * θ j * θ k * θ l) := by
    funext θ
    simp [pow_two, Finset.sum_mul_sum, mul_comm, mul_left_comm]
  rw [h_expand]
  have h_term_integrable (i j k l : Fin n) :
      Integrable
        (fun θ : Fin n → ℝ => (M i k * M j l) * (θ i * θ j * θ k * θ l))
        (sphereLaw n) := by
    simpa using
      (integrable_coord_four_sphereLaw hn i j k l).const_mul (M i k * M j l)
  have h_l (i j k : Fin n) :
      Integrable
        (fun θ : Fin n → ℝ => ∑ l, (M i k * M j l) * (θ i * θ j * θ k * θ l))
        (sphereLaw n) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro l hl
    exact h_term_integrable i j k l
  have h_k (i j : Fin n) :
      Integrable
        (fun θ : Fin n → ℝ => ∑ k, ∑ l,
          (M i k * M j l) * (θ i * θ j * θ k * θ l))
        (sphereLaw n) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro k hk
    exact h_l i j k
  have h_j (i : Fin n) :
      Integrable
        (fun θ : Fin n → ℝ => ∑ j, ∑ k, ∑ l,
          (M i k * M j l) * (θ i * θ j * θ k * θ l))
        (sphereLaw n) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro j hj
    exact h_k i j
  have h_i :
      Integrable
        (fun θ : Fin n → ℝ => ∑ i, ∑ j, ∑ k, ∑ l,
          (M i k * M j l) * (θ i * θ j * θ k * θ l))
        (sphereLaw n) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro i hi
    exact h_j i
  have h_integral_expand :
      (∫ θ : Fin n → ℝ, ∑ i, ∑ j, ∑ k, ∑ l,
          (M i k * M j l) * (θ i * θ j * θ k * θ l) ∂(sphereLaw n)) =
        ∑ i, ∑ j, ∑ k, ∑ l,
          ∫ θ : Fin n → ℝ,
            (M i k * M j l) * (θ i * θ j * θ k * θ l) ∂(sphereLaw n) := by
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun i hi => h_j i)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun j hj => h_k i j)]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun k hk => h_l i j k)]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun l hl => h_term_integrable i j k l)]
  rw [h_integral_expand]
  simp_rw [MeasureTheory.integral_const_mul]
  simp_rw [integral_coord_four_sphereLaw hn]
  have hcoord (i : Fin n) :
      (∫ θ : Fin n → ℝ, θ i ^ 4 ∂(sphereLaw n)) =
        ∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n) := by
    simpa using
      (integral_comp_coord_sphereLaw (F := fun t : ℝ => t ^ 4)
        (measurable_id.pow_const 4) i r)
  simp_rw [hcoord]
  simp_rw [mul_add, mul_ite, ite_mul]
  simp_rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.mem_univ,
    mul_assoc, mul_comm]
  have factor (f : Fin n → ℝ) (c : ℝ) :
      (∑ x, f x * c) = (∑ x, f x) * c := by
    simpa using (Finset.sum_mul Finset.univ f c).symm
  have h1 :
      (∑ x, ∑ y, M x y * (M x y * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3))) =
        (∑ x, ∑ y, (M x y) ^ 2) *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
    have hpoint (x y : Fin n) :
        M x y * (M x y * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)) =
          (M x y) ^ 2 * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
      ring
    simp_rw [hpoint]
    calc
      (∑ x, ∑ y, (M x y) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)) =
          ∑ x, (∑ y, (M x y) ^ 2) *
            ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact factor (fun y => (M x y) ^ 2)
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)
      _ = (∑ x, ∑ y, (M x y) ^ 2) *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
        exact factor (fun x => ∑ y, (M x y) ^ 2)
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)
  have h2 :
      (∑ x, ∑ y, M x x * (M y y * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3))) =
        (∑ x, M x x) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
    have hpoint (x y : Fin n) :
        M x x * (M y y * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)) =
          (M x x * M y y) *
            ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
      ring
    simp_rw [hpoint]
    calc
      (∑ x, ∑ y, (M x x * M y y) *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)) =
          ∑ x, (∑ y, M x x * M y y) *
            ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact factor (fun y => M x x * M y y)
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)
      _ = (∑ x, ∑ y, M x x * M y y) *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
        exact factor (fun x => ∑ y, M x x * M y y)
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3)
      _ = (∑ x, M x x) ^ 2 *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
        have hsum := Finset.sum_mul_sum Finset.univ Finset.univ
          (fun x : Fin n => M x x) (fun y : Fin n => M y y)
        rw [← hsum]
        ring
  have h3 :
      (∑ x, ∑ y, M x y * (M y x * ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3))) =
        (∑ x, ∑ y, (M x y) ^ 2) *
          ((∫ θ : Fin n → ℝ, θ r ^ 4 ∂(sphereLaw n)) / 3) := by
    have hsym (x y : Fin n) : M y x = M x y := hM.apply x y
    simp_rw [hsym]
    exact h1
  rw [h1, h2, h3]
  ring

/-- The matrix whose quadratic form is `degreeThreeLowerVector b · j`: entry `(p, q)` sums `b`
over the three ways of placing `j` in one slot and `p`, `q` in the other two, in order. -/
def degreeThreeLowerSliceMatrix {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun p q => ∑ I : Fin 3 → Fin n, b I * (
    (if I 0 = j then (if I 1 = p then (if I 2 = q then 1 else 0) else 0) else 0) +
    (if I 1 = j then (if I 0 = p then (if I 2 = q then 1 else 0) else 0) else 0) +
    (if I 2 = j then (if I 0 = p then (if I 1 = q then 1 else 0) else 0) else 0))

lemma degreeThreeLowerSliceMatrix_quadratic {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    (∑ p : Fin n, ∑ q : Fin n,
      degreeThreeLowerSliceMatrix b j p q * θ p * θ q) =
      degreeThreeLowerVector b θ j := by
  classical
  have hsum (F : Fin n → Fin n → (Fin 3 → Fin n) → ℝ) :
      (∑ p, ∑ q, ∑ I, F p q I) = ∑ I, ∑ p, ∑ q, F p q I := by
    calc
      (∑ p, ∑ q, ∑ I, F p q I) = ∑ p, ∑ I, ∑ q, F p q I := by
        apply Finset.sum_congr rfl
        intro p hp
        exact Finset.sum_comm
      _ = ∑ I, ∑ p, ∑ q, F p q I := by
        exact Finset.sum_comm
  unfold degreeThreeLowerSliceMatrix degreeThreeLowerVector
  simp_rw [Finset.sum_mul]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro I hI
  simp_rw [mul_add, add_mul, mul_ite, ite_mul]
  have hdouble (a c : Fin n) (g : Fin n → Fin n → ℝ) :
      (∑ x, ∑ y, (if a = x then (if c = y then g x y else 0) else 0)) =
        g a c := by
    simp [Finset.sum_ite_eq, Finset.sum_ite_irrel,
      Finset.mem_univ]
  by_cases h0 : I 0 = j <;>
    by_cases h1 : I 1 = j <;>
      by_cases h2 : I 2 = j <;>
        simp_rw [Finset.sum_add_distrib] <;>
        simp [h0, h1, h2, Finset.sum_ite_eq,
          Finset.sum_ite_irrel, Finset.mem_univ, mul_comm, mul_left_comm]

/-- The symmetric part `(M + Mᵀ) / 2` of a square matrix. -/
def symmetrizeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun p q => (M p q + M q p) / 2

lemma symmetrizeMatrix_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeMatrix M).IsSymm := by
  ext p q
  simp [symmetrizeMatrix, add_comm]

lemma quadraticForm_symmetrizeMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (∑ p : Fin n, ∑ q : Fin n,
      symmetrizeMatrix M p q * θ p * θ q) =
      ∑ p : Fin n, ∑ q : Fin n, M p q * θ p * θ q := by
  classical
  change (∑ p : Fin n, ∑ q : Fin n,
      ((M p q + M q p) / 2) * θ p * θ q) =
    ∑ p : Fin n, ∑ q : Fin n, M p q * θ p * θ q
  simp_rw [div_eq_mul_inv, add_mul]
  simp_rw [Finset.sum_add_distrib]
  have factor (f : Fin n → ℝ) (c : ℝ) :
      (∑ x, f x * c) = (∑ x, f x) * c := by
    simpa using (Finset.sum_mul Finset.univ f c).symm
  have factor2 (F : Fin n → Fin n → ℝ) (c : ℝ) :
      (∑ x, ∑ y, F x y * c) = (∑ x, ∑ y, F x y) * c := by
    calc
      (∑ x, ∑ y, F x y * c) = ∑ x, (∑ y, F x y) * c := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact factor (fun y => F x y) c
      _ = (∑ x, ∑ y, F x y) * c := by
        exact factor (fun x => ∑ y, F x y) c
  have hfirst :
      (∑ x, ∑ y, M x y * 2⁻¹ * θ x * θ y) =
        (∑ x, ∑ y, M x y * θ x * θ y) * 2⁻¹ := by
    calc
      (∑ x, ∑ y, M x y * 2⁻¹ * θ x * θ y) =
          ∑ x, ∑ y, (M x y * θ x * θ y) * 2⁻¹ := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = (∑ x, ∑ y, M x y * θ x * θ y) * 2⁻¹ := by
        exact factor2 (fun x y => M x y * θ x * θ y) 2⁻¹
  have hswap :
      (∑ x, ∑ y, M y x * 2⁻¹ * θ x * θ y) =
        ∑ x, ∑ y, M x y * 2⁻¹ * θ x * θ y := by
    rw [Finset.sum_comm]
    simp [mul_comm, mul_left_comm]
  rw [hfirst, hswap, hfirst]
  ring

lemma trace_symmetrizeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n, symmetrizeMatrix M p p) = ∑ p : Fin n, M p p := by
  apply Finset.sum_congr rfl
  intro p hp
  simp [symmetrizeMatrix]

lemma degreeThreeLowerSliceMatrix_trace {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) :
    (∑ p : Fin n, degreeThreeLowerSliceMatrix b j p p) =
      ∑ I : Fin 3 → Fin n, b I * (
        (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) +
        (if I 1 = j then (if I 0 = I 2 then 1 else 0) else 0) +
        (if I 2 = j then (if I 0 = I 1 then 1 else 0) else 0)) := by
  classical
  have hsum (F : Fin n → (Fin 3 → Fin n) → ℝ) :
      (∑ p, ∑ I, F p I) = ∑ I, ∑ p, F p I := by
    exact Finset.sum_comm
  unfold degreeThreeLowerSliceMatrix
  rw [hsum]
  apply Finset.sum_congr rfl
  intro I hI
  have hscale (c : ℝ) (f : Fin n → ℝ) :
      (∑ p, c * f p) = c * ∑ p, f p := by
    exact (Finset.mul_sum Finset.univ f c).symm
  have hdiag (a c : Fin n) :
      (∑ p, if a = p then (if c = p then 1 else 0) else 0) =
        if a = c then 1 else 0 := by
    by_cases hac : a = c
    · subst c
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    · simp [hac, eq_comm, Finset.sum_ite_eq, Finset.mem_univ]
  by_cases h0 : I 0 = j <;>
    by_cases h1 : I 1 = j <;>
      by_cases h2 : I 2 = j <;>
        simp_all [mul_add, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.sum_ite_irrel, Finset.mem_univ, eq_comm]

lemma degreeThreeLowerVector_eq_symmetrizedSliceQuadratic {n : ℕ}
    (b : (Fin 3 → Fin n) → ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    (∑ p : Fin n, ∑ q : Fin n,
      symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p q * θ p * θ q) =
      degreeThreeLowerVector b θ j := by
  rw [quadraticForm_symmetrizeMatrix, degreeThreeLowerSliceMatrix_quadratic]

/-- The second moment of each coordinate of `degreeThreeLowerVector b θ` under the uniform
sphere law, by `integral_sq_quadraticForm_sphereLaw` applied to the symmetrized slice. -/
theorem integral_sq_degreeThreeLowerVector {n : ℕ} (hn : 0 < n)
    (b : (Fin 3 → Fin n) → ℝ) (j r : Fin n) :
    ∫ θ, (degreeThreeLowerVector b θ j) ^ 2 ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * ∑ p : Fin n, ∑ q : Fin n,
          (symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p q) ^ 2 +
          (∑ p : Fin n, symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p p) ^ 2) := by
  have hpoint : ∀ θ : Fin n → ℝ,
      (degreeThreeLowerVector b θ j) ^ 2 =
        (∑ p : Fin n, ∑ q : Fin n,
          symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p q * θ p * θ q) ^ 2 := by
    intro θ
    rw [degreeThreeLowerVector_eq_symmetrizedSliceQuadratic]
  rw [show (fun θ : Fin n → ℝ => (degreeThreeLowerVector b θ j) ^ 2) =
      fun θ => (∑ p : Fin n, ∑ q : Fin n,
        symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p q * θ p * θ q) ^ 2 from
    funext hpoint]
  exact integral_sq_quadraticForm_sphereLaw hn
    (symmetrizeMatrix (degreeThreeLowerSliceMatrix b j))
    (symmetrizeMatrix_isSymm _) r

lemma integrable_sq_degreeThreeLowerVector {n : ℕ} (hn : 0 < n)
    (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) :
    Integrable (fun θ : Fin n → ℝ => (degreeThreeLowerVector b θ j) ^ 2)
      (sphereLaw n) := by
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      degreeThreeLowerVector b θ j) :=
    measurable_degreeThreeLowerVector b j
  refine integrable_of_ae_bound (C := (3 * ∑ I : Fin 3 → Fin n, ‖b I‖) ^ 2)
    (hmeas.pow_const 2) ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hterm (I : Fin 3 → Fin n) :
      ‖b I * ((if I 0 = j then θ (I 1) * θ (I 2) else 0) +
        (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
        (if I 2 = j then θ (I 0) * θ (I 1) else 0))‖ ≤
      3 * ‖b I‖ := by
    have h0 : ‖if I 0 = j then θ (I 1) * θ (I 2) else 0‖ ≤ (1 : ℝ) := by
      by_cases h : I 0 = j
      · rw [ite_eq_left h, Real.norm_eq_abs, abs_mul]
        calc
          |θ (I 1)| * |θ (I 2)| ≤ 1 * |θ (I 2)| := by
            gcongr
            exact hθ _
          _ ≤ 1 * 1 := by
            gcongr
            exact hθ _
          _ = 1 := by norm_num
      · simp [h]
    have h1 : ‖if I 1 = j then θ (I 0) * θ (I 2) else 0‖ ≤ (1 : ℝ) := by
      by_cases h : I 1 = j
      · rw [ite_eq_left h, Real.norm_eq_abs, abs_mul]
        calc
          |θ (I 0)| * |θ (I 2)| ≤ 1 * |θ (I 2)| := by
            gcongr
            exact hθ _
          _ ≤ 1 * 1 := by
            gcongr
            exact hθ _
          _ = 1 := by norm_num
      · simp [h]
    have h2 : ‖if I 2 = j then θ (I 0) * θ (I 1) else 0‖ ≤ (1 : ℝ) := by
      by_cases h : I 2 = j
      · rw [ite_eq_left h, Real.norm_eq_abs, abs_mul]
        calc
          |θ (I 0)| * |θ (I 1)| ≤ 1 * |θ (I 1)| := by
            gcongr
            exact hθ _
          _ ≤ 1 * 1 := by
            gcongr
            exact hθ _
          _ = 1 := by norm_num
      · simp [h]
    calc
      ‖b I * ((if I 0 = j then θ (I 1) * θ (I 2) else 0) +
          (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
          (if I 2 = j then θ (I 0) * θ (I 1) else 0))‖ =
          ‖b I‖ * ‖(if I 0 = j then θ (I 1) * θ (I 2) else 0) +
            (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
            (if I 2 = j then θ (I 0) * θ (I 1) else 0)‖ := by
              rw [norm_mul]
      _ ≤ ‖b I‖ * (‖if I 0 = j then θ (I 1) * θ (I 2) else 0‖ +
          ‖if I 1 = j then θ (I 0) * θ (I 2) else 0‖ +
          ‖if I 2 = j then θ (I 0) * θ (I 1) else 0‖) := by
            gcongr
            calc
              ‖(if I 0 = j then θ (I 1) * θ (I 2) else 0) +
                    (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
                    (if I 2 = j then θ (I 0) * θ (I 1) else 0)‖ ≤
                  ‖(if I 0 = j then θ (I 1) * θ (I 2) else 0) +
                    (if I 1 = j then θ (I 0) * θ (I 2) else 0)‖ +
                    ‖if I 2 = j then θ (I 0) * θ (I 1) else 0‖ :=
                norm_add_le _ _
              _ ≤ ‖if I 0 = j then θ (I 1) * θ (I 2) else 0‖ +
                    ‖if I 1 = j then θ (I 0) * θ (I 2) else 0‖ +
                    ‖if I 2 = j then θ (I 0) * θ (I 1) else 0‖ := by
                gcongr
                exact norm_add_le _ _
      _ ≤ ‖b I‖ * (1 + 1 + 1) := by gcongr
      _ = 3 * ‖b I‖ := by ring
  calc
    ‖(degreeThreeLowerVector b θ j) ^ 2‖ =
        ‖degreeThreeLowerVector b θ j‖ ^ 2 := by rw [norm_pow]
    _ ≤ (∑ I : Fin 3 → Fin n,
        ‖b I * ((if I 0 = j then θ (I 1) * θ (I 2) else 0) +
          (if I 1 = j then θ (I 0) * θ (I 2) else 0) +
          (if I 2 = j then θ (I 0) * θ (I 1) else 0))‖) ^ 2 := by
      unfold degreeThreeLowerVector
      gcongr
      exact norm_sum_le _ _
    _ ≤ (∑ I : Fin 3 → Fin n, 3 * ‖b I‖) ^ 2 := by
      gcongr with I hI
      exact hterm I
    _ = (3 * ∑ I : Fin 3 → Fin n, ‖b I‖) ^ 2 := by
      rw [Finset.mul_sum]

/-- The sphere second moment of `degreeThreeLowerVector b θ`, summed over coordinates. -/
theorem integral_sum_sq_degreeThreeLowerVector {n : ℕ} (hn : 0 < n)
    (b : (Fin 3 → Fin n) → ℝ) (r : Fin n) :
    ∫ θ, ∑ j : Fin n, (degreeThreeLowerVector b θ j) ^ 2 ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p q) ^ 2 +
          ∑ j : Fin n,
            (∑ p : Fin n, symmetrizeMatrix (degreeThreeLowerSliceMatrix b j) p p) ^ 2) := by
  have h_integral_sum :
      ∫ θ, ∑ j : Fin n, (degreeThreeLowerVector b θ j) ^ 2 ∂(sphereLaw n) =
        ∑ j : Fin n, ∫ θ, (degreeThreeLowerVector b θ j) ^ 2 ∂(sphereLaw n) := by
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (hf := fun j hj => integrable_sq_degreeThreeLowerVector hn b j)]
  rw [h_integral_sum]
  simp_rw [integral_sq_degreeThreeLowerVector hn b _ r]
  simp_rw [mul_add, Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]

/-! ## The trace of the degree-three slice -/

/-- The index `(j, p, p) : Fin 3 → Fin n`. -/
def diagIndex {n : ℕ} (j p : Fin n) : Fin 3 → Fin n :=
  fun q => if q = 0 then j else p

lemma diagIndex_apply_zero {n : ℕ} (j p : Fin n) : diagIndex j p 0 = j := by
  simp [diagIndex]

lemma diagIndex_apply_one {n : ℕ} (j p : Fin n) : diagIndex j p 1 = p := by
  simp [diagIndex]

lemma diagIndex_apply_two {n : ℕ} (j p : Fin n) : diagIndex j p 2 = p := by
  simp [diagIndex]

lemma sum_diag_guard {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j : Fin n) :
    (∑ I : Fin 3 → Fin n, b I *
      (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0)) =
      ∑ p : Fin n, b (diagIndex j p) := by
  classical
  let guard : (Fin 3 → Fin n) → Prop :=
    fun I => I 0 = j ∧ I 1 = I 2
  let s : Finset (Fin 3 → Fin n) :=
    (Finset.univ : Finset (Fin 3 → Fin n)).filter guard
  have hfilter :
      (∑ I ∈ s, b I) =
        ∑ I : Fin 3 → Fin n, b I *
          (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h0 : I 0 = j <;> by_cases h12 : I 1 = I 2 <;>
      simp [h0, h12]
  have hbij :
      (∑ p : Fin n, b (diagIndex j p)) =
        ∑ I ∈ s, b I := by
    refine Finset.sum_bij (fun p _ => diagIndex j p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [guard, diagIndex]
    · intro p₁ hp₁ p₂ hp₂ h
      have hone := congrFun h (1 : Fin 3)
      simpa [diagIndex] using hone
    · intro I hI
      refine ⟨I 1, Finset.mem_univ _, ?_⟩
      funext q
      fin_cases q
      · simpa [s, diagIndex, guard] using (Finset.mem_filter.1 hI).2.1.symm
      · simp [diagIndex]
      · have h12 := (Finset.mem_filter.1 hI).2.2
        simpa [diagIndex] using h12
    · intro p hp
      rfl
  rw [← hfilter, hbij]

lemma multIdx_comp_perm {k n : ℕ} (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n) :
    multIdx (I ∘ σ) = multIdx I := by
  funext i
  unfold multIdx
  change (∑ j, if I (σ j) = i then 1 else 0) =
    ∑ j, if I j = i then 1 else 0
  exact σ.bijective.sum_comp (fun j => if I j = i then 1 else 0)

lemma hermiteTensorEntry_comp_perm {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (x : Fin n → ℝ) (I : Fin k → Fin n) :
    hermiteTensorEntry x (I ∘ σ) = hermiteTensorEntry x I := by
  unfold hermiteTensorEntry
  rw [multIdx_comp_perm]

lemma barycenter_comp_perm {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (f : (Fin n → ℝ) → ℝ) (I : Fin k → Fin n) :
    barycenter k f (I ∘ σ) = barycenter k f I := by
  unfold barycenter
  congr 1
  funext x
  rw [hermiteTensorEntry_comp_perm]

lemma sum_guard_swap01 {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j : Fin n)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (I : Fin 3 → Fin n), b (I ∘ σ) = b I) :
    (∑ I : Fin 3 → Fin n, b I *
      (if I 1 = j then (if I 0 = I 2 then 1 else 0) else 0)) =
      ∑ I : Fin 3 → Fin n, b I *
        (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
  have hsum0 := e.bijective.sum_comp (fun I : Fin 3 → Fin n =>
    b I * (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0))
  have hsum :
      (∑ I : Fin 3 → Fin n,
        b (I ∘ σ) * (if (I ∘ σ) 0 = j then
          (if (I ∘ σ) 1 = (I ∘ σ) 2 then 1 else 0) else 0)) =
        ∑ I : Fin 3 → Fin n, b I *
          (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) := by
    simpa [e, Equiv.arrowCongr] using hsum0
  have hsource :
      (∑ I : Fin 3 → Fin n,
        b (I ∘ σ) *
          (if (I ∘ σ) 0 = j then (if (I ∘ σ) 1 = (I ∘ σ) 2 then 1 else 0) else 0)) =
        ∑ I : Fin 3 → Fin n, b I *
          (if I 1 = j then (if I 0 = I 2 then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [hsym σ I]
    simp [σ, Equiv.swap_apply_def, eq_comm]
  rw [← hsource]
  exact hsum

lemma sum_guard_swap02 {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j : Fin n)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (I : Fin 3 → Fin n), b (I ∘ σ) = b I) :
    (∑ I : Fin 3 → Fin n, b I *
      (if I 2 = j then (if I 0 = I 1 then 1 else 0) else 0)) =
      ∑ I : Fin 3 → Fin n, b I *
        (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let e : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
  have hsum0 := e.bijective.sum_comp (fun I : Fin 3 → Fin n =>
    b I * (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0))
  have hsum :
      (∑ I : Fin 3 → Fin n,
        b (I ∘ σ) * (if (I ∘ σ) 0 = j then
          (if (I ∘ σ) 1 = (I ∘ σ) 2 then 1 else 0) else 0)) =
        ∑ I : Fin 3 → Fin n, b I *
          (if I 0 = j then (if I 1 = I 2 then 1 else 0) else 0) := by
    simpa [e, Equiv.arrowCongr] using hsum0
  have hsource :
      (∑ I : Fin 3 → Fin n,
        b (I ∘ σ) *
          (if (I ∘ σ) 0 = j then (if (I ∘ σ) 1 = (I ∘ σ) 2 then 1 else 0) else 0)) =
        ∑ I : Fin 3 → Fin n, b I *
          (if I 2 = j then (if I 0 = I 1 then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [hsym σ I]
    simp [σ, Equiv.swap_apply_def, eq_comm]
  rw [← hsource]
  exact hsum

lemma trace_slice_of_symmetric {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j : Fin n)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (I : Fin 3 → Fin n), b (I ∘ σ) = b I) :
    (∑ p : Fin n, degreeThreeLowerSliceMatrix b j p p) =
      3 * ∑ p : Fin n, b (diagIndex j p) := by
  rw [degreeThreeLowerSliceMatrix_trace]
  have h0 := sum_diag_guard b j
  have h1 := sum_guard_swap01 b j hsym
  have h2 := sum_guard_swap02 b j hsym
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h0]
  ring

lemma sum_hermiteTensorEntry_diagIndex {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    (∑ p : Fin n, hermiteTensorEntry x (diagIndex j p)) =
      x j * (x ⬝ᵥ x - (n : ℝ) - 2) := by
  classical
  simp [diagIndex, hermiteTensorEntry_three, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, dotProduct, mul_comm, mul_left_comm]
  rw [← Finset.mul_sum]
  ring

/-- For `0`-homogeneous `f`, the trace `∑_p b₃(f)_{j p p}` of the degree-three barycenter
equals `-𝔼[f(x) x_j]`, the negative of the `j`-th degree-one barycenter entry. -/

theorem integral_barycenter_diagIndex_eq_neg_coord {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (j : Fin n) :
    ∑ p : Fin n, barycenter 3 f (diagIndex j p) =
      -∫ x, f x * x j ∂(_root_.gaussianPi n) := by
  have hcoord : MemLp (fun x : Fin n → ℝ => x j) 2 (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X j
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval]
  have hcoordDot : MemLp (fun x : Fin n → ℝ => x j * (x ⬝ᵥ x)) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X j * ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.X i
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
  have h1int : Integrable (fun x => f x * x j) (_root_.gaussianPi n) :=
    hf.integrable_mul hcoord
  have h3int : Integrable (fun x => f x * x j * (x ⬝ᵥ x))
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hcoordDot).congr
    filter_upwards [] with x
    change f x * (x j * (x ⬝ᵥ x)) = f x * x j * (x ⬝ᵥ x)
    ring
  have hsumint : ∀ p : Fin n,
      Integrable (fun x => f x * hermiteTensorEntry x (diagIndex j p))
        (_root_.gaussianPi n) := by
    intro p
    change Integrable (fun x => f x * hermiteMulti (multIdx (diagIndex j p)) x)
      (_root_.gaussianPi n)
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi _)
  calc
    ∑ p : Fin n, barycenter 3 f (diagIndex j p) =
        ∑ p : Fin n, ∫ x, f x * hermiteTensorEntry x (diagIndex j p)
          ∂(_root_.gaussianPi n) := by
      rfl
    _ = ∫ x, ∑ p : Fin n,
        f x * hermiteTensorEntry x (diagIndex j p) ∂(_root_.gaussianPi n) := by
      symm
      exact integral_finsetSum Finset.univ (by
        intro p hp
        exact hsumint p)
    _ = ∫ x, f x *
        ∑ p : Fin n, hermiteTensorEntry x (diagIndex j p)
          ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum]
    _ = ∫ x, f x * (x j * (x ⬝ᵥ x - (n : ℝ) - 2))
          ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [sum_hermiteTensorEntry_diagIndex]
    _ = ∫ x, f x * x j * (x ⬝ᵥ x) -
        (n + 2 : ℝ) * (f x * x j) ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = (∫ x, f x * x j * (x ⬝ᵥ x) ∂(_root_.gaussianPi n)) -
        ∫ x, (n + 2 : ℝ) * (f x * x j) ∂(_root_.gaussianPi n) := by
      rw [integral_sub h3int ((h1int.const_mul (n + 2 : ℝ)))]
    _ = (n + 1 : ℝ) * ∫ x, f x * x j ∂(_root_.gaussianPi n) -
        (n + 2 : ℝ) * ∫ x, f x * x j ∂(_root_.gaussianPi n) := by
      rw [integral_coord_dot_gaussian_eq hn hf hhom j]
      rw [integral_const_mul]
    _ = -∫ x, f x * x j ∂(_root_.gaussianPi n) := by ring

/-- The index `(j, p, q) : Fin 3 → Fin n`. -/
def sliceIndex {n : ℕ} (j p q : Fin n) : Fin 3 → Fin n :=
  fun r => if r = 0 then j else if r = 1 then p else q

lemma sliceIndex_apply_zero {n : ℕ} (j p q : Fin n) : sliceIndex j p q 0 = j := by
  simp [sliceIndex]

lemma sliceIndex_apply_one {n : ℕ} (j p q : Fin n) : sliceIndex j p q 1 = p := by
  simp [sliceIndex]

lemma sliceIndex_apply_two {n : ℕ} (j p q : Fin n) : sliceIndex j p q 2 = q := by
  simp [sliceIndex]

lemma sum_slice_guard {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j p q : Fin n) :
    (∑ I : Fin 3 → Fin n, b I *
      (if I 0 = j then (if I 1 = p then (if I 2 = q then 1 else 0) else 0) else 0)) =
      b (sliceIndex j p q) := by
  classical
  rw [Finset.sum_eq_single (sliceIndex j p q)]
  · simp [sliceIndex]
  · intro I hI hne
    by_cases h0 : I 0 = j
    · by_cases h1 : I 1 = p
      · by_cases h2 : I 2 = q
        · have hIeq : I = sliceIndex j p q := by
            funext r
            fin_cases r <;> simp [sliceIndex, h0, h1, h2]
          exact (hne hIeq).elim
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]
  · simp [sliceIndex]

lemma degreeThreeLowerSliceMatrix_of_symmetric {n : ℕ} (b : (Fin 3 → Fin n) → ℝ) (j p q : Fin n)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (I : Fin 3 → Fin n), b (I ∘ σ) = b I) :
    degreeThreeLowerSliceMatrix b j p q = 3 * b (sliceIndex j p q) := by
  classical
  unfold degreeThreeLowerSliceMatrix
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum01 :
      (∑ I : Fin 3 → Fin n, b I *
        (if I 1 = j then (if I 0 = p then (if I 2 = q then 1 else 0) else 0) else 0)) =
        b (sliceIndex p j q) := by
    calc
      _ = ∑ I : Fin 3 → Fin n, b I *
          (if I 0 = p then (if I 1 = j then (if I 2 = q then 1 else 0) else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro I hI
            by_cases h0 : I 0 = p <;> by_cases h1 : I 1 = j <;> simp [h0, h1]
      _ = _ := sum_slice_guard b p j q
  have hsum02 :
      (∑ I : Fin 3 → Fin n, b I *
        (if I 2 = j then (if I 0 = p then (if I 1 = q then 1 else 0) else 0) else 0)) =
        b (sliceIndex p q j) := by
    calc
      _ = ∑ I : Fin 3 → Fin n, b I *
          (if I 0 = p then (if I 1 = q then (if I 2 = j then 1 else 0) else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro I hI
            by_cases h0 : I 0 = p <;> by_cases h2 : I 2 = j <;>
              by_cases h1 : I 1 = q <;> simp [h0, h1, h2]
      _ = _ := sum_slice_guard b p q j
  rw [sum_slice_guard b j p q, hsum01, hsum02]
  let σ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h01 : sliceIndex p j q = sliceIndex j p q ∘ σ01 := by
    funext r
    fin_cases r <;> simp [sliceIndex, σ01, Equiv.swap_apply_def]
  have h02 : sliceIndex p q j = (sliceIndex j p q ∘ σ01) ∘ σ12 := by
    funext r
    fin_cases r <;> simp [sliceIndex, σ01, σ12, Equiv.swap_apply_def]
  rw [h01, h02, hsym σ12 (sliceIndex j p q ∘ σ01), hsym σ01 (sliceIndex j p q)]
  ring

lemma degreeThreeLowerSliceMatrix_barycenter_entry {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (j p q : Fin n) :
    degreeThreeLowerSliceMatrix (barycenter 3 f) j p q =
      3 * barycenter 3 f (sliceIndex j p q) := by
  apply degreeThreeLowerSliceMatrix_of_symmetric
  intro σ I
  exact barycenter_comp_perm σ f I

lemma degreeThreeLowerSliceMatrix_barycenter_isSymm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (j : Fin n) :
    (degreeThreeLowerSliceMatrix (barycenter 3 f) j).IsSymm := by
  apply Matrix.IsSymm.ext
  intro p q
  rw [degreeThreeLowerSliceMatrix_barycenter_entry,
    degreeThreeLowerSliceMatrix_barycenter_entry]
  let σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h : sliceIndex j q p = sliceIndex j p q ∘ σ12 := by
    funext r
    fin_cases r <;> simp [sliceIndex, σ12, Equiv.swap_apply_def]
  rw [h, barycenter_comp_perm]

lemma symmetrizedSlice_barycenter_entry {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (j p q : Fin n) :
    symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q =
      3 * barycenter 3 f (sliceIndex j p q) := by
  rw [symmetrizeMatrix]
  have hM := degreeThreeLowerSliceMatrix_barycenter_isSymm f j
  rw [hM.apply p q, degreeThreeLowerSliceMatrix_barycenter_entry]
  ring

/-- The bijection `Fin n × Fin n × Fin n → (Fin 3 → Fin n)`, `(j, p, q) ↦ (j, p, q)`. -/
def tripleToIndex {n : ℕ} : (Fin n × Fin n × Fin n) → (Fin 3 → Fin n) :=
  fun t => sliceIndex t.1 t.2.1 t.2.2

lemma tripleToIndex_bijective {n : ℕ} : Function.Bijective (@tripleToIndex n) := by
  constructor
  · rintro ⟨j, p, q⟩ ⟨j', p', q'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [tripleToIndex, sliceIndex] at h0 h1 h2
    simp [h0, h1, h2]
  · intro I
    refine ⟨(I 0, I 1, I 2), ?_⟩
    funext r
    fin_cases r <;> simp [tripleToIndex, sliceIndex]

lemma sum_sq_barycenter_sliceIndex {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (barycenter 3 f (sliceIndex j p q)) ^ 2) = hsNormSqBarycenter 3 f := by
  have h := Fintype.sum_bijective (@tripleToIndex n) tripleToIndex_bijective
    (fun t : Fin n × Fin n × Fin n => (barycenter 3 f (tripleToIndex t)) ^ 2)
    (fun I : Fin 3 → Fin n => (barycenter 3 f I) ^ 2) (fun t => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  simpa [tripleToIndex, hsNormSqBarycenter] using h

lemma norm_sq_levelProjL2_le_norm_sq {n k : ℕ}
    (F : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) :
    ‖levelProjL2 (n := n) k F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [norm_sq_levelProjL2]
  have h := (hermiteL2_orthonormal (n := n)).sum_inner_products_le
    (x := F) (s := levelMultiIndexFinset n k)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma sum_sq_symmetrizedSlice_barycenter {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) =
      9 * hsNormSqBarycenter 3 f := by
  simp_rw [symmetrizedSlice_barycenter_entry]
  calc
    (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (3 * barycenter 3 f (sliceIndex j p q)) ^ 2) =
        9 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (barycenter 3 f (sliceIndex j p q)) ^ 2) := by
            simp_rw [mul_pow]
            norm_num
            have hfactor (G : Fin n → Fin n → Fin n → ℝ) :
                (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, 9 * G j p q) =
                  9 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, G j p q) := by
              calc
                (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, 9 * G j p q) =
                    ∑ j : Fin n, ∑ p : Fin n, 9 * (∑ q : Fin n, G j p q) := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      apply Finset.sum_congr rfl
                      intro p hp
                      exact (Finset.mul_sum Finset.univ (fun q : Fin n => G j p q) 9).symm
                _ = ∑ j : Fin n, 9 * (∑ p : Fin n, ∑ q : Fin n, G j p q) := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      exact (Finset.mul_sum Finset.univ
                        (fun p : Fin n => ∑ q : Fin n, G j p q) 9).symm
                _ = 9 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, G j p q) := by
                      exact (Finset.mul_sum Finset.univ
                        (fun j : Fin n => ∑ p : Fin n, ∑ q : Fin n, G j p q) 9).symm
            exact hfactor (fun j p q => (barycenter 3 f (sliceIndex j p q)) ^ 2)
    _ = 9 * hsNormSqBarycenter 3 f := by
      rw [sum_sq_barycenter_sliceIndex]

lemma sum_sq_symmetrizedSlice_barycenter_eq_levelProj {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) =
      54 * ‖levelProjL2 (n := n) 3 (hf.toLp f)‖ ^ 2 := by
  rw [sum_sq_symmetrizedSlice_barycenter,
    hsNormSqBarycenter_eq_factorial_mul_levelProj 3 f hf]
  norm_num
  ring

lemma sum_sq_symmetrizedSlice_barycenter_le {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) ≤
      54 * ‖hf.toLp f‖ ^ 2 := by
  rw [sum_sq_symmetrizedSlice_barycenter_eq_levelProj f hf]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_levelProjL2_le_norm_sq (n := n) (k := 3) (hf.toLp f)) (by norm_num)

/-- The index `(j) : Fin 1 → Fin n`. -/
def oneIndex {n : ℕ} (j : Fin n) : Fin 1 → Fin n :=
  fun _ => j

lemma oneIndex_bijective {n : ℕ} : Function.Bijective (@oneIndex n) := by
  constructor
  · intro j j' h
    have := congrFun h 0
    simpa [oneIndex] using this
  · intro I
    refine ⟨I 0, ?_⟩
    funext r
    fin_cases r
    rfl

lemma sum_sq_barycenter_oneIndex {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∑ j : Fin n, (barycenter 1 f (oneIndex j)) ^ 2) = hsNormSqBarycenter 1 f := by
  have h := Fintype.sum_bijective (@oneIndex n) oneIndex_bijective
    (fun j : Fin n => (barycenter 1 f (oneIndex j)) ^ 2)
    (fun I : Fin 1 → Fin n => (barycenter 1 f I) ^ 2) (fun j => rfl)
  simpa [hsNormSqBarycenter] using h

lemma barycenter_oneIndex_eq_coord {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) :
    barycenter 1 f (oneIndex j) = ∫ x, f x * x j ∂(_root_.gaussianPi n) := by
  simp [barycenter, oneIndex]

lemma sum_sq_trace_symmetrizedSlice_barycenter {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    (∑ j : Fin n,
      (∑ p : Fin n,
        symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) =
      9 * hsNormSqBarycenter 1 f := by
  have htrace (j : Fin n) :
      (∑ p : Fin n,
        symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2 =
        9 * (barycenter 1 f (oneIndex j)) ^ 2 := by
    rw [trace_symmetrizeMatrix,
      trace_slice_of_symmetric (b := barycenter 3 f) j]
    · rw [integral_barycenter_diagIndex_eq_neg_coord hn hf hhom j,
        barycenter_oneIndex_eq_coord]
      ring
    · intro σ I
      exact barycenter_comp_perm σ f I
  calc
    (∑ j : Fin n,
        (∑ p : Fin n,
          symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) =
        ∑ j : Fin n, 9 * (barycenter 1 f (oneIndex j)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          exact htrace j
    _ = 9 * (∑ j : Fin n, (barycenter 1 f (oneIndex j)) ^ 2) := by
          exact (Finset.mul_sum Finset.univ
            (fun j : Fin n => (barycenter 1 f (oneIndex j)) ^ 2) 9).symm
    _ = 9 * hsNormSqBarycenter 1 f := by
          rw [sum_sq_barycenter_oneIndex]

lemma sum_sq_trace_symmetrizedSlice_barycenter_eq_levelProj {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    (∑ j : Fin n,
      (∑ p : Fin n,
        symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) =
      9 * ‖levelProjL2 (n := n) 1 (hf.toLp f)‖ ^ 2 := by
  rw [sum_sq_trace_symmetrizedSlice_barycenter hn f hf hhom,
    hsNormSqBarycenter_eq_factorial_mul_levelProj 1 f hf]
  norm_num

lemma sum_sq_trace_symmetrizedSlice_barycenter_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    (∑ j : Fin n,
      (∑ p : Fin n,
        symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) ≤
      9 * ‖hf.toLp f‖ ^ 2 := by
  rw [sum_sq_trace_symmetrizedSlice_barycenter_eq_levelProj hn f hf hhom]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_levelProjL2_le_norm_sq (n := n) (k := 1) (hf.toLp f)) (by norm_num)

/-- For `0`-homogeneous `f`, the sphere integral of `degreeThreeLowerProjectionForm` at
`1 - θθᵀ` with the degree-three barycenter is at most `(1/6)² · 117 / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_degreeThreeLowerProjectionForm_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (degreeThreeLowerProjectionForm (barycenter 3 f) (projPerpMatrix θ))
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((-(6 : ℝ)⁻¹) ^ 2 *
          (117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
  let c : ℝ := (-(6 : ℝ)⁻¹) ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ j : Fin n, (degreeThreeLowerVector (barycenter 3 f) θ j) ^ 2
  have hg : Integrable g (sphereLaw n) := by
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro j hj
    exact integrable_sq_degreeThreeLowerVector hn (barycenter 3 f) j
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint : ∀ θ : Fin n → ℝ,
      degreeThreeLowerProjectionForm (barycenter 3 f) (projPerpMatrix θ) ≤
        c * g θ := by
    intro θ
    exact degreeThreeLowerProjectionForm_le_sum_sq (barycenter 3 f) θ
  have hinner :
      2 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) +
        ∑ j : Fin n,
          (∑ p : Fin n,
            symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2 ≤
      117 * ‖hf.toLp f‖ ^ 2 := by
    have hA := sum_sq_symmetrizedSlice_barycenter_le f hf
    have hB := sum_sq_trace_symmetrizedSlice_barycenter_le hn f hf hhom
    nlinarith
  have hagg :
      c * ((∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) +
          ∑ j : Fin n,
            (∑ p : Fin n,
              symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2)) ≤
      c * (117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left
    · rw [integral_pow_four_sphereLaw hn r]
      have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
      calc
        (3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
            (2 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) +
              ∑ j : Fin n,
                (∑ p : Fin n,
                  symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) =
            (2 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) +
              ∑ j : Fin n,
                (∑ p : Fin n,
                  symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2) /
              ((n : ℝ) * ((n : ℝ) + 2)) := by
                field_simp
        _ ≤ (117 * ‖hf.toLp f‖ ^ 2) /
              ((n : ℝ) * ((n : ℝ) + 2)) :=
          div_le_div_of_nonneg_right hinner (le_of_lt hden)
        _ = 117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by ring
    · dsimp [c]
      positivity
  calc
    ∫⁻ θ, ENNReal.ofReal
        (degreeThreeLowerProjectionForm (barycenter 3 f) (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) := by
        apply MeasureTheory.lintegral_mono_ae
        exact Filter.Eventually.of_forall (fun θ => ENNReal.ofReal_le_ofReal (hpoint θ))
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ = ENNReal.ofReal
        (c * ((∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * (∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p q) ^ 2) +
            ∑ j : Fin n,
              (∑ p : Fin n,
                symmetrizeMatrix (degreeThreeLowerSliceMatrix (barycenter 3 f) j) p p) ^ 2))) := by
      congr 1
      dsimp [g]
      rw [integral_sum_sq_degreeThreeLowerVector hn (barycenter 3 f) r]
    _ ≤ ENNReal.ofReal
        (c * (117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
      exact ENNReal.ofReal_le_ofReal hagg
    _ = ENNReal.ofReal
        ((-(6 : ℝ)⁻¹) ^ 2 *
          (117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
      congr 1

/-- The lower-level part of Theorem 6.1 of TR20-093 at source degree three: for a uniform
hyperplane frame law `ν` and `0`-homogeneous `f ∈ L²(γ_n)`, the expected squared mass of
`levelDefect 3 f A` on the levels `r < 3` is at most `(1/6)² · 117 / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_lower_level_three_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 3,
          ‖levelProjL2 (n := m) r (levelDefect 3 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        ((-(6 : ℝ)⁻¹) ^ 2 *
          (117 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
  have hn : 0 < n := by omega
  rw [lintegral_lower_level_three_frame_eq_sphere hmn ν hν f hres]
  have hbound := lintegral_degreeThreeLowerProjectionForm_le
    hn f hf hhom ⟨0, hn⟩
  simp_rw [degreeThreeLowerProjectionForm_projPerpMatrix] at hbound
  exact hbound

end
end UniqueGames.EldanMoshkovitz
