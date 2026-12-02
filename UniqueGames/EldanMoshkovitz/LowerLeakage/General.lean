import UniqueGames.EldanMoshkovitz.FixedDegree.Three
import Gaussian.Calculus.Gradient.FinsetSum
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.Hermite.Expansion.DerivativeCoeff
import Gaussian.Hermite.Multi.PolynomialBound

/-!
# Gaussian integration by parts for restricted Hermite tensor entries

The algebraic and analytic steps of the lower-leakage calculation in the proof of Theorem 6.1 of
Eldan–Moshkovitz (ECCC TR20-093) for arbitrary source degree.  For a matrix `A` and a source
tensor index `I`, the restricted Hermite entry `y ↦ H_I(Aᵀ y)` is integrated against target
Hermite entries of degree one, two and three by repeated Gaussian integration by parts; each
step differentiates the restricted entry, which contracts one source slot with a row of `A`.
The source entry is never expanded into monomials.

For a co-isometry whose row space is a hyperplane with unit normal `θ`, the remaining Hermite
integral of even degree `2s` is `normalEvenHermiteCoeff s · ∏_j θ_{I_j}`
(`integral_hermiteTensorEntry_even_of_normal`).  This gives closed forms for the level-one and
level-three coefficients of the restriction `(f^{=k})|_V`, which are rewritten as functions of
`Aᵀ A` and transported to the sphere.

## Main results

* `integral_hermiteTensorEntry_restrict_mul_three_pair_eq_integral_triple_contraction`: the
  pairing of a restricted entry with a target degree-three Hermite entry, as a triple
  contraction.
* `norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal`: the level-three
  squared norm of the restriction of `f^{=2s+3}` to a hyperplane.
* `lintegral_levelProjL2_three_odd_frame_eq_sphere`: its frame average as a sphere integral.
* `lintegral_levelProjL2_three_odd_frame_le`: for source degree five and `0`-homogeneous `f`,
  the frame average is at most `1058400 / (3! · 5!² · n (n + 2)) · ‖f‖²`.
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## One-slot contraction -/

/-- Differentiating a restricted Hermite tensor entry contracts one source slot with the target
coordinate. -/
lemma gradient_hermiteTensorEntry_restrict {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 1) → Fin n)
    (a : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
      ∑ p : Fin (k + 1), A a (I p) *
        hermiteTensorEntry (embed A y) (Fin.removeNth p I) := by
  have houter : ContDiff ℝ 1
      (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) := by
    simpa using
      (contDiff_hermiteMulti (n := n) (multIdx I) (1 : WithTop ℕ∞))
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
  have hembed : DifferentiableAt ℝ (embed A) y := by
    apply differentiableAt_pi.2
    intro i
    exact hcoord i
  have hcomp_diff : DifferentiableAt ℝ
      (fun z : Fin m → ℝ => hermiteMulti (n := n) (multIdx I) (embed A z)) y := by
    exact houter.differentiable_one.differentiableAt.comp y hembed
  have h_embed_fderiv :
      fderiv ℝ (embed A) y (Pi.single a (1 : ℝ)) = fun i => A a i := by
    have hpi : fderiv ℝ (embed A) y =
        ContinuousLinearMap.pi (fun i =>
          fderiv ℝ (fun z : Fin m → ℝ => embed A z i) y) := by
      apply fderiv_pi
      intro i
      exact hcoord i
    rw [hpi]
    funext i
    change fderiv ℝ (fun z : Fin m → ℝ => embed A z i) y
      (Pi.single a (1 : ℝ)) = A a i
    rw [← Gaussian.gradient'_apply_eq_fderiv_pi_single
      (fun z : Fin m → ℝ => embed A z i) y (hcoord i) a]
    exact gradient_embed_coord A i a y
  have hmult (p : Fin (k + 1)) :
      multIdx (Fin.removeNth p I) =
        subUnit (n := n) (multIdx I) (I p) := by
    have h := multIdx_insertNth (p := p) (b := I p)
      (J := Fin.removeNth p I)
    rw [Fin.insertNth_self_removeNth] at h
    have h' := congrArg (fun α => subUnit (n := n) α (I p)) h
    rw [subUnit_addUnit] at h'
    exact h'.symm
  calc
    gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
        fderiv ℝ (fun z : Fin m → ℝ =>
          hermiteMulti (n := n) (multIdx I) (embed A z)) y
          (Pi.single a (1 : ℝ)) := by
      rw [show (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) =
          (fun z : Fin m → ℝ =>
            hermiteMulti (n := n) (multIdx I) (embed A z)) by
          funext z
          rfl]
      exact Gaussian.gradient'_apply_eq_fderiv_pi_single _ _ hcomp_diff a
    _ = fderiv ℝ (fun x : Fin n → ℝ =>
          hermiteMulti (n := n) (multIdx I) x) (embed A y)
          (fderiv ℝ (embed A) y (Pi.single a (1 : ℝ))) := by
      change fderiv ℝ
        ((fun x : Fin n → ℝ =>
          hermiteMulti (n := n) (multIdx I) x) ∘ embed A) y
          (Pi.single a (1 : ℝ)) = _
      rw [fderiv_comp y houter.differentiable_one.differentiableAt hembed]
      rfl
    _ = ∑ i : Fin n,
          gradient' (fun x : Fin n → ℝ =>
            hermiteMulti (n := n) (multIdx I) x) (embed A y) i *
            (fderiv ℝ (embed A) y (Pi.single a (1 : ℝ))) i := by
      symm
      exact inner_gradient'_eq_fderiv
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x)
        houter (embed A y) (fderiv ℝ (embed A) y (Pi.single a (1 : ℝ)))
    _ = ∑ i : Fin n,
          (multIdx I i : ℝ) *
            (A a i * hermiteMulti (n := n)
              (subUnit (n := n) (multIdx I) i) (embed A y)) := by
      rw [h_embed_fderiv]
      apply Finset.sum_congr rfl
      intro i hi
      rw [gradient_hermiteMulti]
      ring
    _ = ∑ p : Fin (k + 1), A a (I p) *
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) := by
      calc
        ∑ i : Fin n, (multIdx I i : ℝ) *
              (A a i * hermiteMulti (n := n)
                (subUnit (n := n) (multIdx I) i) (embed A y))
            = ∑ p : Fin (k + 1), A a (I p) *
                hermiteMulti (n := n)
                  (subUnit (n := n) (multIdx I) (I p)) (embed A y) := by
                exact (sum_multIdx_mul (J := I)
                  (G := fun i : Fin n => A a i *
                    hermiteMulti (n := n)
                      (subUnit (n := n) (multIdx I) i) (embed A y)))
        _ = ∑ p : Fin (k + 1), A a (I p) *
              hermiteTensorEntry (embed A y) (Fin.removeNth p I) := by
          apply Finset.sum_congr rfl
          intro p hp
          change A a (I p) *
              hermiteMulti (n := n)
                (subUnit (n := n) (multIdx I) (I p)) (embed A y) =
            A a (I p) *
              hermiteMulti (n := n)
                (multIdx (Fin.removeNth p I)) (embed A y)
          rw [hmult p]

/-! ## Two-slot contraction -/

/-- Two ordered coordinate derivatives of a restricted Hermite tensor entry contract two distinct
source slots with the corresponding rows of `A`.  The nested sum is written in derivative order,
as used by the Gaussian integration by parts below. -/
lemma gradient_gradient_hermiteTensorEntry_restrict {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 2) → Fin n)
    (a b : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ =>
      gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a) y b =
      ∑ p : Fin (k + 2), A a (I p) *
        (∑ q : Fin (k + 1), A b ((Fin.removeNth p I) q) *
          hermiteTensorEntry (embed A y)
            (Fin.removeNth q (Fin.removeNth p I))) := by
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
  have hembed : DifferentiableAt ℝ (embed A) y := by
    apply differentiableAt_pi.2
    intro i
    exact hcoord i
  have hrestricted_diff (J : Fin (k + 1) → Fin n) :
      DifferentiableAt ℝ
        (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) J) y := by
    have houter : ContDiff ℝ 1
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx J) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx J) (1 : WithTop ℕ∞))
    change DifferentiableAt ℝ
      (fun z : Fin m → ℝ => hermiteMulti (n := n) (multIdx J) (embed A z)) y
    exact houter.differentiable_one.differentiableAt.comp y hembed
  have hfirst_fun :
      (fun z : Fin m → ℝ =>
        gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a) =
      (fun z : Fin m → ℝ =>
        ∑ p : Fin (k + 2), A a (I p) *
          hermiteTensorEntry (embed A z) (Fin.removeNth p I)) := by
    funext z
    exact gradient_hermiteTensorEntry_restrict A I a z
  rw [hfirst_fun]
  rw [gradient_finset_sum Finset.univ _ y b
    (fun p _ => by
      have hfun :
          (fun z : Fin m → ℝ => A a (I p) *
            hermiteTensorEntry (embed A z) (Fin.removeNth p I)) =
          (A a (I p) •
            (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z)
              (Fin.removeNth p I))) := by
        funext z
        simp [smul_eq_mul]
      rw [hfun]
      exact (hrestricted_diff (Fin.removeNth p I)).const_smul (A a (I p)))]
  apply Finset.sum_congr rfl
  intro p hp
  calc
    gradient' (fun z : Fin m → ℝ => A a (I p) *
        hermiteTensorEntry (embed A z) (Fin.removeNth p I)) y b =
      A a (I p) * gradient'
        (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) (Fin.removeNth p I)) y b := by
          have hfun :
              (fun z : Fin m → ℝ => A a (I p) *
                hermiteTensorEntry (embed A z) (Fin.removeNth p I)) =
              (A a (I p) •
                (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z)
                  (Fin.removeNth p I))) := by
            funext z
            simp [smul_eq_mul]
          rw [hfun]
          exact gradient'_const_smul (A a (I p))
            (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z)
              (Fin.removeNth p I)) y (hrestricted_diff (Fin.removeNth p I)) b
    _ = A a (I p) *
        (∑ q : Fin (k + 1), A b ((Fin.removeNth p I) q) *
          hermiteTensorEntry (embed A y)
            (Fin.removeNth q (Fin.removeNth p I))) := by
          rw [gradient_hermiteTensorEntry_restrict]

/-! ## Three-slot contraction -/

/-- Three ordered coordinate derivatives of a restricted Hermite tensor entry contract three
ordered source slots with the corresponding rows of `A`.  The nested sums are written in
derivative order, as used by the next Gaussian integration by parts step. -/
lemma gradient_gradient_gradient_hermiteTensorEntry_restrict {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 3) → Fin n)
    (a b c : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ =>
      gradient' (fun w : Fin m → ℝ =>
        gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a) z b) y c =
      ∑ p : Fin (k + 3), A a (I p) *
        (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 1), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) := by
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
  have hembed : DifferentiableAt ℝ (embed A) y := by
    apply differentiableAt_pi.2
    intro i
    exact hcoord i
  have hrestricted_diff (J : Fin (k + 1) → Fin n) :
      DifferentiableAt ℝ
        (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) J) y := by
    have houter : ContDiff ℝ 1
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx J) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx J) (1 : WithTop ℕ∞))
    change DifferentiableAt ℝ
      (fun z : Fin m → ℝ => hermiteMulti (n := n) (multIdx J) (embed A z)) y
    exact houter.differentiable_one.differentiableAt.comp y hembed
  have hrestricted_gradient_diff (J : Fin (k + 2) → Fin n) :
      DifferentiableAt ℝ
        (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) J) z b) y := by
    have houter : ContDiff ℝ 2
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx J) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx J) (2 : WithTop ℕ∞))
    have hembed' : ContDiff ℝ 2 (embed A) := by
      refine contDiff_pi.2 ?_
      intro i
      change ContDiff ℝ 2 (fun z : Fin m → ℝ => ∑ r : Fin m, A r i * z r)
      fun_prop
    have hJ : ContDiff ℝ 2
        (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) J) :=
      by
        change ContDiff ℝ 2
          ((fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx J) x) ∘ embed A)
        exact houter.comp hembed'
    exact (Gaussian.differentiable_gradient'
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) J) hJ b) y
  have hsecond_fun :
      (fun z : Fin m → ℝ =>
        gradient' (fun w : Fin m → ℝ =>
          gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a) z b) =
      (fun z : Fin m → ℝ =>
        ∑ p : Fin (k + 3), A a (I p) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            hermiteTensorEntry (embed A z)
              (Fin.removeNth q (Fin.removeNth p I)))) := by
    funext z
    exact gradient_gradient_hermiteTensorEntry_restrict A I a b z
  rw [hsecond_fun]
  rw [gradient_finset_sum Finset.univ _ y c
    (fun p _ => by
      have hinner :
          (fun z : Fin m → ℝ =>
            ∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A z)
                (Fin.removeNth q (Fin.removeNth p I))) =
          (fun z : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ =>
              hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b) := by
        funext z
        exact (gradient_hermiteTensorEntry_restrict A (Fin.removeNth p I) b z).symm
      have hfun :
          (fun z : Fin m → ℝ => A a (I p) *
            (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
              hermiteTensorEntry (embed A z)
                (Fin.removeNth q (Fin.removeNth p I)))) =
          (A a (I p) •
            (fun z : Fin m → ℝ =>
              gradient' (fun w : Fin m → ℝ =>
                hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b)) := by
        funext z
        rw [congrFun hinner z]
        simp [smul_eq_mul]
      rw [hfun]
      exact (hrestricted_gradient_diff (Fin.removeNth p I)).const_smul (A a (I p)))]
  apply Finset.sum_congr rfl
  intro p hp
  have hinner :
      (fun z : Fin m → ℝ =>
        ∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          hermiteTensorEntry (embed A z)
            (Fin.removeNth q (Fin.removeNth p I))) =
      (fun z : Fin m → ℝ =>
        gradient' (fun w : Fin m → ℝ =>
          hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b) := by
    funext z
    exact (gradient_hermiteTensorEntry_restrict A (Fin.removeNth p I) b z).symm
  calc
    gradient' (fun z : Fin m → ℝ => A a (I p) *
        (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          hermiteTensorEntry (embed A z)
            (Fin.removeNth q (Fin.removeNth p I)))) y c =
      A a (I p) * gradient'
        (fun z : Fin m → ℝ =>
          ∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            hermiteTensorEntry (embed A z)
              (Fin.removeNth q (Fin.removeNth p I))) y c := by
        have hsum_fun :
            (fun z : Fin m → ℝ => A a (I p) *
              (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth q (Fin.removeNth p I)))) =
            (fun z : Fin m → ℝ => A a (I p) *
              gradient' (fun w : Fin m → ℝ =>
                hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b) := by
          funext z
          rw [congrFun hinner z]
        have hfun :
            (fun z : Fin m → ℝ => A a (I p) *
              gradient' (fun w : Fin m → ℝ =>
                hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b) =
            (A a (I p) •
              (fun z : Fin m → ℝ =>
                gradient' (fun w : Fin m → ℝ =>
                  hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b)) := by
          funext z
          simp [smul_eq_mul]
        rw [hsum_fun, hfun]
        rw [gradient'_const_smul (A a (I p))
          (fun z : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ =>
              hermiteTensorEntry (embed A w) (Fin.removeNth p I)) z b) y
          (hrestricted_gradient_diff (Fin.removeNth p I)) c]
        rw [hinner]
    _ = A a (I p) *
        (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 1), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))) := by
      rw [hinner]
      rw [gradient_gradient_hermiteTensorEntry_restrict
        (A := A) (I := Fin.removeNth p I) (a := b) (b := c)]

/-! ## Smoothness and degree-two growth side conditions -/

/-- A restricted Hermite tensor entry is twice continuously differentiable. -/
lemma contDiff_hermiteTensorEntry_restrict {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin n) :
    ContDiff ℝ 2
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) := by
  have houter : ContDiff ℝ 2
      (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) := by
    simpa using
      (contDiff_hermiteMulti (n := n) (multIdx I) (2 : WithTop ℕ∞))
  have hembed : ContDiff ℝ 2 (embed A) := by
    refine contDiff_pi.2 ?_
    intro i
    change ContDiff ℝ 2 (fun y : Fin m → ℝ =>
      ∑ r : Fin m, A r i * y r)
    fun_prop
  change ContDiff ℝ 2
    ((fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) ∘ embed A)
  exact houter.comp hembed

/-! ## Norm growth of the linear restriction map -/

/-- The linear embedding used for restriction has at most linear growth in the source norm. -/
lemma embed_norm_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ y : Fin m → ℝ, ‖embed A y‖ ≤ C * (1 + ‖y‖) := by
  choose C hC hcoord using fun i : Fin n => embed_coord_polynomial_growth A i
  let Csum : ℝ := 1 + ∑ i : Fin n, C i
  have hCsum : 0 < Csum := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, C i :=
      Finset.sum_nonneg (fun i _ => (hC i).le)
    dsimp [Csum]
    linarith
  refine ⟨Csum, hCsum, ?_⟩
  intro y
  have hCsum_nonneg : 0 ≤ Csum := hCsum.le
  have hyfactor : 0 ≤ 1 + ‖y‖ := by positivity
  have hcoord_sum (i : Fin n) :
      ‖(embed A y) i‖ ≤ Csum * (1 + ‖y‖) := by
    have hCi : C i ≤ ∑ j : Fin n, C j := by
      exact Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
    have hCi' : C i ≤ Csum := by
      dsimp [Csum]
      linarith
    calc
      ‖(embed A y) i‖ ≤ C i * (1 + ‖y‖) := hcoord i y
      _ ≤ Csum * (1 + ‖y‖) := by
        exact mul_le_mul_of_nonneg_right hCi' hyfactor
  have hsup :
      (Finset.univ.sup fun i : Fin n => ‖(embed A y) i‖₊) ≤
        ⟨Csum * (1 + ‖y‖), mul_nonneg hCsum_nonneg hyfactor⟩ := by
    refine Finset.sup_le_iff.2 ?_
    intro i hi
    exact_mod_cast hcoord_sum i
  rw [Pi.norm_def]
  exact_mod_cast hsup

/-! ## Arbitrary-degree restricted-entry growth -/

set_option maxHeartbeats 2000000 in
/-- A restricted Hermite tensor entry has polynomial growth in the source norm, for every source
degree.  This is the growth hypothesis of the arbitrary-degree Gaussian integration by parts
below. -/
lemma hermiteTensorEntry_restrict_polynomial_growth {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin k → Fin n) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ p) := by
  obtain ⟨C0, hC0, hpoly⟩ :=
    hermiteMulti_polynomial_bound (n := n) (multIdx I)
  obtain ⟨Cembed, hCembed, hEmbed⟩ := embed_norm_polynomial_growth A
  let B : ℝ := Cembed + 1
  let mNat : ℕ := Finset.univ.sup (fun i : Fin n => multIdx I i)
  let K : ℝ := 1 + B ^ mNat
  let pNat : ℕ := mNat * n
  have pow_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ N : ℕ, a ^ N ≤ b ^ N := by
    intro a b ha hab N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hab ha
          (pow_nonneg (le_trans ha hab) N)
  have pow_exp_mono : ∀ {a : ℝ}, 1 ≤ a → ∀ r s : ℕ, r ≤ s → a ^ r ≤ a ^ s := by
    intro a ha r s hrs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [pow_add]
    have hpowt : 1 ≤ a ^ t := by
      exact le_trans (by norm_num) (pow_mono (by norm_num) ha t)
    have hpowr : 0 ≤ a ^ r := pow_nonneg (by linarith) r
    nlinarith
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hmNat (i : Fin n) : multIdx I i ≤ mNat := by
    exact Finset.le_sup (s := (Finset.univ : Finset (Fin n)))
      (f := fun j : Fin n => multIdx I j) (by simp)
  let Cfinal : ℝ := C0 * K ^ n * (2 : ℝ) ^ pNat
  refine ⟨Cfinal, pNat, (by dsimp [Cfinal]; positivity), ?_⟩
  intro y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hyfactor : 0 ≤ 1 + ‖y‖ := by linarith
  have hpow_norm :
      (1 + ‖y‖) ^ pNat ≤ (2 : ℝ) ^ pNat * (1 + ‖y‖ ^ pNat) := by
    by_cases hy1 : ‖y‖ ≤ 1
    · have hbase : 1 + ‖y‖ ≤ (2 : ℝ) := by linarith
      have hpow : (1 + ‖y‖) ^ pNat ≤ (2 : ℝ) ^ pNat := by
        exact pow_mono (by positivity) hbase pNat
      have hright : (2 : ℝ) ^ pNat ≤
          (2 : ℝ) ^ pNat * (1 + ‖y‖ ^ pNat) := by
        have hnonneg : 0 ≤ (2 : ℝ) ^ pNat := by positivity
        have hone : 1 ≤ 1 + ‖y‖ ^ pNat := by
          linarith [pow_nonneg hy pNat]
        exact le_mul_of_one_le_right hnonneg hone
      exact le_trans hpow hright
    · have hy1' : 1 ≤ ‖y‖ := le_of_not_ge hy1
      have hbase : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
      have hpow : (1 + ‖y‖) ^ pNat ≤ (2 * ‖y‖) ^ pNat := by
        exact pow_mono (by positivity) hbase pNat
      calc
        (1 + ‖y‖) ^ pNat ≤ (2 * ‖y‖) ^ pNat := hpow
        _ = (2 : ℝ) ^ pNat * ‖y‖ ^ pNat := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ pNat * (1 + ‖y‖ ^ pNat) := by
          exact mul_le_mul_of_nonneg_left
            (by linarith [pow_nonneg hy pNat]) (by positivity)
  have hbase_one : 1 ≤ B * (1 + ‖y‖) := by
    have hmul : 1 ≤ B * 1 := by simpa using hB
    exact le_trans hmul (mul_le_mul_of_nonneg_left (by linarith) hBpos.le)
  have hfactor (i : Fin n) :
      1 + |(embed A y) i| ^ multIdx I i ≤
        K * (1 + ‖y‖) ^ mNat := by
    have hcoord : |(embed A y) i| ≤ B * (1 + ‖y‖) := by
      have hcoord' : ‖(embed A y) i‖ ≤
          Cembed * (1 + ‖y‖) := by
        exact le_trans (norm_le_pi_norm (embed A y) i) (hEmbed y)
      have hCembedB : Cembed ≤ B := by
        dsimp [B]
        linarith
      have hcoord'' : ‖(embed A y) i‖ ≤ B * (1 + ‖y‖) := by
        exact le_trans hcoord' (mul_le_mul_of_nonneg_right hCembedB hyfactor)
      simpa [Real.norm_eq_abs] using hcoord''
    have hpow_coord :
        |(embed A y) i| ^ multIdx I i ≤
          (B * (1 + ‖y‖)) ^ mNat := by
      have hpow_base :
          |(embed A y) i| ^ multIdx I i ≤
            (B * (1 + ‖y‖)) ^ multIdx I i := by
        exact pow_mono (abs_nonneg _) hcoord (multIdx I i)
      exact le_trans hpow_base
        (by
          exact pow_exp_mono hbase_one _ _ (hmNat i))
    have hpow_one : 1 ≤ (1 + ‖y‖) ^ mNat := by
      simpa using
        (pow_mono (a := (1 : ℝ)) (b := 1 + ‖y‖) (by norm_num)
          (by linarith [hy]) mNat)
    calc
      1 + |(embed A y) i| ^ multIdx I i ≤
          1 + (B * (1 + ‖y‖)) ^ mNat := by linarith
      _ = 1 + B ^ mNat * (1 + ‖y‖) ^ mNat := by
        rw [mul_pow]
      _ ≤ (1 + B ^ mNat) * (1 + ‖y‖) ^ mNat := by
        nlinarith [hpow_one]
  have hprod :
      (∏ i : Fin n, (1 + |(embed A y) i| ^ multIdx I i)) ≤
        ∏ i : Fin n, (K * (1 + ‖y‖) ^ mNat) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i hi
    exact hfactor i
  have hprod' :
      (∏ i : Fin n, (K * (1 + ‖y‖) ^ mNat)) =
        K ^ n * (1 + ‖y‖) ^ pNat := by
    calc
      (∏ i : Fin n, (K * (1 + ‖y‖) ^ mNat)) =
          (K * (1 + ‖y‖) ^ mNat) ^ n := by simp
      _ = K ^ n * ((1 + ‖y‖) ^ mNat) ^ n := by rw [mul_pow]
      _ = K ^ n * (1 + ‖y‖) ^ (mNat * n) := by rw [← pow_mul]
      _ = K ^ n * (1 + ‖y‖) ^ pNat := by rfl
  calc
    ‖hermiteTensorEntry (embed A y) I‖ =
        ‖hermiteMulti (n := n) (multIdx I) (embed A y)‖ := by rfl
    _ ≤ C0 * ∏ i : Fin n, (1 + |(embed A y) i| ^ multIdx I i) := hpoly (embed A y)
    _ ≤ C0 * ∏ i : Fin n, (K * (1 + ‖y‖) ^ mNat) := by
      exact mul_le_mul_of_nonneg_left hprod hC0.le
    _ = C0 * (K ^ n * (1 + ‖y‖) ^ pNat) := by rw [hprod']
    _ ≤ C0 * (K ^ n * ((2 : ℝ) ^ pNat * (1 + ‖y‖ ^ pNat))) := by
      have hinner : K ^ n * (1 + ‖y‖) ^ pNat ≤
          K ^ n * ((2 : ℝ) ^ pNat * (1 + ‖y‖ ^ pNat)) := by
        exact mul_le_mul_of_nonneg_left hpow_norm (by positivity)
      exact mul_le_mul_of_nonneg_left hinner hC0.le
    _ = Cfinal * (1 + ‖y‖ ^ pNat) := by
      dsimp [Cfinal]
      ring

set_option maxHeartbeats 2000000 in
/-- The derivative of a restricted Hermite tensor entry has polynomial growth.  The exponent is a
natural number so that one exponent can be shared across the finitely many contracted entries in
the two-slot Gaussian integration by parts. -/
lemma hermiteTensorEntry_restrict_fderiv_polynomial_growth {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 1) → Fin n) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
  classical
  choose C p hC hbound using fun q : Fin (k + 1) =>
    hermiteTensorEntry_restrict_polynomial_growth A (Fin.removeNth q I)
  let pTotal : ℕ := ∑ q : Fin (k + 1), p q
  let D : Fin m → ℝ := fun a =>
    ∑ q : Fin (k + 1), 2 * ‖A a (I q)‖ * C q
  let Dsum : ℝ := ∑ a : Fin m, D a
  have hpP (q : Fin (k + 1)) : p q ≤ pTotal := by
    change p q ≤ ∑ r : Fin (k + 1), p r
    exact Finset.single_le_sum (fun r _ => Nat.zero_le (p r)) (Finset.mem_univ q)
  have pow_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ N : ℕ, a ^ N ≤ b ^ N := by
    intro a b ha hab N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hab ha
          (pow_nonneg (le_trans ha hab) N)
  have pow_exp_mono : ∀ {a : ℝ}, 1 ≤ a → ∀ r s : ℕ, r ≤ s → a ^ r ≤ a ^ s := by
    intro a ha r s hrs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [pow_add]
    have hpowt : 1 ≤ a ^ t := by
      simpa using (pow_mono (a := (1 : ℝ)) (b := a) (by norm_num) ha t)
    have hpowr : 0 ≤ a ^ r := pow_nonneg (by linarith) r
    nlinarith
  have hpow_bound (r : ℝ) (hr : 0 ≤ r) (q : Fin (k + 1)) :
      1 + r ^ p q ≤ 2 * (1 + r ^ pTotal) := by
    by_cases hr1 : r ≤ 1
    · have hpow : r ^ p q ≤ 1 := by
        simpa using
          (pow_mono (a := r) (b := (1 : ℝ)) hr (by linarith) (p q))
      nlinarith [pow_nonneg hr pTotal]
    · have hr1' : 1 ≤ r := le_of_not_ge hr1
      have hpow : r ^ p q ≤ r ^ pTotal := pow_exp_mono hr1' _ _ (hpP q)
      nlinarith [pow_nonneg hr pTotal]
  have hD_nonneg (a : Fin m) : 0 ≤ D a := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro q hq
    have hCq : 0 ≤ C q := (hC q).le
    positivity
  have hDsum_nonneg : 0 ≤ Dsum := by
    dsimp [Dsum]
    exact Finset.sum_nonneg (fun a _ => hD_nonneg a)
  have hgrad (a : Fin m) (z : Fin m → ℝ) :
      ‖gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a‖ ≤
        D a * (1 + ‖z‖ ^ pTotal) := by
    rw [gradient_hermiteTensorEntry_restrict]
    have hterm (q : Fin (k + 1)) :
        ‖A a (I q)‖ * (C q * (1 + ‖z‖ ^ p q)) ≤
          (2 * ‖A a (I q)‖ * C q) * (1 + ‖z‖ ^ pTotal) := by
      have hq := hpow_bound ‖z‖ (norm_nonneg z) q
      have hCq : 0 ≤ C q := (hC q).le
      calc
        ‖A a (I q)‖ * (C q * (1 + ‖z‖ ^ p q)) ≤
            ‖A a (I q)‖ * (C q * (2 * (1 + ‖z‖ ^ pTotal))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hq hCq) (norm_nonneg _)
        _ = (2 * ‖A a (I q)‖ * C q) * (1 + ‖z‖ ^ pTotal) := by ring
    calc
      ‖∑ q : Fin (k + 1), A a (I q) *
          hermiteTensorEntry (embed A z) (Fin.removeNth q I)‖ ≤
          ∑ q : Fin (k + 1),
            ‖A a (I q) * hermiteTensorEntry (embed A z) (Fin.removeNth q I)‖ := by
              simpa using
                (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 1))))
                  (f := fun q : Fin (k + 1) =>
                    A a (I q) * hermiteTensorEntry (embed A z) (Fin.removeNth q I)))
      _ = ∑ q : Fin (k + 1), ‖A a (I q)‖ *
          ‖hermiteTensorEntry (embed A z) (Fin.removeNth q I)‖ := by
            apply Finset.sum_congr rfl
            intro q hq
            simp [norm_mul]
      _ ≤ ∑ q : Fin (k + 1), ‖A a (I q)‖ *
          (C q * (1 + ‖z‖ ^ p q)) := by
            apply Finset.sum_le_sum
            intro q hq
            exact mul_le_mul_of_nonneg_left (hbound q z) (norm_nonneg _)
      _ ≤ ∑ q : Fin (k + 1),
          (2 * ‖A a (I q)‖ * C q) * (1 + ‖z‖ ^ pTotal) := by
            apply Finset.sum_le_sum
            intro q hq
            exact hterm q
      _ = D a * (1 + ‖z‖ ^ pTotal) := by
            dsimp [D]
            rw [Finset.sum_mul]
  have hcont : ContDiff ℝ 2
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) :=
    contDiff_hermiteTensorEntry_restrict A I
  have hfd (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z‖ ≤
        Dsum * (1 + ‖z‖ ^ pTotal) := by
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z‖ ≤
          ∑ a : Fin m,
            ‖gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I)
          (hcont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) z
      _ ≤ ∑ a : Fin m, D a * (1 + ‖z‖ ^ pTotal) := by
        exact Finset.sum_le_sum (fun a _ => hgrad a z)
      _ = Dsum * (1 + ‖z‖ ^ pTotal) := by
        simp [Dsum, Finset.sum_mul]
  refine ⟨Dsum + 1, pTotal, by linarith, ?_⟩
  intro y
  calc
    ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) y‖ ≤
        Dsum * (1 + ‖y‖ ^ pTotal) := hfd y
    _ ≤ (Dsum + 1) * (1 + ‖y‖ ^ pTotal) := by
      have hfactor : 0 ≤ 1 + ‖y‖ ^ pTotal := by positivity
      nlinarith

set_option maxHeartbeats 2000000 in
/-- The first Gaussian integration by parts for a restricted Hermite tensor entry against a
target coordinate `y_a`. -/
lemma integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 1) → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a
          ∂(_root_.gaussianPi m) := by
  obtain ⟨C, p, hC, hgrowth⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨C', p', hC', hgrad_growth⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hgrowth' : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ p) := by
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro y
    simpa [Real.rpow_natCast] using hgrowth y
  have hgrad_growth' : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
    refine ⟨C', (p' : ℝ), hC', by positivity, ?_⟩
    intro y
    simpa [Real.rpow_natCast] using hgrad_growth y
  have hcont : ContDiff ℝ 1
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) :=
    (contDiff_hermiteTensorEntry_restrict A I).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I)
    (i := a) hcont.differentiable_one hgrowth' hgrad_growth'
  have h' :
      ∫ y : Fin m → ℝ, y a * hermiteTensorEntry (embed A y) I
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using h
  simpa [mul_comm] using h'

set_option maxHeartbeats 2000000 in
/-- Polynomial growth of the fderivative of a contracted restricted Hermite entry. -/
lemma hermiteTensorEntry_restrict_gradient_fderiv_polynomial_growth {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 2) → Fin n) (b : Fin m) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ
            (fun z : Fin m → ℝ =>
              gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z b) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
  classical
  choose C p hC hbound using fun u : Fin (k + 2) × Fin (k + 1) =>
    hermiteTensorEntry_restrict_polynomial_growth A
      (Fin.removeNth u.2 (Fin.removeNth u.1 I))
  let pTotal : ℕ := ∑ u : Fin (k + 2) × Fin (k + 1), p u
  let D : Fin m → ℝ := fun a =>
    ∑ u : Fin (k + 2) × Fin (k + 1),
      2 * ‖A b (I u.1)‖ * ‖A a ((Fin.removeNth u.1 I) u.2)‖ * C u
  let Dsum : ℝ := ∑ a : Fin m, D a
  have hpTotal (u : Fin (k + 2) × Fin (k + 1)) : p u ≤ pTotal := by
    change p u ≤ ∑ v : Fin (k + 2) × Fin (k + 1), p v
    exact Finset.single_le_sum (fun v _ => Nat.zero_le (p v)) (Finset.mem_univ u)
  have pow_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ N : ℕ, a ^ N ≤ b ^ N := by
    intro a b ha hab N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hab ha
          (pow_nonneg (le_trans ha hab) N)
  have pow_exp_mono : ∀ {a : ℝ}, 1 ≤ a → ∀ r s : ℕ, r ≤ s → a ^ r ≤ a ^ s := by
    intro a ha r s hrs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [pow_add]
    have hpowt : 1 ≤ a ^ t := by
      simpa using (pow_mono (a := (1 : ℝ)) (b := a) (by norm_num) ha t)
    have hpowr : 0 ≤ a ^ r := pow_nonneg (by linarith) r
    nlinarith
  have hpow_bound (r : ℝ) (hr : 0 ≤ r)
      (u : Fin (k + 2) × Fin (k + 1)) :
      1 + r ^ p u ≤ 2 * (1 + r ^ pTotal) := by
    by_cases hr1 : r ≤ 1
    · have hpow : r ^ p u ≤ 1 := by
        simpa using
          (pow_mono (a := r) (b := (1 : ℝ)) hr (by linarith) (p u))
      nlinarith [pow_nonneg hr pTotal]
    · have hr1' : 1 ≤ r := le_of_not_ge hr1
      have hpow : r ^ p u ≤ r ^ pTotal :=
        pow_exp_mono hr1' _ _ (hpTotal u)
      nlinarith [pow_nonneg hr pTotal]
  have hD_nonneg (a : Fin m) : 0 ≤ D a := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro u hu
    have hCu : 0 ≤ C u := (hC u).le
    positivity
  have hDsum_nonneg : 0 ≤ Dsum := by
    dsimp [Dsum]
    exact Finset.sum_nonneg (fun a _ => hD_nonneg a)
  have hgrad (a : Fin m) (z : Fin m → ℝ) :
      ‖gradient'
          (fun x : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b) z a‖ ≤
        D a * (1 + ‖z‖ ^ pTotal) := by
    rw [gradient_gradient_hermiteTensorEntry_restrict]
    have hterm (u : Fin (k + 2) × Fin (k + 1)) :
        ‖A b (I u.1)‖ *
            (‖A a ((Fin.removeNth u.1 I) u.2)‖ *
              ‖hermiteTensorEntry (embed A z)
                (Fin.removeNth u.2 (Fin.removeNth u.1 I))‖) ≤
          (2 * ‖A b (I u.1)‖ * ‖A a ((Fin.removeNth u.1 I) u.2)‖ * C u) *
            (1 + ‖z‖ ^ pTotal) := by
      have hu := hpow_bound ‖z‖ (norm_nonneg z) u
      have hCu : 0 ≤ C u := (hC u).le
      calc
        ‖A b (I u.1)‖ *
              (‖A a ((Fin.removeNth u.1 I) u.2)‖ *
                ‖hermiteTensorEntry (embed A z)
                  (Fin.removeNth u.2 (Fin.removeNth u.1 I))‖) ≤
            ‖A b (I u.1)‖ *
              (‖A a ((Fin.removeNth u.1 I) u.2)‖ *
                (C u * (1 + ‖z‖ ^ p u))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hbound u z)
                  (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖A b (I u.1)‖ *
              (‖A a ((Fin.removeNth u.1 I) u.2)‖ *
                (C u * (2 * (1 + ‖z‖ ^ pTotal)))) := by
              apply mul_le_mul_of_nonneg_left
              apply mul_le_mul_of_nonneg_left
              exact mul_le_mul_of_nonneg_left hu hCu
              exact norm_nonneg _
              exact norm_nonneg _
        _ = (2 * ‖A b (I u.1)‖ * ‖A a ((Fin.removeNth u.1 I) u.2)‖ * C u) *
              (1 + ‖z‖ ^ pTotal) := by ring
    calc
      ‖∑ p₀ : Fin (k + 2), A b (I p₀) *
          (∑ q : Fin (k + 1), A a ((Fin.removeNth p₀ I) q) *
            hermiteTensorEntry (embed A z)
              (Fin.removeNth q (Fin.removeNth p₀ I)))‖ ≤
          ∑ p₀ : Fin (k + 2),
            ‖A b (I p₀) *
              (∑ q : Fin (k + 1), A a ((Fin.removeNth p₀ I) q) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth q (Fin.removeNth p₀ I)))‖ := by
              simpa using
                (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 2))))
                  (f := fun p₀ : Fin (k + 2) =>
                    A b (I p₀) *
                      (∑ q : Fin (k + 1), A a ((Fin.removeNth p₀ I) q) *
                        hermiteTensorEntry (embed A z)
                          (Fin.removeNth q (Fin.removeNth p₀ I)))))
      _ = ∑ p₀ : Fin (k + 2), ‖A b (I p₀)‖ *
          ‖∑ q : Fin (k + 1), A a ((Fin.removeNth p₀ I) q) *
            hermiteTensorEntry (embed A z)
              (Fin.removeNth q (Fin.removeNth p₀ I))‖ := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            simp [norm_mul]
      _ ≤ ∑ p₀ : Fin (k + 2), ‖A b (I p₀)‖ *
          (∑ q : Fin (k + 1), ‖A a ((Fin.removeNth p₀ I) q)‖ *
            ‖hermiteTensorEntry (embed A z)
              (Fin.removeNth q (Fin.removeNth p₀ I))‖) := by
            apply Finset.sum_le_sum
            intro p₀ hp₀
            apply mul_le_mul_of_nonneg_left
            simpa using
              (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 1))))
                (f := fun q : Fin (k + 1) =>
                  A a ((Fin.removeNth p₀ I) q) *
                    hermiteTensorEntry (embed A z)
                      (Fin.removeNth q (Fin.removeNth p₀ I))))
            exact norm_nonneg _
      _ ≤ ∑ p₀ : Fin (k + 2), ∑ q : Fin (k + 1),
          (2 * ‖A b (I p₀)‖ * ‖A a ((Fin.removeNth p₀ I) q)‖ * C (p₀, q)) *
            (1 + ‖z‖ ^ pTotal) := by
            apply Finset.sum_le_sum
            intro p₀ hp₀
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro q hq
            exact hterm (p₀, q)
      _ = D a * (1 + ‖z‖ ^ pTotal) := by
            dsimp [D]
            rw [Fintype.sum_prod_type]
            simp [Finset.sum_mul]
  have hcont : ContDiff ℝ 2
      (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) :=
    contDiff_hermiteTensorEntry_restrict A I
  have hgrad_cont : ContDiff ℝ 1
      (fun z : Fin m → ℝ =>
        gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z b) := by
    have heq :
        (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z b) =
          (fun z =>
            (fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z)
              (Pi.single b (1 : ℝ))) := by
      funext z
      exact gradient'_eq_fderiv_single _ hcont z b
    rw [heq]
    exact (hcont.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hfd (z : Fin m → ℝ) :
      ‖fderiv ℝ
          (fun x : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b) z‖ ≤
        Dsum * (1 + ‖z‖ ^ pTotal) := by
    calc
      ‖fderiv ℝ
          (fun x : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b) z‖ ≤
          ∑ a : Fin m, ‖gradient'
            (fun x : Fin m → ℝ =>
              gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b) z a‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun x : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b)
          hgrad_cont z
      _ ≤ ∑ a : Fin m, D a * (1 + ‖z‖ ^ pTotal) := by
        exact Finset.sum_le_sum (fun a _ => hgrad a z)
      _ = Dsum * (1 + ‖z‖ ^ pTotal) := by
        simp [Dsum, Finset.sum_mul]
  refine ⟨Dsum + 1, pTotal, by linarith, ?_⟩
  intro y
  calc
    ‖fderiv ℝ
        (fun x : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) x b) y‖ ≤
        Dsum * (1 + ‖y‖ ^ pTotal) := hfd y
    _ ≤ (Dsum + 1) * (1 + ‖y‖ ^ pTotal) := by
      have hfactor : 0 ≤ 1 + ‖y‖ ^ pTotal := by positivity
      nlinarith

/-- Polynomial growth of a restricted degree-two Hermite tensor entry. -/
lemma hermiteTensorEntry_two_polynomial_growth {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin 2 → Fin n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) I‖ ≤ C * (1 + ‖y‖ ^ (2 : ℝ)) := by
  obtain ⟨C0, hC0, h0⟩ := embed_coord_polynomial_growth A (I 0)
  obtain ⟨C1, hC1, h1⟩ := embed_coord_polynomial_growth A (I 1)
  let cprod : ℝ := C0 * C1
  refine ⟨2 * (cprod + 1), by positivity, ?_⟩
  intro y
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hprod :
      ‖(embed A y) (I 0) * (embed A y) (I 1)‖ ≤
        cprod * (1 + ‖y‖) ^ (2 : ℕ) := by
    calc
      ‖(embed A y) (I 0) * (embed A y) (I 1)‖ =
          ‖(embed A y) (I 0)‖ * ‖(embed A y) (I 1)‖ := by
            simp [norm_mul]
      _ ≤ (C0 * (1 + ‖y‖)) * (C1 * (1 + ‖y‖)) := by
            exact mul_le_mul (h0 y) (h1 y) (norm_nonneg _) (by positivity)
      _ = cprod * (1 + ‖y‖) ^ (2 : ℕ) := by
            dsimp [cprod]
            ring
  have hconst :
      ‖if I 0 = I 1 then (1 : ℝ) else 0‖ ≤ 1 := by
    by_cases h : I 0 = I 1 <;> simp [h]
  have hpow : (1 + ‖y‖) ^ (2 : ℕ) ≤ 2 * (1 + ‖y‖ ^ (2 : ℕ)) := by
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hcprod : 0 ≤ cprod := by
    dsimp [cprod]
    positivity
  have hbound :
      ‖hermiteTensorEntry (embed A y) I‖ ≤
        2 * (cprod + 1) * (1 + ‖y‖ ^ (2 : ℕ)) := by
    calc
      ‖hermiteTensorEntry (embed A y) I‖ =
          ‖(embed A y) (I 0) * (embed A y) (I 1) -
            (if I 0 = I 1 then (1 : ℝ) else 0)‖ := by
              rw [hermiteTensorEntry_two]
      _ ≤ ‖(embed A y) (I 0) * (embed A y) (I 1)‖ +
          ‖if I 0 = I 1 then (1 : ℝ) else 0‖ := norm_sub_le _ _
      _ ≤ cprod * (1 + ‖y‖) ^ (2 : ℕ) + 1 := add_le_add hprod hconst
      _ ≤ cprod * (2 * (1 + ‖y‖ ^ (2 : ℕ))) + 1 := by
            gcongr
      _ ≤ 2 * (cprod + 1) * (1 + ‖y‖ ^ (2 : ℕ)) := by
            nlinarith [sq_nonneg ‖y‖, pow_nonneg hy 2]
  simpa [Real.rpow_natCast] using hbound

/-! ## Second-order Gaussian integration by parts -/

/-- Gaussian integration by parts applied to one coordinate of a first gradient. -/
lemma integral_coord_mul_gradient_eq_gradient_gradient {m : ℕ}
    (F : (Fin m → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (hF_grad_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p))
    (hF_gradient_grad_growth : ∀ b : Fin m, ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w b) z‖ ≤
          C * (1 + ‖z‖ ^ p))
    (a b : Fin m) :
    ∫ y : Fin m → ℝ, y a * gradient' F y b ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => gradient' F z b) y a
          ∂(_root_.gaussianPi m) := by
  have hgradient_diff : Differentiable ℝ
      (fun z : Fin m → ℝ => gradient' F z b) :=
    Gaussian.differentiable_gradient' F hF b
  have hgradient_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖gradient' F z b‖ ≤ C * (1 + ‖z‖ ^ p) := by
    obtain ⟨C, p, hC, hp, hbound⟩ := hF_grad_growth
    refine ⟨C, p, hC, hp, ?_⟩
    intro z
    exact le_trans
      (Gaussian.norm_gradient'_le_norm_fderiv F z
        (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt b)
      (hbound z)
  have hgradient_grad_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w b) z‖ ≤
          C * (1 + ‖z‖ ^ p) := by
    exact hF_gradient_grad_growth b
  have hIBP := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => gradient' F z b) (i := a)
    hgradient_diff hgradient_growth hgradient_grad_growth
  simpa only [_root_.gaussianPi] using hIBP

set_option maxHeartbeats 4000000 in
/-- One Gaussian integration by parts removes the degree-two Hermite factor:
`∫ H_I(Aᵀ y) H₂(y)_{ab} = ∫ y_a ∂_b (H_I(Aᵀ y))`.

The product-rule correction cancels the diagonal term `δ_ab` of the degree-two Hermite entry
with slots `a` and `b`. -/
lemma integral_hermiteTensorEntry_restrict_mul_two_pair_gaussianIBP {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 2) → Fin n)
    (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (Fin.cases a (fun _ : Fin 1 => b))
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        y a * gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y b
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ := fun z => hermiteTensorEntry (embed A z) I
  let δ : ℝ := if a = b then 1 else 0
  let J : Fin 2 → Fin m := Fin.cases a (fun _ : Fin 1 => b)
  have hJ0 : J 0 = a := by
    simp [J]
  have hJ1 : J 1 = b := by
    dsimp [J]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]
  change (∫ y : Fin m → ℝ,
      F y * hermiteTensorEntry y J
        ∂(_root_.gaussianPi m)) =
    ∫ y : Fin m → ℝ, y a * gradient' F y b ∂(_root_.gaussianPi m)
  obtain ⟨C, p, hC, hF⟩ := hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨C', p', hC', hF'⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hF_point (z : Fin m → ℝ) :
      ‖F z‖ ≤ C * (1 + ‖z‖ ^ (p : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hF z
  have hFderiv_point (z : Fin m → ℝ) :
      ‖fderiv ℝ F z‖ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hF' z
  have hF_cont : ContDiff ℝ 1 F := by
    simpa [F] using
      (contDiff_hermiteTensorEntry_restrict A I).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcoord_cont : ContDiff ℝ 1 (fun z : Fin m → ℝ => z a) := by
    fun_prop
  have hcoord_growth (z : Fin m → ℝ) :
      ‖z a‖ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
    calc
      ‖z a‖ ≤ ‖z‖ := norm_le_pi_norm z a
      _ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
        simp only [Real.rpow_one]
        nlinarith [norm_nonneg z]
  have hprod_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖F z * z a‖ ≤ Cg * (1 + ‖z‖ ^ q) := by
    refine ⟨4 * C, (p : ℝ) + 1, by positivity, by positivity, ?_⟩
    intro z
    calc
      ‖F z * z a‖ = ‖F z‖ * ‖z a‖ := norm_mul _ _
      _ ≤ (C * (1 + ‖z‖ ^ (p : ℝ))) *
          (1 * (1 + ‖z‖ ^ (1 : ℝ))) := by
        exact mul_le_mul (hF_point z) (hcoord_growth z)
          (norm_nonneg _) (by positivity)
      _ = C * ((1 + ‖z‖ ^ (p : ℝ)) * (1 + ‖z‖ ^ (1 : ℝ))) := by ring
      _ ≤ C * (4 * (1 + ‖z‖ ^ ((p : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm (by positivity) (by norm_num) z)
          (le_of_lt hC)
      _ = 4 * C * (1 + ‖z‖ ^ ((p : ℝ) + 1)) := by ring
  have hcoord_grad (z : Fin m → ℝ) (i : Fin m) :
      gradient' (fun w : Fin m → ℝ => w a) z i =
        if i = a then 1 else 0 := by
    rw [Gaussian.gradient'_apply_eq_fderiv_pi_single _ _
      (hcoord_cont.differentiable_one.differentiableAt) i]
    rw [(hasFDerivAt_apply a z).fderiv]
    by_cases hia : i = a
    · subst i
      simp
    · have hai : a ≠ i := by
        intro h
        exact hia h.symm
      simp [ContinuousLinearMap.proj_apply, hia, hai]
  have hcoord_fderiv (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤ 1 := by
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
          ∑ i : Fin m, ‖gradient' (fun w : Fin m → ℝ => w a) z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => w a) hcoord_cont z
      _ = 1 := by
        simp only [hcoord_grad z, Real.norm_eq_abs, abs_ite, abs_one, abs_zero]
        exact Fintype.sum_ite_eq' (ι := Fin m) (i := a)
          (f := fun _ : Fin m => (1 : ℝ))
  have hprod_rule (z : Fin m → ℝ) :
      fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z =
        F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z +
          (z a) • fderiv ℝ F z := by
    have hfun : (fun w : Fin m → ℝ => F w * w a) =
        F * (fun w : Fin m → ℝ => w a) := by
      rfl
    rw [hfun]
    exact fderiv_mul (hF_cont.differentiable_one.differentiableAt)
      (hcoord_cont.differentiable_one.differentiableAt)
  have hprod_fderiv_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z‖ ≤
          Cg * (1 + ‖z‖ ^ q) := by
    have hq : 0 ≤ (p' : ℝ) + 1 := by positivity
    let q : ℝ := max (p : ℝ) ((p' : ℝ) + 1)
    refine ⟨16 * (C + C'), q, by positivity, ?_, ?_⟩
    · dsimp [q]
      exact le_trans (by positivity) (le_max_left _ _)
    intro z
    have hterm1 :
        ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
          C * (1 + ‖z‖ ^ (p : ℝ)) := by
      calc
        ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ ≤
            (C * (1 + ‖z‖ ^ (p : ℝ))) * 1 := by
          exact mul_le_mul (hF_point z) (hcoord_fderiv z)
            (norm_nonneg _) (by positivity)
        _ = C * (1 + ‖z‖ ^ (p : ℝ)) := by ring
    have hterm2 :
        ‖z a‖ * ‖fderiv ℝ F z‖ ≤
          4 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 1)) := by
      calc
        ‖z a‖ * ‖fderiv ℝ F z‖ ≤
            (1 * (1 + ‖z‖ ^ (1 : ℝ))) *
              (C' * (1 + ‖z‖ ^ (p' : ℝ))) := by
          exact mul_le_mul (hcoord_growth z) (hFderiv_point z)
            (norm_nonneg _) (by positivity)
        _ = C' * ((1 + ‖z‖ ^ (1 : ℝ)) *
            (1 + ‖z‖ ^ (p' : ℝ))) := by ring
        _ ≤ C' * (4 * (1 + ‖z‖ ^ ((1 : ℝ) + (p' : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left
            (Gaussian.polyGrowthProductExponentSumBoundNorm (by norm_num) (by positivity) z)
            (le_of_lt hC')
        _ = 4 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 1)) := by ring_nf
    have hsum :
        1 + ‖z‖ ^ (p : ℝ) + (1 + ‖z‖ ^ ((p' : ℝ) + 1)) ≤
          4 * (1 + ‖z‖ ^ q) := by
      dsimp [q]
      exact Gaussian.poly_sum_le_max (by positivity) hq (norm_nonneg z)
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w a) z‖ =
          ‖F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z +
            (z a) • fderiv ℝ F z‖ := by rw [hprod_rule z]
      _ ≤ ‖F z • fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ +
            ‖(z a) • fderiv ℝ F z‖ := norm_add_le _ _
      _ = ‖F z‖ * ‖fderiv ℝ (fun w : Fin m → ℝ => w a) z‖ +
            ‖z a‖ * ‖fderiv ℝ F z‖ := by simp only [norm_smul]
      _ ≤ C * (1 + ‖z‖ ^ (p : ℝ)) +
          4 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 1)) :=
        add_le_add hterm1 hterm2
      _ ≤ 4 * (C + C') *
          ((1 + ‖z‖ ^ (p : ℝ)) + (1 + ‖z‖ ^ ((p' : ℝ) + 1))) := by
        have hC0 : 0 ≤ C := le_of_lt hC
        have hC'0 : 0 ≤ C' := le_of_lt hC'
        have hX : 0 ≤ 1 + ‖z‖ ^ (p : ℝ) := by positivity
        have hY : 0 ≤ 1 + ‖z‖ ^ ((p' : ℝ) + 1) := by positivity
        nlinarith [mul_nonneg hC0 hX, mul_nonneg hC0 hY,
          mul_nonneg hC'0 hX, mul_nonneg hC'0 hY]
      _ ≤ 4 * (C + C') * (4 * (1 + ‖z‖ ^ q)) := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 16 * (C + C') * (1 + ‖z‖ ^ q) := by ring
  have hIBP := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => F z * z a) (i := b)
    ((hF_cont.mul hcoord_cont).differentiable_one)
    hprod_growth hprod_fderiv_growth
  have hIBP' :
      ∫ y : Fin m → ℝ, y b * (F y * y a) ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hIBP
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hy_mem : ∀ c : Fin m,
      MemLp (fun y : Fin m → ℝ => y c) 2 (_root_.gaussianPi m) := by
    intro c
    let v : Fin m → ℝ := fun r => if r = c then 1 else 0
    have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) 2
        (_root_.gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable v).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional v)
    have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) =
        (fun y => y c) := by
      funext y
      simp [v, Gaussian.linearFunctional]
    rw [← hfun]
    exact hmem
  have hF_h2_int :
    Integrable (fun y : Fin m → ℝ =>
        F y * hermiteTensorEntry y J)
        (_root_.gaussianPi m) := by
    change Integrable (fun y : Fin m → ℝ =>
      hermiteTensorEntry (embed A y) I *
        hermiteMulti (multIdx J) y)
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 2) I).integrable_mul
      (hermiteMulti_memLp_two_gaussianPi (n := m)
        (multIdx J))
  have hF_int : Integrable F (_root_.gaussianPi m) := by
    simpa [F] using (hpoly_mem (k + 2) I).integrable (by norm_num)
  have hpair (y : Fin m → ℝ) :
      hermiteTensorEntry y J = y a * y b - δ := by
    dsimp [δ]
    rw [hermiteTensorEntry_two, hJ0, hJ1]
  have hF_const_int :
      Integrable (fun y : Fin m → ℝ => δ * F y)
        (_root_.gaussianPi m) := hF_int.const_mul δ
  have hgradF_mul_int :
      Integrable (fun y : Fin m → ℝ => gradient' F y b * y a)
        (_root_.gaussianPi m) := by
    have hpoint :
        (fun y : Fin m → ℝ => gradient' F y b * y a) =
          (fun y : Fin m → ℝ => ∑ p : Fin (k + 2),
            A b (I p) *
              (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * y a)) := by
      funext y
      change gradient' (fun z : Fin m → ℝ =>
        hermiteTensorEntry (embed A z) I) y b * y a = _
      rw [gradient_hermiteTensorEntry_restrict (k := k + 1), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [hpoint]
    exact integrable_finsetSum _ (fun p _ =>
      (hpoly_mem (k + 1) (Fin.removeNth p I)).integrable_mul (hy_mem a) |>.const_mul _)
  have hgrad_product (z : Fin m → ℝ) :
      gradient' (fun w : Fin m → ℝ => F w * w a) z b =
        gradient' F z b * z a + δ * F z := by
    have hfun : (fun w : Fin m → ℝ => F w * w a) =
        F * (fun w : Fin m → ℝ => w a) := by
      rfl
    rw [hfun]
    have h := Gaussian.gradient'_mul F (fun w : Fin m → ℝ => w a) z
      (hF_cont.differentiable_one.differentiableAt)
      (hcoord_cont.differentiable_one.differentiableAt) b
    rw [hcoord_grad z b] at h
    by_cases hab : a = b
    · have hba : b = a := hab.symm
      have h' : gradient' (fun w : Fin m → ℝ => F w * w a) z a =
          gradient' F z a * z a + F z := by
        rw [hfun]
        simpa [hba] using h
      calc
        gradient' (fun w : Fin m → ℝ => F w * w a) z b =
            gradient' (fun w : Fin m → ℝ => F w * w a) z a := by
              rw [hba]
        _ = gradient' F z a * z a + F z := h'
        _ = F z * 1 + z a * gradient' F z b := by
              rw [hba]
              ring
        _ = gradient' F z b * z a + δ * F z := by
          dsimp [δ]
          rw [ite_eq_left hab]
          ring
    · have hba : b ≠ a := by
        intro h
        exact hab h.symm
      simpa [δ, hab, hba] using h
  have hF_pair_int :
      Integrable (fun y : Fin m → ℝ => F y * (y a * y b - δ))
        (_root_.gaussianPi m) := by
    apply hF_h2_int.congr
    filter_upwards [] with y
    rw [hpair y]
  have hF_yayb_int :
      Integrable (fun y : Fin m → ℝ => F y * y a * y b)
        (_root_.gaussianPi m) := by
    have hsum := hF_pair_int.add hF_const_int
    apply hsum.congr
    filter_upwards [] with y
    dsimp
    ring
  have hleft :
      (∫ y : Fin m → ℝ, y b * (F y * y a) ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, F y * y a * y b ∂(_root_.gaussianPi m) := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hright :
      (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, gradient' F y b * y a
            ∂(_root_.gaussianPi m)) +
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ y : Fin m → ℝ,
          (gradient' F y b * y a + δ * F y)
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact hgrad_product y
      _ = _ := by
        simpa only [Pi.add_apply] using
          (MeasureTheory.integral_add hgradF_mul_int hF_const_int)
  have hmain :
      (∫ y : Fin m → ℝ, F y * (y a * y b - δ)
        ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, gradient' F y b * y a
          ∂(_root_.gaussianPi m) := by
    calc
      _ = (∫ y : Fin m → ℝ, F y * y a * y b
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [show (fun y : Fin m → ℝ => F y * (y a * y b - δ)) =
          (fun y => F y * y a * y b - δ * F y) by
            funext y
            ring]
        exact integral_sub hF_yayb_int hF_const_int
      _ = (∫ y : Fin m → ℝ, y b * (F y * y a)
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hleft]
      _ = (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => F z * z a) y b
            ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hIBP']
      _ = ((∫ y : Fin m → ℝ, gradient' F y b * y a
              ∂(_root_.gaussianPi m)) +
            ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δ * F y ∂(_root_.gaussianPi m) := by
        rw [hright]
      _ = _ := by ring
  calc
    ∫ y : Fin m → ℝ,
        F y * hermiteTensorEntry y J
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ, F y * (y a * y b - δ)
        ∂(_root_.gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hpair y]
    _ = ∫ y : Fin m → ℝ, gradient' F y b * y a
        ∂(_root_.gaussianPi m) := hmain
    _ = ∫ y : Fin m → ℝ, y a * gradient' F y b
        ∂(_root_.gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring

set_option maxHeartbeats 4000000 in
/-- The pairing of a restricted Hermite entry with a degree-two Hermite entry after the second
Gaussian integration by parts: `∫ H_I(Aᵀ y) H₂(y)_{ab} = ∫ ∂_a ∂_b (H_I(Aᵀ y))`. -/
lemma integral_hermiteTensorEntry_restrict_mul_two_pair_gaussianIBP_second
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Fin (k + 2) → Fin n)
    (a b : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (Fin.cases a (fun _ : Fin 1 => b))
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z b) y a
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ := fun z => hermiteTensorEntry (embed A z) I
  have hF : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  have hF_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hbound z
  have hsecond_growth : ∀ j : Fin m, ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w j) z‖ ≤
          C * (1 + ‖z‖ ^ p) := by
    intro j
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_gradient_fderiv_polynomial_growth A I j
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hbound z
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (Fin.cases a (fun _ : Fin 1 => b))
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ, y a * gradient' F y b
        ∂(_root_.gaussianPi m) := by
          simpa [F] using
            (integral_hermiteTensorEntry_restrict_mul_two_pair_gaussianIBP
              (A := A) (I := I) (a := a) (b := b))
    _ = ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => gradient' F z b) y a
          ∂(_root_.gaussianPi m) := by
      exact integral_coord_mul_gradient_eq_gradient_gradient F hF hF_growth
        hsecond_growth a b

/-- The product rule for `F(z) z_b z_c` in coordinate `a`.  The two diagonal terms are kept
explicit: they cancel the corresponding corrections in `hermiteTensorEntry_three`. -/

lemma gradient_mul_two_coords {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (hF : Differentiable ℝ F) (a b c : Fin m) (y : Fin m → ℝ) :
    gradient' (fun z : Fin m → ℝ => F z * z b * z c) y a =
      gradient' F y a * y b * y c +
        (if a = b then 1 else 0) * F y * y c +
        (if a = c then 1 else 0) * F y * y b := by
  have hcoord_cont (i : Fin m) :
      ContDiff ℝ 1 (fun z : Fin m → ℝ => z i) := by
    fun_prop
  have hcoord_diff (i : Fin m) :
      Differentiable ℝ (fun z : Fin m → ℝ => z i) :=
    (hcoord_cont i).differentiable_one
  have hcoord_grad (i j : Fin m) :
      gradient' (fun z : Fin m → ℝ => z i) y j =
        if j = i then 1 else 0 := by
    rw [Gaussian.gradient'_apply_eq_fderiv_pi_single _ _
      ((hcoord_cont i).differentiable_one.differentiableAt) j]
    rw [(hasFDerivAt_apply i y).fderiv]
    by_cases hji : j = i
    · subst j
      simp
    · have hij : i ≠ j := by
        intro h
        exact hji h.symm
      simp [ContinuousLinearMap.proj_apply, hji, hij]
  have hfirst := Gaussian.gradient'_mul F
    (fun z : Fin m → ℝ => z b) y
    (hF y) ((hcoord_diff b) y) a
  have hsecond := Gaussian.gradient'_mul
    (fun z : Fin m → ℝ => F z * z b)
    (fun z : Fin m → ℝ => z c) y
    ((hF.mul (hcoord_diff b)) y) ((hcoord_diff c) y) a
  have hfirst' :
      gradient' (fun z : Fin m → ℝ => F z * z b) y a =
        gradient' F y a * y b + (if a = b then 1 else 0) * F y := by
    change gradient' (F * (fun z : Fin m → ℝ => z b)) y a = _
    rw [hfirst, hcoord_grad b a]
    ring
  change gradient' ((fun z : Fin m → ℝ => F z * z b) *
      (fun z : Fin m → ℝ => z c)) y a = _
  rw [hsecond, hfirst', hcoord_grad c a]
  by_cases hab : a = b <;> by_cases hac : a = c <;>
    by_cases hbc : b = c <;> simp [hab, hac, hbc, eq_comm] <;> ring

set_option maxHeartbeats 6000000 in
/-- The first Gaussian integration by parts for the pairing of a restricted Hermite entry with a
degree-three Hermite entry `H₃(y)_{abc}`.

With `F = H_I ∘ embed A`, integration by parts of `F · y_b · y_c` in coordinate `a` cancels the
`a = b` and `a = c` corrections of `H₃(a, b, c)`, leaving only the `b = c` correction. -/
lemma integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_first
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 3) → Fin n) (a b c : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
      (∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a *
            y b * y c ∂(_root_.gaussianPi m)) -
        (if b = c then 1 else 0) *
          ∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) I * y a ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let J : Fin 3 → Fin m :=
    Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)
  let δab : ℝ := if a = b then 1 else 0
  let δac : ℝ := if a = c then 1 else 0
  let δbc : ℝ := if b = c then 1 else 0
  have hJ0 : J 0 = a := by
    simp [J]
  have hJ1 : J 1 = b := by
    dsimp [J]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, Fin.cases_succ]
    simp
  have hJ2 : J 2 = c := by
    dsimp [J]
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, Fin.cases_succ]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, Fin.cases_succ]
  change (∫ y : Fin m → ℝ, F y * hermiteTensorEntry y J
      ∂(_root_.gaussianPi m)) = _
  have hF_cont : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  obtain ⟨C, p, hC, hFbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨C', p', hC', hFderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hF_point (z : Fin m → ℝ) :
      ‖F z‖ ≤ C * (1 + ‖z‖ ^ (p : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hFbound z
  have hFderiv_point (z : Fin m → ℝ) :
      ‖fderiv ℝ F z‖ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hFderivbound z
  have hcoord_cont (i : Fin m) :
      ContDiff ℝ 2 (fun z : Fin m → ℝ => z i) := by
    fun_prop
  have hcoord_growth (i : Fin m) (z : Fin m → ℝ) :
      ‖z i‖ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
    calc
      ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      _ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
        simp only [Real.rpow_one]
        nlinarith [norm_nonneg z]
  have hproduct_bound :
      ∀ {Q R : (Fin m → ℝ) → ℝ} {CQ q CR r : ℝ},
        0 < CQ → 0 ≤ q → 0 < CR → 0 ≤ r →
        (∀ z : Fin m → ℝ, ‖Q z‖ ≤ CQ * (1 + ‖z‖ ^ q)) →
        (∀ z : Fin m → ℝ, ‖R z‖ ≤ CR * (1 + ‖z‖ ^ r)) →
        ∀ z : Fin m → ℝ,
          ‖Q z * R z‖ ≤ 4 * CQ * CR * (1 + ‖z‖ ^ (q + r)) := by
    intro Q R CQ q CR r hCQ hq hCR hr hQ hR z
    calc
      ‖Q z * R z‖ = ‖Q z‖ * ‖R z‖ := norm_mul _ _
      _ ≤ (CQ * (1 + ‖z‖ ^ q)) * (CR * (1 + ‖z‖ ^ r)) := by
        exact mul_le_mul (hQ z) (hR z) (norm_nonneg _) (by positivity)
      _ = CQ * CR * ((1 + ‖z‖ ^ q) * (1 + ‖z‖ ^ r)) := by ring
      _ ≤ CQ * CR * (4 * (1 + ‖z‖ ^ (q + r))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm hq hr z)
          (by positivity)
      _ = 4 * CQ * CR * (1 + ‖z‖ ^ (q + r)) := by ring
  have hproduct_one {Q : (Fin m → ℝ) → ℝ} {CQ q : ℝ}
      (hCQ : 0 < CQ) (hq : 0 ≤ q)
      (hQ : ∀ z : Fin m → ℝ, ‖Q z‖ ≤ CQ * (1 + ‖z‖ ^ q))
      (i : Fin m) (z : Fin m → ℝ) :
      ‖Q z * z i‖ ≤ 4 * CQ * (1 + ‖z‖ ^ (q + 1)) := by
    have h := hproduct_bound (Q := Q) (R := fun w : Fin m → ℝ => w i)
      (CQ := CQ) (q := q) (CR := (1 : ℝ)) (r := (1 : ℝ))
      hCQ hq (by norm_num) (by norm_num) hQ (fun w => hcoord_growth i w) z
    simpa [Real.rpow_one, mul_assoc] using h
  have hproduct_two {Q : (Fin m → ℝ) → ℝ} {CQ q : ℝ}
      (hCQ : 0 < CQ) (hq : 0 ≤ q)
      (hQ : ∀ z : Fin m → ℝ, ‖Q z‖ ≤ CQ * (1 + ‖z‖ ^ q))
      (i j : Fin m) (z : Fin m → ℝ) :
      ‖Q z * z i * z j‖ ≤ 16 * CQ * (1 + ‖z‖ ^ (q + 2)) := by
    have hQi : ∀ w : Fin m → ℝ, ‖Q w * w i‖ ≤
        4 * CQ * (1 + ‖w‖ ^ (q + 1)) := by
      intro w
      exact hproduct_one hCQ hq hQ i w
    have h := hproduct_bound
      (Q := fun w : Fin m → ℝ => Q w * w i)
      (R := fun w : Fin m → ℝ => w j)
      (CQ := 4 * CQ) (q := q + 1) (CR := (1 : ℝ)) (r := (1 : ℝ))
      (by positivity) (by positivity) (by norm_num) (by norm_num) hQi
      (fun w => hcoord_growth j w) z
    convert h using 1; ring_nf
  have hG_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖F z * z b * z c‖ ≤ Cg * (1 + ‖z‖ ^ q) := by
    refine ⟨16 * C, (p : ℝ) + 2, by positivity, by positivity, ?_⟩
    exact hproduct_two hC (by positivity) hF_point b c
  have hF_grad_point (i : Fin m) (z : Fin m → ℝ) :
      ‖gradient' F z i‖ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
    exact (norm_gradient'_le_norm_fderiv F z
      ((hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) i).trans
      (hFderiv_point z)
  have hgradG_point (i : Fin m) (z : Fin m → ℝ) :
      ‖gradient' (fun w : Fin m → ℝ => F w * w b * w c) z i‖ ≤
        (32 * C' + 16 * C) *
          (1 + ‖z‖ ^ max ((p' : ℝ) + 2) ((p : ℝ) + 1)) := by
    have hmain := hproduct_two (Q := fun w => gradient' F w i)
      (CQ := C') (q := (p' : ℝ)) hC' (by positivity) (fun w => hF_grad_point i w)
      b c z
    have hcorb := hproduct_one hC (by positivity) hF_point c z
    have hcorc := hproduct_one hC (by positivity) hF_point b z
    have hmax1 : (p' : ℝ) + 2 ≤ max ((p' : ℝ) + 2) ((p : ℝ) + 1) :=
      le_max_left _ _
    have hmax2 : (p : ℝ) + 1 ≤ max ((p' : ℝ) + 2) ((p : ℝ) + 1) :=
      le_max_right _ _
    have hpow_le (r q : ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) :
        1 + ‖z‖ ^ r ≤ 2 * (1 + ‖z‖ ^ q) := by
      by_cases hz : ‖z‖ ≤ 1
      · have hpow : ‖z‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hr
        nlinarith [Real.rpow_nonneg (norm_nonneg z) q]
      · have hz' : 1 ≤ ‖z‖ := le_of_not_ge hz
        have hpow : ‖z‖ ^ r ≤ ‖z‖ ^ q :=
          Real.rpow_le_rpow_of_exponent_le hz' hrq
        nlinarith [Real.rpow_nonneg (norm_nonneg z) q]
    have hm1 := hpow_le ((p' : ℝ) + 2)
      (max ((p' : ℝ) + 2) ((p : ℝ) + 1)) (by positivity) hmax1
    have hm2 := hpow_le ((p : ℝ) + 1)
      (max ((p' : ℝ) + 2) ((p : ℝ) + 1)) (by positivity) hmax2
    have hpoint := gradient_mul_two_coords F
      (hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one
        (a := i) (b := b) (c := c) z
    rw [hpoint]
    calc
      ‖gradient' F z i * z b * z c +
          (if i = b then 1 else 0) * F z * z c +
          (if i = c then 1 else 0) * F z * z b‖ ≤
          ‖gradient' F z i * z b * z c‖ +
            ‖(if i = b then 1 else 0) * F z * z c‖ +
            ‖(if i = c then 1 else 0) * F z * z b‖ := by
              exact norm_add₃_le
      _ ≤ 16 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 2)) +
          4 * C * (1 + ‖z‖ ^ ((p : ℝ) + 1)) +
          4 * C * (1 + ‖z‖ ^ ((p : ℝ) + 1)) := by
            have hmain' := hmain
            have hcorb' :
                ‖(if i = b then 1 else 0) * F z * z c‖ ≤
                  4 * C * (1 + ‖z‖ ^ ((p : ℝ) + 1)) := by
              by_cases hib : i = b
              · simpa [hib, norm_mul] using hcorb
              · simp [hib]
                positivity
            have hcorc' :
                ‖(if i = c then 1 else 0) * F z * z b‖ ≤
                  4 * C * (1 + ‖z‖ ^ ((p : ℝ) + 1)) := by
              by_cases hic : i = c
              · simpa [hic, norm_mul] using hcorc
              · simp [hic]
                positivity
            exact add_le_add (add_le_add hmain' hcorb') hcorc'
      _ ≤ (32 * C' + 16 * C) *
          (1 + ‖z‖ ^ max ((p' : ℝ) + 2) ((p : ℝ) + 1)) := by
            have hC0 : 0 ≤ C := hC.le
            have hC'0 : 0 ≤ C' := hC'.le
            have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 16 * C')
            have h2 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 4 * C)
            nlinarith
  have hG_cont : ContDiff ℝ 2
      (fun z : Fin m → ℝ => F z * z b * z c) := by
    simpa only [Pi.mul_apply] using
      ((hF_cont.mul (hcoord_cont b)).mul (hcoord_cont c))
  have hG_fderiv_growth : ∃ Cg q : ℝ, 0 < Cg ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w b * w c) z‖ ≤
          Cg * (1 + ‖z‖ ^ q) := by
    let D : ℝ := 32 * C' + 16 * C
    let q : ℝ := max ((p' : ℝ) + 2) ((p : ℝ) + 1)
    let Dsum : ℝ := ∑ i : Fin m, D
    have hD : 0 ≤ D := by
      dsimp [D]
      positivity
    have hDsum : 0 ≤ Dsum := by
      dsimp [Dsum]
      exact Finset.sum_nonneg (fun i _ => hD)
    refine ⟨Dsum + 1, q, by linarith, by positivity, ?_⟩
    intro z
    have hsum :
        ∑ i : Fin m,
            ‖gradient' (fun w : Fin m → ℝ => F w * w b * w c) z i‖ ≤
          ∑ i : Fin m, D * (1 + ‖z‖ ^ q) := by
      exact Finset.sum_le_sum (fun i _ => by
        simpa [D, q] using hgradG_point i z)
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => F w * w b * w c) z‖ ≤
          ∑ i : Fin m,
            ‖gradient' (fun w : Fin m → ℝ => F w * w b * w c) z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => F w * w b * w c)
          (hG_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) z
      _ ≤ ∑ i : Fin m, D * (1 + ‖z‖ ^ q) := hsum
      _ = Dsum * (1 + ‖z‖ ^ q) := by
        simp [Dsum]
        ring
      _ ≤ (Dsum + 1) * (1 + ‖z‖ ^ q) := by
        have hfactor : 0 ≤ 1 + ‖z‖ ^ q := by positivity
        nlinarith
  have integrable_of_bound {g : (Fin m → ℝ) → ℝ}
      (hg : Continuous g) {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
      (hbound : ∀ z : Fin m → ℝ, ‖g z‖ ≤ K * (1 + ‖z‖ ^ r)) :
      Integrable g (_root_.gaussianPi m) := by
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable K r hr)
      hg.aestronglyMeasurable (ae_of_all _ hbound)
  have hcoord_int (i : Fin m) :
      Integrable (fun y : Fin m → ℝ => F y * y i)
        (_root_.gaussianPi m) := by
    refine integrable_of_bound
      (hF_cont.continuous.mul (hcoord_cont i).continuous)
      (K := 4 * C) (r := (p : ℝ) + 1) (by positivity) (by positivity) ?_
    exact hproduct_one hC (by positivity) hF_point i
  have hgradterm_int :
      Integrable
        (fun y : Fin m → ℝ => gradient' F y a * y b * y c)
        (_root_.gaussianPi m) := by
    refine integrable_of_bound
      (((continuous_gradient' F hF_cont a).mul (hcoord_cont b).continuous).mul
        (hcoord_cont c).continuous)
      (K := 16 * C') (r := (p' : ℝ) + 2) (by positivity) (by positivity) ?_
    exact hproduct_two (Q := fun z => gradient' F z a)
      hC' (by positivity) (fun z => hF_grad_point a z) b c
  obtain ⟨C3, p3, hC3, hp3, hH3bound⟩ :=
    hermiteTensorEntry_three_polynomial_growth (A := (1 : Matrix (Fin m) (Fin m) ℝ)) J
  have hId (y : Fin m → ℝ) :
      embed (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hH3bound' : ∀ y : Fin m → ℝ,
      ‖hermiteTensorEntry y J‖ ≤ C3 * (1 + ‖y‖ ^ p3) := by
    intro y
    simpa [hId y] using hH3bound y
  have hH3_cont : ContDiff ℝ 1
      (fun y : Fin m → ℝ => hermiteTensorEntry y J) := by
    have hIdfun :
        (fun y : Fin m → ℝ => embed (1 : Matrix (Fin m) (Fin m) ℝ) y) =
          (fun y => y) := by
      funext y
      exact hId y
    simpa [hIdfun] using contDiff_hermiteTensorEntry_three
      (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
  have hsource_int :
      Integrable (fun y : Fin m → ℝ => F y * hermiteTensorEntry y J)
        (_root_.gaussianPi m) := by
    refine integrable_of_bound
      (hF_cont.continuous.mul hH3_cont.continuous)
      (K := 4 * C * C3) (r := (p : ℝ) + p3) (by positivity) (by positivity) ?_
    exact hproduct_bound hC (by positivity) hC3 hp3 hF_point hH3bound'
  have hG_int :
      Integrable (fun y : Fin m → ℝ =>
        gradient' (fun z : Fin m → ℝ => F z * z b * z c) y a)
        (_root_.gaussianPi m) := by
    refine integrable_of_bound
      (continuous_gradient' (fun z : Fin m → ℝ => F z * z b * z c)
        hG_cont a)
      (K := 32 * C' + 16 * C)
      (r := max ((p' : ℝ) + 2) ((p : ℝ) + 1)) (by positivity) (by positivity) ?_
    exact hgradG_point a
  have htriple_int :
      Integrable (fun y : Fin m → ℝ => F y * y a * y b * y c)
        (_root_.gaussianPi m) := by
    refine integrable_of_bound
      (((hF_cont.continuous.mul (hcoord_cont a).continuous).mul
        (hcoord_cont b).continuous).mul (hcoord_cont c).continuous)
      (K := 64 * C) (r := (p : ℝ) + 3) (by positivity) (by positivity) ?_
    have htwo : ∀ z : Fin m → ℝ,
        ‖F z * z b * z c‖ ≤ 16 * C * (1 + ‖z‖ ^ ((p : ℝ) + 2)) := by
      intro z
      exact hproduct_two hC (by positivity) hF_point b c z
    have hone := hproduct_one (Q := fun z : Fin m → ℝ => F z * z b * z c)
      (CQ := 16 * C) (q := (p : ℝ) + 2) (by positivity) (by positivity) htwo a
    intro y
    calc
      ‖F y * y a * y b * y c‖ =
          ‖(F y * y b * y c) * y a‖ := by congr 1; ring
      _ ≤ 4 * (16 * C) * (1 + ‖y‖ ^ (((p : ℝ) + 2) + 1)) := hone y
      _ = 64 * C * (1 + ‖y‖ ^ ((p : ℝ) + 3)) := by ring_nf
  have hH3point (y : Fin m → ℝ) :
      hermiteTensorEntry y J =
        y a * y b * y c - δab * y c - δac * y b - δbc * y a := by
    rw [hermiteTensorEntry_three, hJ0, hJ1, hJ2]
    by_cases hab : a = b
    all_goals by_cases hac : a = c
    all_goals by_cases hbc : b = c
    all_goals simp [δab, δac, δbc, hab, hac, hbc, eq_comm]
  have hgradpoint (y : Fin m → ℝ) :
      gradient' (fun z : Fin m → ℝ => F z * z b * z c) y a =
        gradient' F y a * y b * y c + δab * F y * y c + δac * F y * y b := by
    calc
      _ = gradient' F y a * y b * y c +
          (if a = b then 1 else 0) * F y * y c +
          (if a = c then 1 else 0) * F y * y b :=
        gradient_mul_two_coords F
          (hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one
          a b c y
      _ = _ := by
        simp [δab, δac]
  have hIBP := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => F z * z b * z c) (i := a)
    (hG_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one
    hG_growth hG_fderiv_growth
  have hIBP' :
      ∫ y : Fin m → ℝ, y a * (F y * y b * y c)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => F z * z b * z c) y a
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hIBP
  have hleft :
      (∫ y : Fin m → ℝ, F y * y a * y b * y c
          ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, y a * (F y * y b * y c)
          ∂(_root_.gaussianPi m) := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hδab_int :
      Integrable (fun y : Fin m → ℝ => δab * (F y * y c))
        (_root_.gaussianPi m) := (hcoord_int c).const_mul δab
  have hδac_int :
      Integrable (fun y : Fin m → ℝ => δac * (F y * y b))
        (_root_.gaussianPi m) := (hcoord_int b).const_mul δac
  have hδbc_int :
      Integrable (fun y : Fin m → ℝ => δbc * (F y * y a))
        (_root_.gaussianPi m) := (hcoord_int a).const_mul δbc
  have hgrad_expand :
      (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => F z * z b * z c) y a
            ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, gradient' F y a * y b * y c
            ∂(_root_.gaussianPi m)) +
          δab * (∫ y : Fin m → ℝ, F y * y c
            ∂(_root_.gaussianPi m)) +
          δac * (∫ y : Fin m → ℝ, F y * y b
            ∂(_root_.gaussianPi m)) := by
    calc
      _ = ∫ y : Fin m → ℝ,
          (gradient' F y a * y b * y c + δab * (F y * y c)) +
            δac * (F y * y b) ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with y
              rw [hgradpoint y]
              ring
      _ = (∫ y : Fin m → ℝ,
          gradient' F y a * y b * y c + δab * (F y * y c)
            ∂(_root_.gaussianPi m)) +
          ∫ y : Fin m → ℝ, δac * (F y * y b)
            ∂(_root_.gaussianPi m) := by
              exact MeasureTheory.integral_add
                (hgradterm_int.add hδab_int) hδac_int
      _ = _ := by
        rw [MeasureTheory.integral_add hgradterm_int hδab_int]
        rw [integral_const_mul, integral_const_mul]
  have hsource_expand :
      (∫ y : Fin m → ℝ, F y * hermiteTensorEntry y J
          ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, F y * y a * y b * y c
            ∂(_root_.gaussianPi m)) -
          δab * (∫ y : Fin m → ℝ, F y * y c
            ∂(_root_.gaussianPi m)) -
          δac * (∫ y : Fin m → ℝ, F y * y b
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by
    have hsum1 : Integrable
        (fun y : Fin m → ℝ => F y * y a * y b * y c - δab * (F y * y c))
        (_root_.gaussianPi m) := htriple_int.sub hδab_int
    have hsum2 : Integrable
        (fun y : Fin m → ℝ =>
          (F y * y a * y b * y c - δab * (F y * y c)) -
            δac * (F y * y b))
        (_root_.gaussianPi m) := hsum1.sub hδac_int
    calc
      _ = ∫ y : Fin m → ℝ,
          ((F y * y a * y b * y c - δab * (F y * y c)) -
            δac * (F y * y b)) - δbc * (F y * y a)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with y
              rw [hH3point y]
              ring
      _ = (∫ y : Fin m → ℝ,
          (F y * y a * y b * y c - δab * (F y * y c)) -
            δac * (F y * y b) ∂(_root_.gaussianPi m)) -
          ∫ y : Fin m → ℝ, δbc * (F y * y a)
            ∂(_root_.gaussianPi m) := by
              exact MeasureTheory.integral_sub hsum2 hδbc_int
      _ = _ := by
        have hsplit1 := MeasureTheory.integral_sub htriple_int hδab_int
        have hsplit2 :=
          MeasureTheory.integral_sub (htriple_int.sub hδab_int) hδac_int
        have hsplit2' :
            (∫ y : Fin m → ℝ,
              F y * y a * y b * y c - δab * (F y * y c) -
                δac * (F y * y b) ∂(_root_.gaussianPi m)) =
              (∫ y : Fin m → ℝ, F y * y a * y b * y c
                  ∂(_root_.gaussianPi m)) -
                ∫ y : Fin m → ℝ, δab * (F y * y c)
                  ∂(_root_.gaussianPi m) -
                ∫ y : Fin m → ℝ, δac * (F y * y b)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ y : Fin m → ℝ,
                F y * y a * y b * y c - δab * (F y * y c)
                  ∂(_root_.gaussianPi m)) -
                ∫ y : Fin m → ℝ, δac * (F y * y b)
                  ∂(_root_.gaussianPi m) := by
                    simpa only [Pi.sub_apply] using hsplit2
            _ = _ := by rw [hsplit1]
        rw [hsplit2']
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hmain :
      (∫ y : Fin m → ℝ, F y * hermiteTensorEntry y J
          ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, gradient' F y a * y b * y c
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by
    rw [hsource_expand, hleft, hIBP', hgrad_expand]
    ring
  simpa [F, J, δbc] using hmain

set_option maxHeartbeats 5000000 in
/-- The second Gaussian integration by parts for the pairing with `H₃(y)_{abc}`:
`∫ H_I(Aᵀ y) H₃(y)_{abc} = ∫ y_c ∂_b ∂_a (H_I(Aᵀ y))`.

After the first step, the factor `y_b` is integrated against the product of the first
derivative and `y_c`.  The resulting `δ_bc` term cancels the correction left by the first step. -/
lemma integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_second
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 3) → Fin n) (a b c : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ, y c *
        gradient' (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => hermiteTensorEntry (embed A w) I) z a) y b
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let J : Fin 3 → Fin m :=
    Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)
  let δbc : ℝ := if b = c then 1 else 0
  have hF_cont3 : ContDiff ℝ 3 F := by
    have houter : ContDiff ℝ 3
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx I) (3 : WithTop ℕ∞))
    have hembed : ContDiff ℝ 3 (embed A) := by
      refine contDiff_pi.2 ?_
      intro i
      change ContDiff ℝ 3 (fun y : Fin m → ℝ => ∑ r : Fin m, A r i * y r)
      fun_prop
    change ContDiff ℝ 3
      ((fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) ∘ embed A)
    exact houter.comp hembed
  have hF_cont2 : ContDiff ℝ 2 F :=
    hF_cont3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨C, p, hC, hFbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨C', p', hC', hFderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  obtain ⟨C2, p2, hC2, hGderivbound⟩ :=
    hermiteTensorEntry_restrict_gradient_fderiv_polynomial_growth A I a
  have hF_point (z : Fin m → ℝ) :
      ‖F z‖ ≤ C * (1 + ‖z‖ ^ (p : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hFbound z
  have hFderiv_point (z : Fin m → ℝ) :
      ‖fderiv ℝ F z‖ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hFderivbound z
  have hGderiv_point (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a) z‖ ≤
        C2 * (1 + ‖z‖ ^ (p2 : ℝ)) := by
    simpa [F, Real.rpow_natCast] using hGderivbound z
  have hG_point (z : Fin m → ℝ) :
      ‖gradient' F z a‖ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
    exact (Gaussian.norm_gradient'_le_norm_fderiv F z
      ((hF_cont2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      a).trans
      (hFderiv_point z)
  have hG_cont2 : ContDiff ℝ 2
      (fun z : Fin m → ℝ => gradient' F z a) := by
    have hFderiv_cont : ContDiff ℝ 2 (fderiv ℝ F) :=
      hF_cont3.fderiv_right
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h_eq :
        (fun z : Fin m → ℝ => gradient' F z a) =
          (fun z : Fin m → ℝ => fderiv ℝ F z (Pi.single a 1)) := by
      funext z
      exact Gaussian.gradient'_apply_eq_fderiv_pi_single' F hF_cont2 z a
    rw [h_eq]
    exact hFderiv_cont.clm_apply contDiff_const
  have hcoord_cont : ContDiff ℝ 2 (fun z : Fin m → ℝ => z c) := by
    fun_prop
  have hcoord_growth (z : Fin m → ℝ) :
      ‖z c‖ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
    calc
      ‖z c‖ ≤ ‖z‖ := norm_le_pi_norm z c
      _ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
        simp only [Real.rpow_one]
        nlinarith [norm_nonneg z]
  have hcoord_grad (z : Fin m → ℝ) (i : Fin m) :
      gradient' (fun w : Fin m → ℝ => w c) z i =
        if i = c then 1 else 0 := by
    rw [Gaussian.gradient'_apply_eq_fderiv_pi_single _ _
      ((hcoord_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) i]
    rw [(hasFDerivAt_apply c z).fderiv]
    by_cases hic : i = c
    · subst i
      simp
    · have hci : c ≠ i := by
        intro h
        exact hic h.symm
      simp [ContinuousLinearMap.proj_apply, hic, hci]
  have hcoord_fderiv (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ ≤ 1 := by
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ ≤
          ∑ i : Fin m, ‖gradient' (fun w : Fin m → ℝ => w c) z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient'
          (fun w : Fin m → ℝ => w c)
          (hcoord_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) z
      _ = 1 := by
        simp only [hcoord_grad z, Real.norm_eq_abs, abs_ite, abs_one, abs_zero]
        exact Fintype.sum_ite_eq' (ι := Fin m) (i := c)
          (f := fun _ : Fin m => (1 : ℝ))
  have hQ_cont : ContDiff ℝ 2
      (fun z : Fin m → ℝ => gradient' F z a * z c) := by
    simpa only [Pi.mul_apply] using
      (hG_cont2.mul hcoord_cont)
  have hQ_bound (z : Fin m → ℝ) :
      ‖gradient' F z a * z c‖ ≤
        4 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 1)) := by
    calc
      ‖gradient' F z a * z c‖ = ‖gradient' F z a‖ * ‖z c‖ := norm_mul _ _
      _ ≤ (C' * (1 + ‖z‖ ^ (p' : ℝ))) *
          (1 * (1 + ‖z‖ ^ (1 : ℝ))) := by
        exact mul_le_mul (hG_point z) (hcoord_growth z)
          (norm_nonneg _) (by positivity)
      _ = C' * ((1 + ‖z‖ ^ (p' : ℝ)) *
          (1 + ‖z‖ ^ (1 : ℝ))) := by ring
      _ ≤ C' * (4 * (1 + ‖z‖ ^ ((p' : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm (by positivity) (by norm_num) z)
          (le_of_lt hC')
      _ = 4 * C' * (1 + ‖z‖ ^ ((p' : ℝ) + 1)) := by ring
  have hQ_rule (z : Fin m → ℝ) :
      fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a * w c) z =
        gradient' F z a • fderiv ℝ (fun w : Fin m → ℝ => w c) z +
          (z c) • fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a) z := by
    have hfun :
        (fun w : Fin m → ℝ => gradient' F w a * w c) =
          (fun w : Fin m → ℝ => gradient' F w a) *
            (fun w : Fin m → ℝ => w c) := by
      rfl
    rw [hfun]
    exact fderiv_mul
      ((hG_cont2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      ((hcoord_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
  have hQ_fderiv_bound (z : Fin m → ℝ) :
      ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a * w c) z‖ ≤
        16 * (C' + C2) *
          (1 + ‖z‖ ^ max (p' : ℝ) ((p2 : ℝ) + 1)) := by
    have hterm1 :
        ‖gradient' F z a‖ *
            ‖fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ ≤
          C' * (1 + ‖z‖ ^ (p' : ℝ)) := by
      calc
        ‖gradient' F z a‖ *
            ‖fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ ≤
            (C' * (1 + ‖z‖ ^ (p' : ℝ))) * 1 := by
          exact mul_le_mul (hG_point z) (hcoord_fderiv z)
            (norm_nonneg _) (by positivity)
        _ = C' * (1 + ‖z‖ ^ (p' : ℝ)) := by ring
    have hterm2 :
        ‖z c‖ *
            ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a) z‖ ≤
          4 * C2 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) := by
      calc
        ‖z c‖ *
            ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a) z‖ ≤
            (1 * (1 + ‖z‖ ^ (1 : ℝ))) *
              (C2 * (1 + ‖z‖ ^ (p2 : ℝ))) := by
          exact mul_le_mul (hcoord_growth z) (hGderiv_point z)
            (norm_nonneg _) (by positivity)
        _ = C2 * ((1 + ‖z‖ ^ (1 : ℝ)) *
            (1 + ‖z‖ ^ (p2 : ℝ))) := by ring
        _ ≤ C2 * (4 * (1 + ‖z‖ ^ ((1 : ℝ) + (p2 : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left
            (Gaussian.polyGrowthProductExponentSumBoundNorm (by norm_num) (by positivity) z)
            (le_of_lt hC2)
        _ = 4 * C2 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) := by ring_nf
    have hsum :
        1 + ‖z‖ ^ (p' : ℝ) +
            (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) ≤
          4 * (1 + ‖z‖ ^ max (p' : ℝ) ((p2 : ℝ) + 1)) := by
      exact Gaussian.poly_sum_le_max (by positivity) (by positivity) (norm_nonneg z)
    calc
      ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a * w c) z‖ =
          ‖gradient' F z a • fderiv ℝ (fun w : Fin m → ℝ => w c) z +
            (z c) • fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a) z‖ := by
        rw [hQ_rule z]
      _ ≤ ‖gradient' F z a •
            fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ +
          ‖(z c) • fderiv ℝ
            (fun w : Fin m → ℝ => gradient' F w a) z‖ := norm_add_le _ _
      _ = ‖gradient' F z a‖ *
            ‖fderiv ℝ (fun w : Fin m → ℝ => w c) z‖ +
          ‖z c‖ * ‖fderiv ℝ
            (fun w : Fin m → ℝ => gradient' F w a) z‖ := by
        simp only [norm_smul]
      _ ≤ C' * (1 + ‖z‖ ^ (p' : ℝ)) +
          4 * C2 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) :=
        add_le_add hterm1 hterm2
      _ ≤ 4 * (C' + C2) *
          ((1 + ‖z‖ ^ (p' : ℝ)) +
            (1 + ‖z‖ ^ ((p2 : ℝ) + 1))) := by
        have hC0 : 0 ≤ C' := le_of_lt hC'
        have hC20 : 0 ≤ C2 := le_of_lt hC2
        have hX : 0 ≤ 1 + ‖z‖ ^ (p' : ℝ) := by positivity
        have hY : 0 ≤ 1 + ‖z‖ ^ ((p2 : ℝ) + 1) := by positivity
        nlinarith [mul_nonneg hC0 hX, mul_nonneg hC0 hY,
          mul_nonneg hC20 hX, mul_nonneg hC20 hY]
      _ ≤ 4 * (C' + C2) *
          (4 * (1 + ‖z‖ ^ max (p' : ℝ) ((p2 : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 16 * (C' + C2) *
          (1 + ‖z‖ ^ max (p' : ℝ) ((p2 : ℝ) + 1)) := by ring
  have hQ_growth : ∃ Cq q : ℝ, 0 < Cq ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖gradient' F z a * z c‖ ≤ Cq * (1 + ‖z‖ ^ q) := by
    exact ⟨4 * C', (p' : ℝ) + 1, by positivity, by positivity, hQ_bound⟩
  have hQ_fderiv_growth : ∃ Cq q : ℝ, 0 < Cq ∧ 0 ≤ q ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' F w a * w c) z‖ ≤
          Cq * (1 + ‖z‖ ^ q) := by
    exact ⟨16 * (C' + C2), max (p' : ℝ) ((p2 : ℝ) + 1),
      by positivity, by positivity, hQ_fderiv_bound⟩
  have integrable_of_bound {g : (Fin m → ℝ) → ℝ}
      (hg : Continuous g) {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
      (hbound : ∀ z : Fin m → ℝ, ‖g z‖ ≤ K * (1 + ‖z‖ ^ r)) :
      Integrable g (_root_.gaussianPi m) := by
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable K r hr)
      hg.aestronglyMeasurable (ae_of_all _ hbound)
  have hG_int :
      Integrable (fun y : Fin m → ℝ => gradient' F y a)
        (_root_.gaussianPi m) := by
    exact integrable_of_bound
      (Gaussian.continuous_gradient' F hF_cont2 a)
      (K := C') (r := (p' : ℝ)) hC' (by positivity) hG_point
  have hGcoord_int :
      Integrable (fun y : Fin m → ℝ => gradient' F y a * y c)
        (_root_.gaussianPi m) := by
    exact integrable_of_bound hQ_cont.continuous
      (K := 4 * C') (r := (p' : ℝ) + 1) (by positivity) (by positivity) hQ_bound
  have hgradG_point (z : Fin m → ℝ) (i : Fin m) :
      ‖gradient' (fun w : Fin m → ℝ => gradient' F w a) z i‖ ≤
        C2 * (1 + ‖z‖ ^ (p2 : ℝ)) := by
    exact (Gaussian.norm_gradient'_le_norm_fderiv
      (fun w : Fin m → ℝ => gradient' F w a) z
      ((hG_cont2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      i).trans
      (hGderiv_point z)
  have hgradGcoord_bound (z : Fin m → ℝ) :
      ‖gradient' (fun w : Fin m → ℝ => gradient' F w a) z b * z c‖ ≤
        4 * C2 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) := by
    calc
      ‖gradient' (fun w : Fin m → ℝ => gradient' F w a) z b * z c‖ =
          ‖gradient' (fun w : Fin m → ℝ => gradient' F w a) z b‖ * ‖z c‖ :=
        norm_mul _ _
      _ ≤ (C2 * (1 + ‖z‖ ^ (p2 : ℝ))) *
          (1 * (1 + ‖z‖ ^ (1 : ℝ))) := by
        exact mul_le_mul (hgradG_point z b) (hcoord_growth z)
          (norm_nonneg _) (by positivity)
      _ = C2 * ((1 + ‖z‖ ^ (p2 : ℝ)) *
          (1 + ‖z‖ ^ (1 : ℝ))) := by ring
      _ ≤ C2 * (4 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm (by positivity) (by norm_num) z)
          (le_of_lt hC2)
      _ = 4 * C2 * (1 + ‖z‖ ^ ((p2 : ℝ) + 1)) := by ring
  have hgradGcoord_int :
      Integrable
        (fun y : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ => gradient' F w a) y b * y c)
        (_root_.gaussianPi m) := by
    exact integrable_of_bound
      ((Gaussian.continuous_gradient'
        (fun w : Fin m → ℝ => gradient' F w a) hG_cont2 b).mul
        hcoord_cont.continuous)
      (K := 4 * C2) (r := (p2 : ℝ) + 1) (by positivity) (by positivity)
      hgradGcoord_bound
  have hdelta_int :
      Integrable (fun y : Fin m → ℝ => δbc * gradient' F y a)
        (_root_.gaussianPi m) := hG_int.const_mul δbc
  have hcoord_grad_product (y : Fin m → ℝ) :
      gradient' (fun z : Fin m → ℝ => gradient' F z a * z c) y b =
        gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c +
          δbc * gradient' F y a := by
    have hfun :
        (fun z : Fin m → ℝ => gradient' F z a * z c) =
          (fun z : Fin m → ℝ => gradient' F z a) *
            (fun z : Fin m → ℝ => z c) := by
      rfl
    rw [hfun]
    have h := Gaussian.gradient'_mul
      (fun z : Fin m → ℝ => gradient' F z a)
      (fun z : Fin m → ℝ => z c) y
      ((hG_cont2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      ((hcoord_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) b
    rw [hcoord_grad y b] at h
    simpa [δbc, mul_comm, mul_left_comm, mul_assoc] using h
  have hQ_expand :
      (∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ => gradient' F z a * z c) y b
          ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c
            ∂(_root_.gaussianPi m)) +
          δbc * (∫ y : Fin m → ℝ, gradient' F y a
            ∂(_root_.gaussianPi m)) := by
    calc
      _ = ∫ y : Fin m → ℝ,
          (gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c +
            δbc * gradient' F y a) ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact hcoord_grad_product y
      _ = (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c
            ∂(_root_.gaussianPi m)) +
          ∫ y : Fin m → ℝ, δbc * gradient' F y a
            ∂(_root_.gaussianPi m) := by
        exact MeasureTheory.integral_add hgradGcoord_int hdelta_int
      _ = _ := by rw [integral_const_mul]
  have hfirst_coord :
      (∫ y : Fin m → ℝ, F y * y a ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, gradient' F y a ∂(_root_.gaussianPi m) := by
    simpa [F] using
      (integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP
        (A := A) (I := I) (a := a))
  have hfirst_h3 :
      (∫ y : Fin m → ℝ, F y * hermiteTensorEntry y J
        ∂(_root_.gaussianPi m)) =
        (∫ y : Fin m → ℝ, gradient' F y a * y b * y c
          ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by
    simpa [F, J, δbc] using
      (integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_first
        (A := A) (I := I) (a := a) (b := b) (c := c))
  have hcomm :
      (∫ y : Fin m → ℝ, gradient' F y a * y b * y c
        ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, y b * (gradient' F y a * y c)
          ∂(_root_.gaussianPi m) := by
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hIBP := Gaussian.gaussianIBP_poly
    (g := fun z : Fin m → ℝ => gradient' F z a * z c) (i := b)
    (hQ_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one
    hQ_growth hQ_fderiv_growth
  have hIBP' :
      ∫ y : Fin m → ℝ, y b * (gradient' F y a * y c)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a * z c) y b
            ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hIBP
  have hmain :
      (∫ y : Fin m → ℝ, F y * hermiteTensorEntry y J
        ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, y c *
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b
            ∂(_root_.gaussianPi m) := by
    calc
      _ = (∫ y : Fin m → ℝ, gradient' F y a * y b * y c
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := hfirst_h3
      _ = (∫ y : Fin m → ℝ, y b * (gradient' F y a * y c)
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by rw [hcomm]
      _ = (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a * z c) y b
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by rw [hIBP']
      _ = (∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c
            ∂(_root_.gaussianPi m)) +
          δbc * (∫ y : Fin m → ℝ, gradient' F y a
            ∂(_root_.gaussianPi m)) -
          δbc * (∫ y : Fin m → ℝ, F y * y a
            ∂(_root_.gaussianPi m)) := by rw [hQ_expand]
      _ = ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b * y c
            ∂(_root_.gaussianPi m) := by
        rw [hfirst_coord]
        ring
      _ = ∫ y : Fin m → ℝ, y c *
          gradient' (fun z : Fin m → ℝ => gradient' F z a) y b
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
  simpa [F, J] using hmain

set_option maxHeartbeats 5000000 in
/-- Polynomial growth of the fderivative of a twice-contracted restricted Hermite entry. -/
lemma hermiteTensorEntry_restrict_gradient_gradient_fderiv_polynomial_growth
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 3) → Fin n) (a b : Fin m) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ y : Fin m → ℝ,
        ‖fderiv ℝ
            (fun z : Fin m → ℝ =>
              gradient' (fun w : Fin m → ℝ =>
                gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a)
                z b) y‖ ≤
          C * (1 + ‖y‖ ^ p) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => gradient' F z a
  let H : (Fin m → ℝ) → ℝ :=
    fun z => gradient' G z b
  have hF_cont3 : ContDiff ℝ 3 F := by
    have houter : ContDiff ℝ 3
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx I) (3 : WithTop ℕ∞))
    have hembed : ContDiff ℝ 3 (embed A) := by
      refine contDiff_pi.2 ?_
      intro i
      change ContDiff ℝ 3 (fun y : Fin m → ℝ => ∑ r : Fin m, A r i * y r)
      fun_prop
    change ContDiff ℝ 3
      ((fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) ∘ embed A)
    exact houter.comp hembed
  have hF_cont2 : ContDiff ℝ 2 F :=
    hF_cont3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hG_cont2 : ContDiff ℝ 2 G := by
    have hFderiv_cont : ContDiff ℝ 2 (fderiv ℝ F) :=
      hF_cont3.fderiv_right
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h_eq :
        (fun z : Fin m → ℝ => G z) =
          (fun z : Fin m → ℝ => fderiv ℝ F z (Pi.single a 1)) := by
      funext z
      simpa [G] using Gaussian.gradient'_apply_eq_fderiv_pi_single' F hF_cont2 z a
    change ContDiff ℝ 2 (fun z : Fin m → ℝ => G z)
    rw [h_eq]
    exact hFderiv_cont.clm_apply contDiff_const
  have hH_cont1 : ContDiff ℝ 1 H := by
    have hGderiv_cont : ContDiff ℝ 1 (fderiv ℝ G) :=
      hG_cont2.fderiv_right (m := 1) le_rfl
    have h_eq :
        (fun z : Fin m → ℝ => H z) =
          (fun z : Fin m → ℝ => fderiv ℝ G z (Pi.single b 1)) := by
      funext z
      simpa [H] using Gaussian.gradient'_apply_eq_fderiv_pi_single' G hG_cont2 z b
    change ContDiff ℝ 1 (fun z : Fin m → ℝ => H z)
    rw [h_eq]
    exact hGderiv_cont.clm_apply contDiff_const
  choose C p hC hbound using
    fun u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1)) =>
      hermiteTensorEntry_restrict_polynomial_growth A
        (Fin.removeNth u.2.2 (Fin.removeNth u.2.1 (Fin.removeNth u.1 I)))
  let pTotal : ℕ :=
    ∑ u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1)), p u
  let D : Fin m → ℝ := fun i =>
    ∑ u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1)),
      2 * ‖A a (I u.1)‖ *
        ‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
        ‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ * C u
  let Dsum : ℝ := ∑ i : Fin m, D i
  have hpTotal
      (u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1))) : p u ≤ pTotal := by
    change p u ≤ ∑ v : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1)), p v
    exact Finset.single_le_sum (fun v _ => Nat.zero_le (p v)) (Finset.mem_univ u)
  have pow_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∀ N : ℕ, x ^ N ≤ y ^ N := by
    intro x y hx hxy N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hxy hx
          (pow_nonneg (le_trans hx hxy) N)
  have pow_exp_mono : ∀ {x : ℝ}, 1 ≤ x → ∀ r s : ℕ, r ≤ s → x ^ r ≤ x ^ s := by
    intro x hx r s hrs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [pow_add]
    have hpowt : 1 ≤ x ^ t := by
      simpa using (pow_mono (x := (1 : ℝ)) (y := x) (by norm_num) hx t)
    have hpowr : 0 ≤ x ^ r := pow_nonneg (by linarith) r
    nlinarith
  have hpow_bound (r : ℝ) (hr : 0 ≤ r)
      (u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1))) :
      1 + r ^ p u ≤ 2 * (1 + r ^ pTotal) := by
    by_cases hr1 : r ≤ 1
    · have hpow : r ^ p u ≤ 1 := by
        simpa using (pow_mono (x := r) (y := (1 : ℝ)) hr (by linarith) (p u))
      nlinarith [pow_nonneg hr pTotal]
    · have hr1' : 1 ≤ r := le_of_not_ge hr1
      have hpow : r ^ p u ≤ r ^ pTotal :=
        pow_exp_mono hr1' _ _ (hpTotal u)
      nlinarith [pow_nonneg hr pTotal]
  have hD_nonneg (i : Fin m) : 0 ≤ D i := by
    dsimp [D]
    apply Finset.sum_nonneg
    intro u hu
    have hCu : 0 ≤ C u := (hC u).le
    positivity
  have hDsum_nonneg : 0 ≤ Dsum := by
    dsimp [Dsum]
    exact Finset.sum_nonneg (fun i _ => hD_nonneg i)
  have hformula (i : Fin m) (z : Fin m → ℝ) :
      gradient' H z i =
        ∑ p₀ : Fin (k + 3), A a (I p₀) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p₀ I) q) *
            (∑ r : Fin (k + 1),
              A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I))))) := by
    dsimp [H, G, F]
    exact gradient_gradient_gradient_hermiteTensorEntry_restrict A I a b i z
  have hgrad (i : Fin m) (z : Fin m → ℝ) :
      ‖gradient' H z i‖ ≤ D i * (1 + ‖z‖ ^ pTotal) := by
    rw [hformula i z]
    have hterm (u : Fin (k + 3) × (Fin (k + 2) × Fin (k + 1))) :
        ‖A a (I u.1)‖ *
            (‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
              (‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ *
                ‖hermiteTensorEntry (embed A z)
                  (Fin.removeNth u.2.2
                    (Fin.removeNth u.2.1 (Fin.removeNth u.1 I)))‖)) ≤
          (2 * ‖A a (I u.1)‖ *
            ‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
            ‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ * C u) *
            (1 + ‖z‖ ^ pTotal) := by
      have hu := hpow_bound ‖z‖ (norm_nonneg z) u
      have hCu : 0 ≤ C u := (hC u).le
      calc
        ‖A a (I u.1)‖ *
              (‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
                (‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ *
                  ‖hermiteTensorEntry (embed A z)
                    (Fin.removeNth u.2.2
                      (Fin.removeNth u.2.1 (Fin.removeNth u.1 I)))‖)) ≤
            ‖A a (I u.1)‖ *
              (‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
                (‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ *
                  (C u * (1 + ‖z‖ ^ p u)))) := by
            apply mul_le_mul_of_nonneg_left
            apply mul_le_mul_of_nonneg_left
            apply mul_le_mul_of_nonneg_left
            · exact hbound u z
            · positivity
            · positivity
            · positivity
        _ ≤ ‖A a (I u.1)‖ *
              (‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
                (‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ *
                  (C u * (2 * (1 + ‖z‖ ^ pTotal))))) := by
            apply mul_le_mul_of_nonneg_left
            apply mul_le_mul_of_nonneg_left
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hu hCu
            · positivity
            · positivity
            · positivity
        _ = (2 * ‖A a (I u.1)‖ *
            ‖A b ((Fin.removeNth u.1 I) u.2.1)‖ *
            ‖A i ((Fin.removeNth u.2.1 (Fin.removeNth u.1 I)) u.2.2)‖ * C u) *
              (1 + ‖z‖ ^ pTotal) := by ring
    calc
      ‖∑ p₀ : Fin (k + 3), A a (I p₀) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p₀ I) q) *
            (∑ r : Fin (k + 1),
              A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))))‖ ≤
          ∑ p₀ : Fin (k + 3),
            ‖A a (I p₀) *
              (∑ q : Fin (k + 2), A b ((Fin.removeNth p₀ I) q) *
                (∑ r : Fin (k + 1),
                  A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                    hermiteTensorEntry (embed A z)
                      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))))‖ := by
            simpa using
              (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 3))))
                (f := fun p₀ : Fin (k + 3) =>
                  A a (I p₀) *
                    (∑ q : Fin (k + 2), A b ((Fin.removeNth p₀ I) q) *
                      (∑ r : Fin (k + 1),
                        A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                          hermiteTensorEntry (embed A z)
                            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))))))
      _ = ∑ p₀ : Fin (k + 3), ‖A a (I p₀)‖ *
          ‖∑ q : Fin (k + 2), A b ((Fin.removeNth p₀ I) q) *
            (∑ r : Fin (k + 1),
              A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I))))‖ := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            simp [norm_mul]
      _ ≤ ∑ p₀ : Fin (k + 3), ‖A a (I p₀)‖ *
          (∑ q : Fin (k + 2), ‖A b ((Fin.removeNth p₀ I) q)‖ *
            ‖∑ r : Fin (k + 1),
              A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                hermiteTensorEntry (embed A z)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))‖) := by
            apply Finset.sum_le_sum
            intro p₀ hp₀
            apply mul_le_mul_of_nonneg_left
            · simpa using
                (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 2))))
                  (f := fun q : Fin (k + 2) =>
                    A b ((Fin.removeNth p₀ I) q) *
                      (∑ r : Fin (k + 1),
                        A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                          hermiteTensorEntry (embed A z)
                            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I))))))
            · exact norm_nonneg (A a (I p₀))
      _ ≤ ∑ p₀ : Fin (k + 3), ∑ q : Fin (k + 2),
          ‖A a (I p₀)‖ *
            (‖A b ((Fin.removeNth p₀ I) q)‖ *
              ∑ r : Fin (k + 1),
                ‖A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r)‖ *
                  ‖hermiteTensorEntry (embed A z)
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))‖) := by
            apply Finset.sum_le_sum
            intro p₀ hp₀
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro q hq
            apply mul_le_mul_of_nonneg_left
            · apply mul_le_mul_of_nonneg_left
              · simpa using
                  (norm_sum_le (s := (Finset.univ : Finset (Fin (k + 1))))
                    (f := fun r : Fin (k + 1) =>
                      A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r) *
                        hermiteTensorEntry (embed A z)
                          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))))
              · exact norm_nonneg _
            · exact norm_nonneg _
      _ ≤ ∑ p₀ : Fin (k + 3), ∑ q : Fin (k + 2), ∑ r : Fin (k + 1),
          (2 * ‖A a (I p₀)‖ *
            ‖A b ((Fin.removeNth p₀ I) q)‖ *
            ‖A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r)‖ *
              C (p₀, (q, r))) * (1 + ‖z‖ ^ pTotal) := by
            apply Finset.sum_le_sum
            intro p₀ hp₀
            apply Finset.sum_le_sum
            intro q hq
            calc
              ‖A a (I p₀)‖ *
                    (‖A b ((Fin.removeNth p₀ I) q)‖ *
                      ∑ r : Fin (k + 1),
                        ‖A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r)‖ *
                          ‖hermiteTensorEntry (embed A z)
                            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))‖) =
                  ∑ r : Fin (k + 1),
                    ‖A a (I p₀)‖ *
                      (‖A b ((Fin.removeNth p₀ I) q)‖ *
                        (‖A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r)‖ *
                          ‖hermiteTensorEntry (embed A z)
                            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p₀ I)))‖)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ ∑ r : Fin (k + 1),
                  (2 * ‖A a (I p₀)‖ *
                    ‖A b ((Fin.removeNth p₀ I) q)‖ *
                    ‖A i ((Fin.removeNth q (Fin.removeNth p₀ I)) r)‖ *
                      C (p₀, (q, r))) * (1 + ‖z‖ ^ pTotal) := by
                apply Finset.sum_le_sum
                intro r hr
                simpa [mul_assoc] using hterm (p₀, (q, r))
      _ = D i * (1 + ‖z‖ ^ pTotal) := by
            simp [D, Fintype.sum_prod_type, Finset.sum_mul]
  have hfd (z : Fin m → ℝ) :
      ‖fderiv ℝ H z‖ ≤ Dsum * (1 + ‖z‖ ^ pTotal) := by
    calc
      ‖fderiv ℝ H z‖ ≤ ∑ i : Fin m, ‖gradient' H z i‖ :=
        Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient' H hH_cont1 z
      _ ≤ ∑ i : Fin m, D i * (1 + ‖z‖ ^ pTotal) := by
        exact Finset.sum_le_sum (fun i _ => hgrad i z)
      _ = Dsum * (1 + ‖z‖ ^ pTotal) := by
        simp [Dsum, Finset.sum_mul]
  refine ⟨Dsum + 1, pTotal, by linarith, ?_⟩
  intro y
  calc
    ‖fderiv ℝ H y‖ ≤ Dsum * (1 + ‖y‖ ^ pTotal) := hfd y
    _ ≤ (Dsum + 1) * (1 + ‖y‖ ^ pTotal) := by
      have hfactor : 0 ≤ 1 + ‖y‖ ^ pTotal := by positivity
      nlinarith

set_option maxHeartbeats 5000000 in
/-- The third Gaussian integration by parts for the pairing with `H₃(y)_{abc}`:
`∫ H_I(Aᵀ y) H₃(y)_{abc} = ∫ ∂_c ∂_b ∂_a (H_I(Aᵀ y))`. -/
lemma integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_third
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 3) → Fin n) (a b c : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ =>
            gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a)
            z b) y c
          ∂(_root_.gaussianPi m) := by
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => gradient' F z a
  let H : (Fin m → ℝ) → ℝ :=
    fun z => gradient' G z b
  have hF_cont3 : ContDiff ℝ 3 F := by
    have houter : ContDiff ℝ 3
        (fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) := by
      simpa using
        (contDiff_hermiteMulti (n := n) (multIdx I) (3 : WithTop ℕ∞))
    have hembed : ContDiff ℝ 3 (embed A) := by
      refine contDiff_pi.2 ?_
      intro i
      change ContDiff ℝ 3 (fun y : Fin m → ℝ => ∑ r : Fin m, A r i * y r)
      fun_prop
    change ContDiff ℝ 3
      ((fun x : Fin n → ℝ => hermiteMulti (n := n) (multIdx I) x) ∘ embed A)
    exact houter.comp hembed
  have hF_cont2 : ContDiff ℝ 2 F :=
    hF_cont3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hG_cont2 : ContDiff ℝ 2 G := by
    have hFderiv_cont : ContDiff ℝ 2 (fderiv ℝ F) :=
      hF_cont3.fderiv_right
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h_eq :
        (fun z : Fin m → ℝ => G z) =
          (fun z : Fin m → ℝ => fderiv ℝ F z (Pi.single a 1)) := by
      funext z
      simpa [G] using Gaussian.gradient'_apply_eq_fderiv_pi_single' F hF_cont2 z a
    change ContDiff ℝ 2 (fun z : Fin m → ℝ => G z)
    rw [h_eq]
    exact hFderiv_cont.clm_apply contDiff_const
  have hF_grad_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_gradient_fderiv_polynomial_growth A I a
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    simpa [F, G, Real.rpow_natCast] using hbound z
  have hH_fderiv_growth : ∀ x : Fin m, ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ (fun w : Fin m → ℝ => gradient' G w x) z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    intro x
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_gradient_gradient_fderiv_polynomial_growth
        (A := A) (I := I) (a := a) (b := x)
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    simpa [G, F, Real.rpow_natCast] using hbound z
  have hsecond := integral_coord_mul_gradient_eq_gradient_gradient G hG_cont2
    hF_grad_growth hH_fderiv_growth c b
  have hsecond' :
      (∫ y : Fin m → ℝ, y c * H y ∂(_root_.gaussianPi m)) =
        ∫ y : Fin m → ℝ, gradient' H y c ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hsecond
  have hfirst :=
    integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_second
      (A := A) (I := I) (a := a) (b := b) (c := c)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ, y c * H y ∂(_root_.gaussianPi m) := by
          simpa [F, G, H] using hfirst
    _ = ∫ y : Fin m → ℝ, gradient' H y c ∂(_root_.gaussianPi m) := hsecond'
    _ = ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ =>
            gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a)
            z b) y c ∂(_root_.gaussianPi m) := by
          rfl

set_option maxHeartbeats 3000000 in
/-- The pairing of a restricted Hermite entry with `H₃(y)_{abc}` as an ordered triple
contraction: the sum over three distinct source slots `p, q, r` of
`A_{a,I_p} A_{b,I_q} A_{c,I_r}` times the integral of the restricted entry on the remaining
slots. -/
lemma integral_hermiteTensorEntry_restrict_mul_three_pair_eq_integral_triple_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 3) → Fin n) (a b c : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 3), A a (I p) *
        (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 1), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
                ∂(_root_.gaussianPi m)))) := by
  classical
  have hentry_int : ∀ {t : ℕ} (J : Fin t → Fin n),
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J)
        (_root_.gaussianPi m) := by
    intro t J
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_polynomial_growth A J
    have hbound' : ∀ y : Fin m → ℝ,
        ‖hermiteTensorEntry (embed A y) J‖ ≤
          C * (1 + ‖y‖ ^ (p : ℝ)) := by
      intro y
      simpa [Real.rpow_natCast] using hbound y
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable C (p : ℝ) (by positivity))
      (contDiff_hermiteTensorEntry_restrict A J).continuous.aestronglyMeasurable
      (ae_of_all _ hbound')
  have hR_int (p : Fin (k + 3)) (q : Fin (k + 2)) (r : Fin (k + 1)) :
      Integrable
        (fun y : Fin m → ℝ =>
          A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))
        (_root_.gaussianPi m) := by
    exact (hentry_int
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))).const_mul _
  have hQ_int (p : Fin (k + 3)) (q : Fin (k + 2)) :
      Integrable
        (fun y : Fin m → ℝ =>
          ∑ r : Fin (k + 1),
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))
        (_root_.gaussianPi m) := by
    exact integrable_finsetSum _ (fun r _ => hR_int p q r)
  have hP_int (p : Fin (k + 3)) :
      Integrable
        (fun y : Fin m → ℝ =>
          ∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))
        (_root_.gaussianPi m) := by
    exact integrable_finsetSum _ (fun q _ => (hQ_int p q).const_mul _)
  have houter_int (p : Fin (k + 3)) :
      Integrable
        (fun y : Fin m → ℝ => A a (I p) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))))
        (_root_.gaussianPi m) := by
    exact (hP_int p).const_mul _
  have hQ_eval (p : Fin (k + 3)) (q : Fin (k + 2)) :
      (∫ y : Fin m → ℝ,
        ∑ r : Fin (k + 1),
          A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
        ∂(_root_.gaussianPi m)) =
      ∑ r : Fin (k + 1), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
        (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y)
            (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
          ∂(_root_.gaussianPi m)) := by
    calc
      _ = ∑ r : Fin (k + 1),
          ∫ y : Fin m → ℝ,
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
            ∂(_root_.gaussianPi m) := by
        rw [integral_finsetSum]
        intro r hr
        exact hR_int p q r
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [integral_const_mul]
  have hpoint :
      (fun y : Fin m → ℝ =>
        gradient' (fun z : Fin m → ℝ =>
          gradient' (fun w : Fin m → ℝ =>
            gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a)
            z b) y c) =
      (fun y : Fin m → ℝ =>
        ∑ p : Fin (k + 3), A a (I p) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))) := by
    funext y
    exact gradient_gradient_gradient_hermiteTensorEntry_restrict A I a b c y
  have hthird :=
    integral_hermiteTensorEntry_restrict_mul_three_pair_gaussianIBP_third
      (A := A) (I := I) (a := a) (b := b) (c := c)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            gradient' (fun w : Fin m → ℝ =>
              gradient' (fun u : Fin m → ℝ => hermiteTensorEntry (embed A u) I) w a)
              z b) y c ∂(_root_.gaussianPi m) := hthird
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 3), A a (I p) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 3),
        ∫ y : Fin m → ℝ, A a (I p) *
          (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))))
          ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 3), A a (I p) *
        (∫ y : Fin m → ℝ,
          ∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))
          ∂(_root_.gaussianPi m)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_const_mul]
    _ = ∑ p : Fin (k + 3), A a (I p) *
        (∑ q : Fin (k + 2),
          ∫ y : Fin m → ℝ, A b ((Fin.removeNth p I) q) *
            (∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))
            ∂(_root_.gaussianPi m)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_finsetSum]
      intro q hq
      exact (hQ_int p q).const_mul _
    _ = ∑ p : Fin (k + 3), A a (I p) *
        (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
          (∫ y : Fin m → ℝ,
            ∑ r : Fin (k + 1),
              A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
            ∂(_root_.gaussianPi m))) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp_rw [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply congrArg (fun x : ℝ => A a (I p) * x)
      apply Finset.sum_congr rfl
      intro q hq
      rw [hQ_eval p q]

set_option maxHeartbeats 3000000 in
/-- The level-three barycenter of the restriction of `f^{=k+3}`, written through the ordered
triple contraction; the remaining degree-`k` Hermite integral is left unevaluated. -/
lemma barycenter_three_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c : Fin m) :
    barycenter 3
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 3) f)))
        (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)) =
      (Nat.factorial (k + 3) : ℝ)⁻¹ *
        ∑ I : Fin (k + 3) → Fin n, barycenter (k + 3) f I *
          (∑ p : Fin (k + 3), A a (I p) *
            (∑ q : Fin (k + 2), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (k + 1), A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                (∫ y : Fin m → ℝ,
                  hermiteTensorEntry (embed A y)
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
                  ∂(_root_.gaussianPi m))))) := by
  classical
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 3) f)) y *
          hermiteTensorEntry y
            (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 3) : ℝ)⁻¹ *
          ∑ I : Fin (k + 3) → Fin n, barycenter (k + 3) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y
                (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 3) f)) (embed A y) *
      hermiteTensorEntry y
        (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 3) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_restrict_mul_three_pair_eq_integral_triple_contraction]
  · intro I hI
    have hprod :
        Integrable
          (fun y : Fin m → ℝ =>
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y
                (Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)))
          (_root_.gaussianPi m) := by
      have hprod0 :=
        (hpoly_mem (k + 3) I).integrable_mul
          (hermiteMulti_memLp_two_gaussianPi (n := m)
            (multIdx (Fin.cases a
              (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j))))
      apply hprod0.congr
      filter_upwards [] with y
      simp [Pi.mul_apply, hermiteTensorEntry]
    simpa [hermiteTensorEntry, mul_assoc] using
      hprod.const_mul (barycenter (k + 3) f I)

set_option maxHeartbeats 3000000 in
/-- The squared norm of the level-three part of the restriction of `f^{=k+3}`, by Parseval and
the ordered triple contraction. -/
lemma norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 3) f)))‖ ^ 2 =
      (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ J : Fin 3 → Fin m,
          ((Nat.factorial (k + 3) : ℝ)⁻¹ *
            ∑ I : Fin (k + 3) → Fin n, barycenter (k + 3) f I *
              (∑ p : Fin (k + 3), A (J 0) (I p) *
                (∑ q : Fin (k + 2), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (k + 1),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∫ y : Fin m → ℝ,
                        hermiteTensorEntry (embed A y)
                          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))
                        ∂(_root_.gaussianPi m)))))) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 3) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 3 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 3
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 3
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 3 : ℝ)⁻¹ * hsNormSqBarycenter 3 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ J : Fin 3 → Fin m, (barycenter 3 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 3 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          Fin.cases (J 0)
              (fun j : Fin 2 => Fin.cases (J 1) (fun _ : Fin 1 => J 2) j) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff :=
        barycenter_three_restrictPoly_levelTruncMv_of_contraction
          (A := A) (f := f) (k := k) (a := J 0) (b := J 1) (c := J 2)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 1000000 in
/-- For a co-isometry onto the hyperplane with unit normal `θ`, the Gaussian integral of a
restricted degree-two Hermite entry is `-θ_{I₀} θ_{I₁}`, the rank-one correction to the
covariance. -/
lemma integral_hermiteTensorEntry_two_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (I : Fin 2 → Fin n) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
      -(θ (I 0) * θ (I 1)) := by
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
  have hpoint :
      (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) I) =
        (fun y : Fin m → ℝ =>
          (embed A y) (I 0) * (embed A y) (I 1) -
            (if I 0 = I 1 then 1 else 0)) := by
    funext y
    rw [hermiteTensorEntry_two]
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        (embed A y) (I 0) * (embed A y) (I 1) -
          (if I 0 = I 1 then 1 else 0) ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = (∑ r : Fin m, A r (I 0) * A r (I 1)) -
          (if I 0 = I 1 then 1 else 0) :=
      integral_hermiteTensorEntry_two_pair A (I 0) (I 1)
    _ = -(θ (I 0) * θ (I 1)) := hentry (I 0) (I 1)

set_option maxHeartbeats 2000000 in
/-- The level-three squared norm of the restriction of `f^{=5}` to the hyperplane with unit
normal `θ`, with the full ordered source and target sums. -/
lemma norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_five_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 =
      (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ J : Fin 3 → Fin m,
          ((Nat.factorial 5 : ℝ)⁻¹ *
            ∑ I : Fin 5 → Fin n, barycenter 5 f I *
              (∑ p : Fin 5, A (J 0) (I p) *
                (∑ q : Fin 4, A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin 3,
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (-(θ ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) 0) *
                        θ ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) 1))))))) ^ 2 := by
  have hgeneric :=
    norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_of_contraction
      (A := A) (f := f) (k := 2)
  simp_rw [integral_hermiteTensorEntry_two_of_normal hmn A hA hθ hAθ] at hgeneric
  simpa using hgeneric

set_option maxHeartbeats 6000000 in
/-- A recurrence for the Gaussian integral of a restricted Hermite entry: it equals the sum over
slots `p` of `((Aᵀ A)_{I₀, I_p} - δ_{I₀, I_p})` times the integral on the remaining slots.  It
follows from one Hermite recursion, one Gaussian integration by parts and the one-slot
derivative contraction. -/
lemma integral_hermiteTensorEntry_restrict_rec
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 2) → Fin n) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 1),
        ((∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) -
          (if (Fin.tail I) p = I 0 then 1 else 0)) *
          (∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y)
              (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
  classical
  have hpoly_mem : ∀ {t : ℕ} (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
        mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hentry_int : ∀ {t : ℕ} (J : Fin t → Fin n),
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J)
        (_root_.gaussianPi m) := by
    intro t J
    exact (hpoly_mem J).integrable (by norm_num)
  have hcoord_mem : ∀ a : Fin m,
      MemLp (fun y : Fin m → ℝ => y a) 2 (_root_.gaussianPi m) := by
    intro a
    let v : Fin m → ℝ := fun r => if r = a then 1 else 0
    have hmem : MemLp (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) 2
        (_root_.gaussianPi m) :=
      (memLp_two_iff_integrable_sq
        (Gaussian.linearFunctional_measurable v).aestronglyMeasurable).2
        (Gaussian.integrable_sq_linearFunctional v)
    have hfun : (fun y : Fin m → ℝ => Gaussian.linearFunctional v y) =
        (fun y => y a) := by
      funext y
      simp [v, Gaussian.linearFunctional]
    rw [← hfun]
    exact hmem
  have hrec (y : Fin m → ℝ) :
      hermiteTensorEntry (embed A y) I =
        (embed A y) (I 0) *
            hermiteTensorEntry (embed A y) (Fin.tail I) -
          ∑ p : Fin (k + 1),
            (if (Fin.tail I) p = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) := by
    let z : Fin (k + 2) → Fin n → ℝ :=
      fun j i => if i = I j then 1 else 0
    have hz : hermiteTensorForm (embed A y) z =
        hermiteTensorEntry (embed A y) I :=
      hermiteTensorForm_basis (embed A y) I
    have hform := hermiteTensorForm_succ_succ (k := k) (embed A y) z
    calc
      hermiteTensorEntry (embed A y) I = hermiteTensorForm (embed A y) z := hz.symm
      _ = (embed A y ⬝ᵥ z 0) * hermiteTensorForm (embed A y) (Fin.tail z)
          - ∑ p : Fin (k + 1), (z 0 ⬝ᵥ z p.succ) *
              hermiteTensorForm (embed A y) (Fin.removeNth p (Fin.tail z)) := hform
      _ = _ := by
        have htail : Fin.tail z =
            (fun p : Fin (k + 1) => fun i : Fin n =>
              if i = (Fin.tail I) p then 1 else 0) := by
          funext p i
          rfl
        have hremove (p : Fin (k + 1)) :
            Fin.removeNth p (Fin.tail z) =
              (fun q : Fin k => fun i : Fin n =>
                if i = (Fin.removeNth p (Fin.tail I)) q then 1 else 0) := by
          funext q i
          rfl
        simp_rw [hremove]
        rw [htail, hermiteTensorForm_basis]
        simp_rw [hermiteTensorForm_basis]
        simp [z, dotProduct, Fin.tail]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : I p.succ = I 0 <;> simp [h]
  have htail_coord_int (a : Fin m) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.tail I) * y a)
        (_root_.gaussianPi m) :=
    (hpoly_mem (Fin.tail I)).integrable_mul (hcoord_mem a)
  have hremove_int (p : Fin (k + 1)) :
      Integrable
        (fun y : Fin m → ℝ =>
          (if (Fin.tail I) p = I 0 then 1 else 0) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth p (Fin.tail I)))
        (_root_.gaussianPi m) :=
    (hentry_int (Fin.removeNth p (Fin.tail I))).const_mul _
  have hfirst :
      ∫ y : Fin m → ℝ,
          (embed A y) (I 0) * hermiteTensorEntry (embed A y) (Fin.tail I)
            ∂(_root_.gaussianPi m) =
        ∑ a : Fin m, A a (I 0) *
          (∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) (Fin.tail I) * y a
              ∂(_root_.gaussianPi m)) := by
    have hembed (y : Fin m → ℝ) :
        (embed A y) (I 0) = ∑ a : Fin m, A a (I 0) * y a := by
      simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc
      ∫ y : Fin m → ℝ,
          (embed A y) (I 0) * hermiteTensorEntry (embed A y) (Fin.tail I)
            ∂(_root_.gaussianPi m) =
          ∫ y : Fin m → ℝ,
            (∑ a : Fin m, A a (I 0) * y a) *
              hermiteTensorEntry (embed A y) (Fin.tail I)
              ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hembed y]
      _ = ∫ y : Fin m → ℝ,
          ∑ a : Fin m, A a (I 0) *
            (hermiteTensorEntry (embed A y) (Fin.tail I) * y a)
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = ∑ a : Fin m,
          ∫ y : Fin m → ℝ, A a (I 0) *
            (hermiteTensorEntry (embed A y) (Fin.tail I) * y a)
            ∂(_root_.gaussianPi m) := by
        rw [integral_finsetSum]
        intro a ha
        exact (htail_coord_int a).const_mul _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [integral_const_mul]
  have hgrad (a : Fin m) :
      ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) (Fin.tail I)) y a
            ∂(_root_.gaussianPi m) =
        ∑ p : Fin (k + 1), A a ((Fin.tail I) p) *
          (∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y)
              (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
    have hpoint (y : Fin m → ℝ) :
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) (Fin.tail I)) y a =
          ∑ p : Fin (k + 1), A a ((Fin.tail I) p) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth p (Fin.tail I)) := by
      exact gradient_hermiteTensorEntry_restrict A (Fin.tail I) a y
    calc
      ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) (Fin.tail I)) y a
            ∂(_root_.gaussianPi m) =
          ∫ y : Fin m → ℝ,
            ∑ p : Fin (k + 1), A a ((Fin.tail I) p) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I))
              ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hpoint y]
      _ = ∑ p : Fin (k + 1),
          ∫ y : Fin m → ℝ, A a ((Fin.tail I) p) *
            hermiteTensorEntry (embed A y)
              (Fin.removeNth p (Fin.tail I))
            ∂(_root_.gaussianPi m) := by
        rw [integral_finsetSum]
        intro p hp
        exact (hentry_int (Fin.removeNth p (Fin.tail I))).const_mul _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [integral_const_mul]
  have hsecond :
      ∫ y : Fin m → ℝ,
          ∑ p : Fin (k + 1),
            (if (Fin.tail I) p = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I))
            ∂(_root_.gaussianPi m) =
        ∑ p : Fin (k + 1),
          (if (Fin.tail I) p = I 0 then 1 else 0) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [integral_const_mul]
    · intro p hp
      exact hremove_int p
  have hIBP (a : Fin m) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.tail I) * y a
            ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) (Fin.tail I)) y a
            ∂(_root_.gaussianPi m) :=
    integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP
      A (Fin.tail I) a
  have hfirst' :
      ∫ y : Fin m → ℝ,
          (embed A y) (I 0) * hermiteTensorEntry (embed A y) (Fin.tail I)
            ∂(_root_.gaussianPi m) =
        ∑ p : Fin (k + 1),
          (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
    rw [hfirst]
    simp_rw [hIBP, hgrad]
    calc
      (∑ a : Fin m, A a (I 0) *
          ∑ p : Fin (k + 1), A a ((Fin.tail I) p) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m))) =
        ∑ a : Fin m, ∑ p : Fin (k + 1),
          A a (I 0) * A a ((Fin.tail I) p) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
      _ = ∑ p : Fin (k + 1), ∑ a : Fin m,
          A a (I 0) * A a ((Fin.tail I) p) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_mul]
  have hfirst_int :
      Integrable
        (fun y : Fin m → ℝ =>
          (embed A y) (I 0) * hermiteTensorEntry (embed A y) (Fin.tail I))
        (_root_.gaussianPi m) := by
    have hembed (y : Fin m → ℝ) :
        (embed A y) (I 0) = ∑ a : Fin m, A a (I 0) * y a := by
      simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsum :
        Integrable
          (fun y : Fin m → ℝ =>
            ∑ a : Fin m, A a (I 0) *
              (hermiteTensorEntry (embed A y) (Fin.tail I) * y a))
          (_root_.gaussianPi m) := by
      exact integrable_finsetSum _ (fun a _ => (htail_coord_int a).const_mul _)
    apply hsum.congr
    filter_upwards [] with y
    rw [hembed y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        (embed A y) (I 0) *
            hermiteTensorEntry (embed A y) (Fin.tail I) -
          ∑ p : Fin (k + 1),
            (if (Fin.tail I) p = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I))
          ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact hrec y
    _ = (∫ y : Fin m → ℝ,
          (embed A y) (I 0) *
            hermiteTensorEntry (embed A y) (Fin.tail I)
          ∂(_root_.gaussianPi m)) -
        ∫ y : Fin m → ℝ,
          ∑ p : Fin (k + 1),
            (if (Fin.tail I) p = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I))
          ∂(_root_.gaussianPi m) := by
        rw [integral_sub]
        · exact hfirst_int
        · exact integrable_finsetSum _ (fun p _ => hremove_int p)
    _ = (∑ p : Fin (k + 1),
          (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m))) -
        ∫ y : Fin m → ℝ,
          ∑ p : Fin (k + 1),
            (if (Fin.tail I) p = I 0 then 1 else 0) *
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I))
          ∂(_root_.gaussianPi m) := by
        rw [hfirst']
    _ = (∑ p : Fin (k + 1),
          (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m))) -
        ∑ p : Fin (k + 1),
          (if (Fin.tail I) p = I 0 then 1 else 0) *
            (∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
        rw [hsecond]
    _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        ring

set_option maxHeartbeats 2000000 in
/-- For `0`-homogeneous `f ∈ L²(γ_n)`, `∫ f(x) x_i x_j x_l (|x|² - n - 3) dγ_n(x) = 0`. -/
theorem integral_zeroHomogeneous_three_coord_normSq_sub_gaussian_eq_zero
    {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (i j l : Fin n) :
    ∫ x, f x * x i * x j * x l * ((x ⬝ᵥ x) - (n : ℝ) - 3)
      ∂(_root_.gaussianPi n) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l *
      ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
        MvPolynomial.C ((n : ℝ) + 3))
  have hp : MemLp (mvEval p) 2 (_root_.gaussianPi n) := memLp_mvEval p
  have hpoly : MemLp
      (fun x : Fin n → ℝ => x i * x j * x l * ((x ⬝ᵥ x) - (n : ℝ) - 3)) 2
      (_root_.gaussianPi n) := by
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
    ring_nf
    exact Or.inl True.intro
  let g : (Fin n → ℝ) → ℝ :=
    fun x => f x * x i * x j * x l * ((x ⬝ᵥ x) - (n : ℝ) - 3)
  have hg : Integrable g (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hpoly).congr
    filter_upwards [] with x
    dsimp [g]
    ring
  have hgd := integrable_gaussian_density_of_integrable hg
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g) hgd
  have hgauss :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g) hgd
  have hpolar :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG)
  have hradial :
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)) = 0 := by
    intro u
    let a : ℝ := f u.1.ofLp * u.1.ofLp i * u.1.ofLp j * u.1.ofLp l
    have hrad (r : Set.Ioi (0 : ℝ)) :
        G (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * (C * ((r.1 ^ (5 : ℕ) - ((n : ℝ) + 3) * r.1 ^ 3) *
            Real.exp (-(r.1 ^ 2 / 2)))) := by
      dsimp [G, g, a]
      rw [hhom r.1 r.2 u.1.ofLp]
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      have hdu : u.1.ofLp ⬝ᵥ u.1.ofLp = 1 := by
        calc
          u.1.ofLp ⬝ᵥ u.1.ofLp = ∑ r : Fin n, u.1.ofLp r ^ 2 := by
            simp only [dotProduct]
            apply Finset.sum_congr rfl
            intro r hr
            ring
          _ = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
          _ = 1 := by rw [hu]; norm_num
      have hdot :
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) = r.1 ^ 2 := by
        calc
          (r.1 • u.1.ofLp) ⬝ᵥ (r.1 • u.1.ofLp) =
              r.1 • (u.1.ofLp ⬝ᵥ (r.1 • u.1.ofLp)) := by
                rw [smul_dotProduct]
          _ = r.1 • (r.1 • (u.1.ofLp ⬝ᵥ u.1.ofLp)) := by
                rw [dotProduct_smul]
          _ = r.1 ^ 2 := by
                rw [hdu]
                simp [pow_two]
      rw [hdot, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      simp
      ring
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        G (r.1 • (u : EuclideanSpace ℝ (Fin n)))) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * (C * ((r.1 ^ (5 : ℕ) - ((n : ℝ) + 3) * r.1 ^ 3) *
            Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      exact hrad r]
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        a * (C * ((r.1 ^ (5 : ℕ) - ((n : ℝ) + 3) * r.1 ^ 3) *
          Real.exp (-(r.1 ^ 2 / 2)))) ) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * C * (r.1 ^ (5 : ℕ) * Real.exp (-(r.1 ^ 2 / 2)) -
            ((n : ℝ) + 3) * (r.1 ^ 3 * Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      ring]
    rw [integral_const_mul]
    have h5 := integrable_gaussian_radial_pow (n := n) (q := 5)
    have h3 := integrable_gaussian_radial_pow (n := n) (q := 3)
    have h3c : Integrable (fun r : Set.Ioi (0 : ℝ) =>
        ((n : ℝ) + 3) * (r.1 ^ 3 * Real.exp (-(r.1 ^ 2 / 2))))
        (Measure.volumeIoiPow (n - 1)) := by
      convert h3.const_mul ((n : ℝ) + 3) using 1
    rw [integral_sub h5 h3c]
    have hmoment :
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (5 : ℕ) *
            Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) =
          ((n : ℝ) + 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (3 : ℕ) *
            Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1) := by
      calc
        _ = ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (x ^ (5 : ℕ) * Real.exp (-(x ^ 2 / 2))) :=
          integral_volumeIoiPow (n - 1)
            (fun x : ℝ => x ^ (5 : ℕ) * Real.exp (-(x ^ 2 / 2)))
        _ = ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n + 4) * Real.exp (-(x ^ 2 / 2)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          have hpow : n - 1 + 5 = n + 4 := by omega
          calc
            x ^ (n - 1) * (x ^ (5 : ℕ) * Real.exp (-(x ^ 2 / 2))) =
                x ^ (n - 1 + 5) * Real.exp (-(x ^ 2 / 2)) := by
                  rw [← mul_assoc, ← pow_add]
            _ = x ^ (n + 4) * Real.exp (-(x ^ 2 / 2)) := by rw [hpow]
        _ = ((n : ℝ) + 3) * ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n + 2) * Real.exp (-(x ^ 2 / 2)) := by
          rw [integral_gaussianRadial (n + 4), integral_gaussianRadial (n + 2)]
          have hrec := gaussianRadial_gamma_step (((n : ℝ) + 3) / 2) (by positivity)
          have hleft : -(((n + 4 : ℕ) : ℝ) + 1) / 2 =
              -(((n : ℝ) + 3) / 2 + 1) := by norm_num; ring
          have hleftGamma : (((n + 4 : ℕ) : ℝ) + 1) / 2 =
              (n : ℝ) / 2 + 5 / 2 := by norm_num; ring
          have hright : -(((n + 2 : ℕ) : ℝ) + 1) / 2 =
              -((n : ℝ) / 2 + 3 / 2) := by norm_num; ring
          have hrightGamma : (((n + 2 : ℕ) : ℝ) + 1) / 2 =
              (n : ℝ) / 2 + 3 / 2 := by norm_num; ring
          rw [hleft, hleftGamma, hright, hrightGamma]
          convert hrec using 1 <;> ring_nf
        _ = ((n : ℝ) + 3) * ∫ r : Set.Ioi (0 : ℝ),
            r.1 ^ (3 : ℕ) * Real.exp (-(r.1 ^ 2 / 2))
              ∂Measure.volumeIoiPow (n - 1) := by
          congr 1
          calc
            (∫ x in Set.Ioi (0 : ℝ),
                x ^ (n + 2) * Real.exp (-(x ^ 2 / 2))) =
                ∫ x in Set.Ioi (0 : ℝ),
                  x ^ (n - 1) * (x ^ (3 : ℕ) *
                    Real.exp (-(x ^ 2 / 2))) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro x hx
              have hpow : n - 1 + 3 = n + 2 := by omega
              calc
                x ^ (n + 2) * Real.exp (-(x ^ 2 / 2)) =
                    x ^ (n - 1 + 3) * Real.exp (-(x ^ 2 / 2)) := by
                      rw [hpow]
                _ = x ^ (n - 1) * (x ^ (3 : ℕ) *
                    Real.exp (-(x ^ 2 / 2))) := by
                      rw [← mul_assoc, ← pow_add]
            _ = ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (3 : ℕ) *
                Real.exp (-(r.1 ^ 2 / 2))
                  ∂Measure.volumeIoiPow (n - 1) :=
              (integral_volumeIoiPow (n - 1)
                (fun x : ℝ => x ^ (3 : ℕ) * Real.exp (-(x ^ 2 / 2)))).symm
    rw [integral_const_mul, hmoment]
    ring
  have hzeroE : (∫ y : EuclideanSpace ℝ (Fin n), G y) = 0 := by
    rw [hpolar]
    rw [integral_congr_ae (Filter.Eventually.of_forall hradial)]
    simp
  change (∫ x, g x ∂(_root_.gaussianPi n)) = 0
  calc
    ∫ x, g x ∂(_root_.gaussianPi n) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) :=
      integral_gaussian_density g
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G y := hgauss.symm
    _ = 0 := hzeroE

/-- The index `(i, j, k, l) : Fin 4 → Fin n`. -/
def sourceFourIndex {n : ℕ} (i j k l : Fin n) : Fin 4 → Fin n :=
  fun r => if r = 0 then i else if r = 1 then j else if r = 2 then k else l

lemma hermiteTensorEntry_four_rec_source {n : ℕ} (x : Fin n → ℝ)
    (I : Fin 4 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * hermiteTensorEntry x (Fin.tail I) -
        ∑ j : Fin 3,
          (if (Fin.tail I) j = I 0 then 1 else 0) *
            hermiteTensorEntry x (Fin.removeNth j (Fin.tail I)) := by
  let z : Fin 4 → Fin n → ℝ := fun j i => if i = I j then 1 else 0
  have hz : hermiteTensorForm x z = hermiteTensorEntry x I := by
    exact hermiteTensorForm_basis x I
  have hrec := hermiteTensorForm_succ_succ (k := 2) x z
  calc
    hermiteTensorEntry x I = hermiteTensorForm x z := hz.symm
    _ = (x ⬝ᵥ z 0) * hermiteTensorForm x (Fin.tail z)
        - ∑ j : Fin 3, (z 0 ⬝ᵥ z j.succ) *
            hermiteTensorForm x (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 3 => fun i : Fin n => if i = (Fin.tail I) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 3) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 2 => fun i : Fin n =>
            if i = (Fin.removeNth j (Fin.tail I)) l then 1 else 0) := by
        funext l i
        rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp [z, dotProduct, Fin.sum_univ_three, Fin.tail]
      split_ifs <;> simp_all

set_option maxHeartbeats 2000000 in
lemma hermiteTensorEntry_four_explicit_source {n : ℕ} (x : Fin n → ℝ)
    (I : Fin 4 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * x (I 1) * x (I 2) * x (I 3)
        - (if I 0 = I 1 then x (I 2) * x (I 3) else 0)
        - (if I 0 = I 2 then x (I 1) * x (I 3) else 0)
        - (if I 0 = I 3 then x (I 1) * x (I 2) else 0)
        - (if I 1 = I 2 then x (I 0) * x (I 3) else 0)
        - (if I 1 = I 3 then x (I 0) * x (I 2) else 0)
        - (if I 2 = I 3 then x (I 0) * x (I 1) else 0)
        + (if I 0 = I 1 then (if I 2 = I 3 then 1 else 0) else 0)
        + (if I 0 = I 2 then (if I 1 = I 3 then 1 else 0) else 0)
        + (if I 0 = I 3 then (if I 1 = I 2 then 1 else 0) else 0) := by
  rw [hermiteTensorEntry_four_rec_source]
  have hsucc : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by
    decide
  have hsucc2 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by
    decide
  have h01' : (I 1 = I 0) = (I 0 = I 1) := propext eq_comm
  have h02' : (I 2 = I 0) = (I 0 = I 2) := propext eq_comm
  have h03' : (I 3 = I 0) = (I 0 = I 3) := propext eq_comm
  simp [Fin.sum_univ_three, Fin.tail, Fin.removeNth, hermiteTensorEntry_three,
    hermiteTensorEntry_two, hsucc, hsucc2, h01', h02', h03']
  by_cases h01 : I 0 = I 1 <;>
    by_cases h02 : I 0 = I 2 <;>
      by_cases h03 : I 0 = I 3 <;>
        by_cases h12 : I 1 = I 2 <;>
          by_cases h13 : I 1 = I 3 <;>
            by_cases h23 : I 2 = I 3 <;>
              simp_all <;> ring

lemma sum_hermiteTensorEntry_four_diag_source {n : ℕ} (x : Fin n → ℝ)
    (i j : Fin n) :
    (∑ k : Fin n, hermiteTensorEntry x (sourceFourIndex i j k k)) =
      (x i * x j - (if i = j then 1 else 0)) *
          (x ⬝ᵥ x - (n : ℝ) - 2) - 2 * x i * x j := by
  classical
  simp_rw [hermiteTensorEntry_four_explicit_source]
  simp [sourceFourIndex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, dotProduct]
  have hfactor (a : ℝ) :
      (∑ k : Fin n, a * x k * x k) = a * (∑ k : Fin n, x k * x k) := by
    calc
      (∑ k : Fin n, a * x k * x k) =
          ∑ k : Fin n, a * (x k * x k) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = a * (∑ k : Fin n, x k * x k) := by
            exact (Finset.mul_sum Finset.univ (fun k : Fin n => x k * x k) a).symm
  by_cases hij : i = j
  · subst j
    simp
    rw [hfactor]
    ring
  · have hji : j ≠ i := by
      intro h
      exact hij h.symm
    simp [hij, hji]
    rw [hfactor]
    ring

/-- The index `(a, b, c) : Fin 3 → Fin n`. -/
def sourceTripleIndex {n : ℕ} (a b c : Fin n) : Fin 3 → Fin n :=
  fun j => if j = 0 then a else if j = 1 then b else c

/-- The index `(a, b, c, i, j) : Fin 5 → Fin n`. -/
def sourceFiveIndex {n : ℕ} (a b c i j : Fin n) : Fin 5 → Fin n :=
  fun r => if r = 0 then a else if r = 1 then b else if r = 2 then c else if r = 3 then i else j

lemma hermiteTensorEntry_five_rec_source {n : ℕ} (x : Fin n → ℝ) (I : Fin 5 → Fin n) :
    hermiteTensorEntry x I =
      x (I 0) * hermiteTensorEntry x (Fin.tail I)
        - ∑ j : Fin 4,
            (if (Fin.tail I) j = I 0 then 1 else 0) *
              hermiteTensorEntry x (Fin.removeNth j (Fin.tail I)) := by
  let z : Fin 5 → Fin n → ℝ := fun j i => if i = I j then 1 else 0
  have hz : hermiteTensorForm x z = hermiteTensorEntry x I := by
    exact hermiteTensorForm_basis x I
  have hrec := hermiteTensorForm_succ_succ (k := 3) x z
  calc
    hermiteTensorEntry x I = hermiteTensorForm x z := hz.symm
    _ = (x ⬝ᵥ z 0) * hermiteTensorForm x (Fin.tail z)
        - ∑ j : Fin 4, (z 0 ⬝ᵥ z j.succ) *
            hermiteTensorForm x (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 4 => fun i : Fin n => if i = (Fin.tail I) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 4) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 3 => fun i : Fin n =>
            if i = (Fin.removeNth j (Fin.tail I)) l then 1 else 0) := by
        funext l i
        rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp [z, dotProduct, Fin.sum_univ_four, Fin.tail]
      split_ifs <;> simp_all

lemma sum_hermiteTensorEntry_five_diag_source {n : ℕ} (x : Fin n → ℝ)
    (a b c : Fin n) :
    (∑ k : Fin n, hermiteTensorEntry x (sourceFiveIndex a b c k k)) =
      x a * x b * x c * (x ⬝ᵥ x - (n : ℝ) - 6) -
        (if a = b then x c else 0) * (x ⬝ᵥ x - (n : ℝ) - 4) -
        (if a = c then x b else 0) * (x ⬝ᵥ x - (n : ℝ) - 4) -
        (if b = c then x a else 0) * (x ⬝ᵥ x - (n : ℝ) - 4) := by
  classical
  have htail (k : Fin n) :
      Fin.tail (sourceFiveIndex a b c k k) = sourceFourIndex b c k k := by
    funext j
    fin_cases j <;> rfl
  have hremove0 (k : Fin n) :
      Fin.removeNth 0 (Fin.tail (sourceFiveIndex a b c k k)) = diagIndex c k := by
    funext j
    fin_cases j <;> rfl
  have hremove1 (k : Fin n) :
      Fin.removeNth 1 (Fin.tail (sourceFiveIndex a b c k k)) = diagIndex b k := by
    funext j
    fin_cases j <;> rfl
  have hremove2 (k : Fin n) :
      Fin.removeNth 2 (Fin.tail (sourceFiveIndex a b c k k)) = sourceTripleIndex b c k := by
    funext j
    fin_cases j <;> rfl
  have hremove3 (k : Fin n) :
      Fin.removeNth 3 (Fin.tail (sourceFiveIndex a b c k k)) = sourceTripleIndex b c k := by
    funext j
    fin_cases j <;> rfl
  have hterm (k : Fin n) :
      hermiteTensorEntry x (sourceFiveIndex a b c k k) =
        x a * hermiteTensorEntry x (sourceFourIndex b c k k) -
          ((if a = b then hermiteTensorEntry x (diagIndex c k) else 0) +
            (if a = c then hermiteTensorEntry x (diagIndex b k) else 0) +
            (if k = a then hermiteTensorEntry x (sourceTripleIndex b c k) else 0) +
            (if k = a then hermiteTensorEntry x (sourceTripleIndex b c k) else 0)) := by
    rw [hermiteTensorEntry_five_rec_source]
    simp only [Fin.sum_univ_four]
    rw [hremove0 k, hremove1 k, hremove2 k, hremove3 k, htail k]
    simp [sourceFiveIndex, sourceFourIndex, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp_rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [sum_hermiteTensorEntry_four_diag_source]
  have hdiag_c :
      (∑ k : Fin n, if a = b then hermiteTensorEntry x (diagIndex c k) else 0) =
        if a = b then x c * (x ⬝ᵥ x - (n : ℝ) - 2) else 0 := by
    by_cases h : a = b <;> simp [h, sum_hermiteTensorEntry_diagIndex]
  have hdiag_b :
      (∑ k : Fin n, if a = c then hermiteTensorEntry x (diagIndex b k) else 0) =
        if a = c then x b * (x ⬝ᵥ x - (n : ℝ) - 2) else 0 := by
    by_cases h : a = c <;> simp [h, sum_hermiteTensorEntry_diagIndex]
  have htriple :
      (∑ k : Fin n, if k = a then hermiteTensorEntry x (sourceTripleIndex b c k) else 0) =
        hermiteTensorEntry x (sourceTripleIndex b c a) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k hk hka
      simp [hka]
    · simp
  rw [hdiag_c, hdiag_b, htriple]
  by_cases hab : a = b
  all_goals by_cases hac : a = c
  all_goals by_cases hbc : b = c
  all_goals
    simp [hab, hac, hbc, eq_comm, sourceTripleIndex,
      hermiteTensorEntry_three]
    ring

lemma sum_barycenter_five_diag_source {n : ℕ}
    (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (a b c : Fin n) :
    ∑ k : Fin n, barycenter 5 f (sourceFiveIndex a b c k k) =
      -3 * barycenter 3 f (sourceTripleIndex a b c) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmem_coord (v : Fin n) : MemLp (fun x : Fin n → ℝ => x v) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X v
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval]
  have hmem_cubic : MemLp (fun x : Fin n → ℝ => x a * x b * x c) 2
      (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval]
  have hmem_cubic_shift (s : ℝ) :
      MemLp (fun x : Fin n → ℝ => x a * x b * x c *
        ((x ⬝ᵥ x) - s)) 2 (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c *
        ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
          MvPolynomial.C s)
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
  have hmem_coord_shift (v : Fin n) (s : ℝ) :
      MemLp (fun x : Fin n → ℝ => x v * ((x ⬝ᵥ x) - s)) 2
        (_root_.gaussianPi n) := by
    let p : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.X v *
        ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
          MvPolynomial.C s)
    have hp := memLp_mvEval p
    convert hp using 1
    funext x
    simp [p, mvEval, dotProduct]
  have hmem_coord_dot (v : Fin n) :
      MemLp (fun x : Fin n → ℝ => x v * (x ⬝ᵥ x)) 2
        (_root_.gaussianPi n) := by
    simpa using hmem_coord_shift v 0
  have hXint : Integrable (fun x : Fin n → ℝ => f x * x a * x b * x c)
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hmem_cubic).congr
    filter_upwards [] with x
    change f x * (x a * x b * x c) = f x * x a * x b * x c
    ring
  have hXshift6Int : Integrable (fun x : Fin n → ℝ =>
      f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 6))
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul (hmem_cubic_shift ((n : ℝ) + 6))).congr
    filter_upwards [] with x
    change f x * (x a * x b * x c * ((x ⬝ᵥ x) - ((n : ℝ) + 6))) = _
    ring
  have hcoordInt (v : Fin n) : Integrable (fun x : Fin n → ℝ => f x * x v)
      (_root_.gaussianPi n) := by
    apply (hf.integrable_mul (hmem_coord v)).congr
    filter_upwards [] with x
    change f x * (x v) = f x * x v
    ring
  have hcoordShift4Int (v : Fin n) : Integrable (fun x : Fin n → ℝ =>
      f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 4)) (_root_.gaussianPi n) := by
    apply (hf.integrable_mul (hmem_coord_shift v ((n : ℝ) + 4))).congr
    filter_upwards [] with x
    change f x * (x v * ((x ⬝ᵥ x) - ((n : ℝ) + 4))) = _
    ring
  have hXradial :
      ∫ x, f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 3)
        ∂(_root_.gaussianPi n) = 0 :=
    integral_zeroHomogeneous_three_coord_normSq_sub_gaussian_eq_zero
      hn hf hhom a b c
  have hcoordRadial (v : Fin n) :
      ∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1)
        ∂(_root_.gaussianPi n) = 0 := by
    have hbase := hcoordInt v
    have hdot : Integrable (fun x : Fin n → ℝ =>
        f x * x v * (x ⬝ᵥ x)) (_root_.gaussianPi n) := by
      apply (hf.integrable_mul (hmem_coord_dot v)).congr
      filter_upwards [] with x
      change f x * (x v * (x ⬝ᵥ x)) = f x * x v * (x ⬝ᵥ x)
      ring
    calc
      ∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1)
          ∂(_root_.gaussianPi n) =
          ∫ x, f x * x v * (x ⬝ᵥ x) - (n + 1 : ℝ) * (f x * x v)
            ∂(_root_.gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
      _ = (∫ x, f x * x v * (x ⬝ᵥ x) ∂(_root_.gaussianPi n)) -
          ∫ x, (n + 1 : ℝ) * (f x * x v) ∂(_root_.gaussianPi n) := by
            rw [integral_sub hdot (hbase.const_mul (n + 1 : ℝ))]
      _ = 0 := by
        rw [integral_coord_dot_gaussian_eq hn hf hhom v, integral_const_mul]
        ring
  have hXshift6 :
      ∫ x, f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 6)
        ∂(_root_.gaussianPi n) =
      -3 * ∫ x, f x * x a * x b * x c ∂(_root_.gaussianPi n) := by
    have hradInt : Integrable (fun x : Fin n → ℝ =>
        f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 3))
        (_root_.gaussianPi n) := by
      apply (hf.integrable_mul (hmem_cubic_shift ((n : ℝ) + 3))).congr
      filter_upwards [] with x
      change f x * (x a * x b * x c * ((x ⬝ᵥ x) - ((n : ℝ) + 3))) =
        f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 3)
      ring
    calc
      ∫ x, f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 6)
          ∂(_root_.gaussianPi n) =
          ∫ x, f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 3) -
            3 * (f x * x a * x b * x c) ∂(_root_.gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
      _ = (∫ x, f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 3)
              ∂(_root_.gaussianPi n)) -
          ∫ x, 3 * (f x * x a * x b * x c) ∂(_root_.gaussianPi n) := by
            rw [integral_sub hradInt (hXint.const_mul 3)]
      _ = _ := by
        rw [hXradial, integral_const_mul]
        ring
  have hcoordShift4 (v : Fin n) :
      ∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 4)
        ∂(_root_.gaussianPi n) =
      -3 * ∫ x, f x * x v ∂(_root_.gaussianPi n) := by
    have hradInt : Integrable (fun x : Fin n → ℝ =>
        f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1)) (_root_.gaussianPi n) := by
      apply (hf.integrable_mul (hmem_coord_shift v ((n : ℝ) + 1))).congr
      filter_upwards [] with x
      change f x * (x v * ((x ⬝ᵥ x) - ((n : ℝ) + 1))) =
        f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1)
      ring
    calc
      ∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 4)
          ∂(_root_.gaussianPi n) =
          ∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1) -
            3 * (f x * x v) ∂(_root_.gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
      _ = (∫ x, f x * x v * ((x ⬝ᵥ x) - (n : ℝ) - 1)
              ∂(_root_.gaussianPi n)) -
          ∫ x, 3 * (f x * x v) ∂(_root_.gaussianPi n) := by
            rw [integral_sub hradInt ((hcoordInt v).const_mul 3)]
      _ = _ := by
        rw [hcoordRadial v, integral_const_mul]
        ring
  have hcond (q : Prop) (g : (Fin n → ℝ) → ℝ) :
      (∫ x, (if q then g x else 0) ∂(_root_.gaussianPi n)) =
        if q then ∫ x, g x ∂(_root_.gaussianPi n) else 0 := by
    by_cases hq : q <;> simp [hq]
  have hsumint : ∀ k : Fin n,
      Integrable (fun x : Fin n → ℝ =>
        f x * hermiteTensorEntry x (sourceFiveIndex a b c k k))
        (_root_.gaussianPi n) := by
    intro k
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi _)
  have htraceIntegral :
      (∫ x, f x * (
        x a * x b * x c * (x ⬝ᵥ x - (n : ℝ) - 6) -
          (if a = b then x c * (x ⬝ᵥ x - (n : ℝ) - 4) else 0) -
          (if a = c then x b * (x ⬝ᵥ x - (n : ℝ) - 4) else 0) -
          (if b = c then x a * (x ⬝ᵥ x - (n : ℝ) - 4) else 0))
        ∂(_root_.gaussianPi n)) =
      -3 * ∫ x, f x * hermiteTensorEntry x (sourceTripleIndex a b c)
        ∂(_root_.gaussianPi n) := by
    have hc : Integrable (fun x : Fin n → ℝ =>
        if a = b then f x * x c * ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
        (_root_.gaussianPi n) := by
      by_cases h : a = b
      · simpa [h] using hcoordShift4Int c
      · simp [h]
    have hb : Integrable (fun x : Fin n → ℝ =>
        if a = c then f x * x b * ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
        (_root_.gaussianPi n) := by
      by_cases h : a = c
      · simpa [h] using hcoordShift4Int b
      · simp [h]
    have ha : Integrable (fun x : Fin n → ℝ =>
        if b = c then f x * x a * ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
        (_root_.gaussianPi n) := by
      by_cases h : b = c
      · simpa [h] using hcoordShift4Int a
      · simp [h]
    have h3_expand :
        (∫ x, f x * hermiteTensorEntry x (sourceTripleIndex a b c)
            ∂(_root_.gaussianPi n)) =
          (∫ x, f x * x a * x b * x c ∂(_root_.gaussianPi n)) -
              (∫ x, (if a = b then f x * x c else 0)
                ∂(_root_.gaussianPi n)) -
              ∫ x, (if a = c then f x * x b else 0)
                ∂(_root_.gaussianPi n) -
              ∫ x, (if b = c then f x * x a else 0)
                ∂(_root_.gaussianPi n) := by
      have hB0 : Integrable (fun x : Fin n → ℝ =>
          if a = b then f x * x c else 0) (_root_.gaussianPi n) := by
        by_cases h : a = b
        · simpa [h] using hcoordInt c
        · simp [h]
      have hC0 : Integrable (fun x : Fin n → ℝ =>
          if a = c then f x * x b else 0) (_root_.gaussianPi n) := by
        by_cases h : a = c
        · simpa [h] using hcoordInt b
        · simp [h]
      have hD0 : Integrable (fun x : Fin n → ℝ =>
          if b = c then f x * x a else 0) (_root_.gaussianPi n) := by
        by_cases h : b = c
        · simpa [h] using hcoordInt a
        · simp [h]
      have hsum1 : Integrable (fun x : Fin n → ℝ =>
          f x * x a * x b * x c -
            (if a = b then f x * x c else 0)) (_root_.gaussianPi n) :=
        hXint.sub hB0
      have hsum2 : Integrable (fun x : Fin n → ℝ =>
          (f x * x a * x b * x c -
            (if a = b then f x * x c else 0)) -
            (if a = c then f x * x b else 0)) (_root_.gaussianPi n) :=
        hsum1.sub hC0
      calc
        _ = ∫ x, ((f x * x a * x b * x c -
              (if a = b then f x * x c else 0)) -
            (if a = c then f x * x b else 0)) -
              (if b = c then f x * x a else 0)
              ∂(_root_.gaussianPi n) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hermiteTensorEntry_three]
          by_cases hab : a = b <;> by_cases hac : a = c <;>
            by_cases hbc : b = c <;>
            simp [hab, hac, hbc, sourceTripleIndex, eq_comm] <;> ring
        _ = (∫ x, (f x * x a * x b * x c -
              (if a = b then f x * x c else 0)) -
              (if a = c then f x * x b else 0)
              ∂(_root_.gaussianPi n)) -
            ∫ x, (if b = c then f x * x a else 0)
              ∂(_root_.gaussianPi n) := by
          exact integral_sub hsum2 hD0
        _ = _ := by
          have hsplit1 := integral_sub hXint hB0
          have hsplit2 := integral_sub (hXint.sub hB0) hC0
          have hsplit2' :
              (∫ x, (f x * x a * x b * x c -
                (if a = b then f x * x c else 0)) -
                (if a = c then f x * x b else 0)
                ∂(_root_.gaussianPi n)) =
              (∫ x, f x * x a * x b * x c
                  ∂(_root_.gaussianPi n)) -
                ∫ x, (if a = b then f x * x c else 0)
                  ∂(_root_.gaussianPi n) -
                ∫ x, (if a = c then f x * x b else 0)
                  ∂(_root_.gaussianPi n) := by
            calc
              _ = (∫ x, f x * x a * x b * x c -
                    (if a = b then f x * x c else 0)
                    ∂(_root_.gaussianPi n)) -
                  ∫ x, (if a = c then f x * x b else 0)
                    ∂(_root_.gaussianPi n) := by
                simpa only [Pi.sub_apply] using hsplit2
              _ = _ := by rw [hsplit1]
          rw [hsplit2']
    calc
      _ = (∫ x, f x * x a * x b * x c *
              ((x ⬝ᵥ x) - (n : ℝ) - 6) ∂(_root_.gaussianPi n)) -
          ∫ x, (if a = b then f x * x c *
              ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0) ∂(_root_.gaussianPi n) -
          ∫ x, (if a = c then f x * x b *
              ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0) ∂(_root_.gaussianPi n) -
          ∫ x, (if b = c then f x * x a *
              ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0) ∂(_root_.gaussianPi n) := by
            have hsum1 : Integrable (fun x : Fin n → ℝ =>
                f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                  (if a = b then f x * x c * ((x ⬝ᵥ x) - (n : ℝ) - 4)
                    else 0)) (_root_.gaussianPi n) :=
              hXshift6Int.sub hc
            have hsum2 : Integrable (fun x : Fin n → ℝ =>
                (f x * x a * x b * x c * ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                  (if a = b then f x * x c * ((x ⬝ᵥ x) - (n : ℝ) - 4)
                    else 0)) -
                  (if a = c then f x * x b * ((x ⬝ᵥ x) - (n : ℝ) - 4)
                    else 0)) (_root_.gaussianPi n) :=
              hsum1.sub hb
            calc
              _ = ∫ x, ((f x * x a * x b * x c *
                    ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                  (if a = b then f x * x c *
                    ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)) -
                  (if a = c then f x * x b *
                    ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)) -
                  (if b = c then f x * x a *
                    ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                  ∂(_root_.gaussianPi n) := by
                apply integral_congr_ae
                filter_upwards [] with x
                simp only [mul_sub, mul_ite, mul_zero]
                ring_nf
              _ = (∫ x, (f x * x a * x b * x c *
                    ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                  (if a = b then f x * x c *
                    ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)) -
                  (if a = c then f x * x b *
                    ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                  ∂(_root_.gaussianPi n)) -
                ∫ x, (if b = c then f x * x a *
                  ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                  ∂(_root_.gaussianPi n) := by
                exact integral_sub hsum2 ha
              _ = _ := by
                have hsplit1 := integral_sub hXshift6Int hc
                have hsplit2 := integral_sub (hXshift6Int.sub hc) hb
                have hsplit2' :
                    (∫ x, (f x * x a * x b * x c *
                        ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                      (if a = b then f x * x c *
                        ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)) -
                      (if a = c then f x * x b *
                        ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                      ∂(_root_.gaussianPi n)) =
                    (∫ x, f x * x a * x b * x c *
                        ((x ⬝ᵥ x) - (n : ℝ) - 6)
                        ∂(_root_.gaussianPi n)) -
                      ∫ x, (if a = b then f x * x c *
                        ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                        ∂(_root_.gaussianPi n) -
                      ∫ x, (if a = c then f x * x b *
                        ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                        ∂(_root_.gaussianPi n) := by
                  calc
                    _ = (∫ x, f x * x a * x b * x c *
                          ((x ⬝ᵥ x) - (n : ℝ) - 6) -
                        (if a = b then f x * x c *
                          ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                        ∂(_root_.gaussianPi n)) -
                      ∫ x, (if a = c then f x * x b *
                        ((x ⬝ᵥ x) - (n : ℝ) - 4) else 0)
                        ∂(_root_.gaussianPi n) := by
                      simpa only [Pi.sub_apply] using hsplit2
                    _ = _ := by rw [hsplit1]
                rw [hsplit2']
      _ = -3 * ∫ x, f x * hermiteTensorEntry x (sourceTripleIndex a b c)
          ∂(_root_.gaussianPi n) := by
            rw [hXshift6, h3_expand]
            by_cases hab : a = b <;> by_cases hac : a = c <;>
              by_cases hbc : b = c <;>
              simp [hab, hac, hbc, hcoordShift4, eq_comm] <;> ring
  calc
    ∑ k : Fin n, barycenter 5 f (sourceFiveIndex a b c k k) =
        ∑ k : Fin n, ∫ x, f x * hermiteTensorEntry x
          (sourceFiveIndex a b c k k) ∂(_root_.gaussianPi n) := by rfl
    _ = ∫ x, ∑ k : Fin n, f x * hermiteTensorEntry x
          (sourceFiveIndex a b c k k) ∂(_root_.gaussianPi n) := by
      symm
      exact integral_finsetSum Finset.univ (fun k hk => hsumint k)
    _ = ∫ x, f x * ∑ k : Fin n, hermiteTensorEntry x
          (sourceFiveIndex a b c k k) ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum]
    _ = ∫ x, f x * (
          x a * x b * x c * (x ⬝ᵥ x - (n : ℝ) - 6) -
            (if a = b then x c * (x ⬝ᵥ x - (n : ℝ) - 4) else 0) -
            (if a = c then x b * (x ⬝ᵥ x - (n : ℝ) - 4) else 0) -
            (if b = c then x a * (x ⬝ᵥ x - (n : ℝ) - 4) else 0))
          ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [sum_hermiteTensorEntry_five_diag_source]
      simp only [ite_mul, zero_mul]
    _ = -3 * barycenter 3 f (sourceTripleIndex a b c) := by
      rw [htraceIntegral]
      rfl


/-- The numbers `c_s = (-1)^s (2s - 1)!!`, defined by `c₀ = 1`, `c_{s+1} = -(2s + 1) c_s`; `c_s`
is the value at `0` of the probabilists' Hermite polynomial `He_{2s}`.  It is the coefficient in
the Gaussian integral of a restricted even Hermite entry over a hyperplane
(`integral_hermiteTensorEntry_even_of_normal`). -/
def normalEvenHermiteCoeff : ℕ → ℝ
  | 0 => 1
  | s + 1 => -((2 * s + 1 : ℕ) : ℝ) * normalEvenHermiteCoeff s

/-- The product `∏_q (δ_{I_q, I_{s+q}} - pm_{I_q, I_{s+q}})`, pairing the first and second
halves of the index tuple.  At `pm = 1 - θθᵀ` each factor is `θ_{I_q} θ_{I_{s+q}}`, so the
product is `∏_j θ_{I_j}` (`prod_eq_evenPairProductOfProj_projPerpMatrix`). -/
def evenPairProductOfProj {n s : ℕ}
    (pm : Matrix (Fin n) (Fin n) ℝ) (I : Fin (s + s) → Fin n) : ℝ :=
  ∏ q : Fin s,
    ((if I (Fin.castAdd s q) = I (Fin.natAdd s q) then 1 else 0) -
      pm (I (Fin.castAdd s q)) (I (Fin.natAdd s q)))

lemma prod_eq_evenPairProductOfProj_projPerpMatrix {n s : ℕ}
    (θ : Fin n → ℝ) (I : Fin (s + s) → Fin n) :
    ∏ j : Fin (s + s), θ (I j) =
      evenPairProductOfProj (projPerpMatrix θ) I := by
  classical
  rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  simp only [projPerpMatrix_apply]
  by_cases h : I (Fin.castAdd s q) = I (Fin.natAdd s q) <;> simp [h]

/-- `evenPairProductOfProj` for an index tuple of length `2 * s`. -/
def evenPairProductOfProjTwo {n s : ℕ}
    (pm : Matrix (Fin n) (Fin n) ℝ) (I : Fin (2 * s) → Fin n) : ℝ :=
  evenPairProductOfProj pm
    (fun j : Fin (s + s) => I (Fin.cast (two_mul s).symm j))

lemma prod_eq_evenPairProductOfProjTwo_projPerpMatrix {n s : ℕ}
    (θ : Fin n → ℝ) (I : Fin (2 * s) → Fin n) :
    ∏ j : Fin (2 * s), θ (I j) =
      evenPairProductOfProjTwo (projPerpMatrix θ) I := by
  classical
  let e : Fin (2 * s) ≃ Fin (s + s) :=
    { toFun := Fin.cast (two_mul s)
      invFun := Fin.cast (two_mul s).symm
      left_inv := by intro j; apply Fin.ext; rfl
      right_inv := by intro j; apply Fin.ext; rfl }
  let I' : Fin (s + s) → Fin n :=
    fun j => I (Fin.cast (two_mul s).symm j)
  have h := prod_eq_evenPairProductOfProj_projPerpMatrix θ I'
  calc
    ∏ j : Fin (2 * s), θ (I j) =
        ∏ j : Fin (s + s), θ (I (Fin.cast (two_mul s).symm j)) := by
      apply Fintype.prod_equiv e
      intro j
      dsimp [e]
    _ = evenPairProductOfProj (projPerpMatrix θ) I' := h
    _ = evenPairProductOfProjTwo (projPerpMatrix θ) I := by
      rfl

set_option maxHeartbeats 5000000 in
/-- For a co-isometry onto the hyperplane with unit normal `θ`, the Gaussian integral of a
restricted Hermite entry of even degree `2s` is `normalEvenHermiteCoeff s · ∏_j θ_{I_j}`. -/
lemma integral_hermiteTensorEntry_even_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (I : Fin (2 * s) → Fin n) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
      normalEvenHermiteCoeff s * ∏ j : Fin (2 * s), θ (I j) := by
  classical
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
  revert I
  induction s with
  | zero =>
      intro I
      simp [normalEvenHermiteCoeff, hermiteTensorEntry_zero]
  | succ s ih =>
      intro I
      have hrec := integral_hermiteTensorEntry_restrict_rec A I
      have hIH (p : Fin (2 * s + 1)) :
          ∫ y : Fin m → ℝ,
              hermiteTensorEntry (embed A y)
                (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m) =
            normalEvenHermiteCoeff s *
              ∏ j : Fin (2 * s),
                θ ((Fin.removeNth p (Fin.tail I)) j) := by
        simpa only [Nat.mul_succ] using
          ih (Fin.removeNth p (Fin.tail I))
      have hprod_tail (p : Fin (2 * s + 1)) :
          ∏ j : Fin (2 * s + 1), θ ((Fin.tail I) j) =
            θ ((Fin.tail I) p) *
              ∏ j : Fin (2 * s),
                θ ((Fin.removeNth p (Fin.tail I)) j) := by
        simpa [Fin.removeNth_apply] using
          (Fin.prod_univ_succAbove
            (fun j : Fin (2 * s + 1) => θ ((Fin.tail I) j)) p)
      have hprod_all :
          ∏ j : Fin (2 * (s + 1)), θ (I j) =
            θ (I 0) * ∏ j : Fin (2 * s + 1), θ ((Fin.tail I) j) := by
        simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Fin.tail] using
          (Fin.prod_univ_succ (f := fun j : Fin (2 * (s + 1)) => θ (I j)))
      have hterm (p : Fin (2 * s + 1)) :
          (-(θ (I 0) * θ ((Fin.tail I) p))) *
              (normalEvenHermiteCoeff s *
                ∏ j : Fin (2 * s),
                  θ ((Fin.removeNth p (Fin.tail I)) j)) =
            -normalEvenHermiteCoeff s *
              (θ (I 0) * ∏ j : Fin (2 * s + 1), θ ((Fin.tail I) j)) := by
        rw [hprod_tail p]
        ring
      calc
        ∫ y : Fin m → ℝ,
            hermiteTensorEntry (embed A y) I ∂(_root_.gaussianPi m) =
          ∑ p : Fin (2 * s + 1),
            ((∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) -
              (if (Fin.tail I) p = I 0 then 1 else 0)) *
              (∫ y : Fin m → ℝ,
                hermiteTensorEntry (embed A y)
                  (Fin.removeNth p (Fin.tail I)) ∂(_root_.gaussianPi m)) := by
            simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
        _ = ∑ p : Fin (2 * s + 1),
            (-(θ (I 0) * θ ((Fin.tail I) p))) *
              (normalEvenHermiteCoeff s *
                ∏ j : Fin (2 * s),
                  θ ((Fin.removeNth p (Fin.tail I)) j)) := by
            apply Finset.sum_congr rfl
            intro p hp
            have hcov :
                (∑ a : Fin m, A a (I 0) * A a ((Fin.tail I) p)) -
                    (if (Fin.tail I) p = I 0 then 1 else 0) =
                  -(θ (I 0) * θ ((Fin.tail I) p)) := by
              simpa [eq_comm] using hentry (I 0) ((Fin.tail I) p)
            rw [hcov, hIH p]
        _ = ∑ p : Fin (2 * s + 1),
            -normalEvenHermiteCoeff s *
              (θ (I 0) * ∏ j : Fin (2 * s + 1), θ ((Fin.tail I) j)) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hterm p
        _ = -((2 * s + 1 : ℕ) : ℝ) * normalEvenHermiteCoeff s *
              (θ (I 0) * ∏ j : Fin (2 * s + 1), θ ((Fin.tail I) j)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            push_cast
            ring
        _ = normalEvenHermiteCoeff (s + 1) *
              ∏ j : Fin (2 * (s + 1)), θ (I j) := by
            rw [normalEvenHermiteCoeff, hprod_all]

set_option maxHeartbeats 2000000 in
/-- The pairing of a restricted degree-five Hermite entry with a target coordinate `y_a` on the
hyperplane with unit normal `θ`: `c₂ ∑_p A_{a,I_p} ∏_{j ≠ p} θ_{I_j}` with
`c₂ = normalEvenHermiteCoeff 2`. -/
lemma integral_hermiteTensorEntry_five_mul_coord_eq_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (I : Fin 5 → Fin n) (a : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I * y a
          ∂(_root_.gaussianPi m) =
      normalEvenHermiteCoeff 2 *
        ∑ p : Fin 5, A a (I p) *
          ∏ j : Fin 4, θ ((Fin.removeNth p I) j) := by
  classical
  have hpoly_mem : ∀ {t : ℕ} (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
        mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hentry_int : ∀ {t : ℕ} (J : Fin t → Fin n),
      Integrable (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J)
        (_root_.gaussianPi m) := by
    intro t J
    exact (hpoly_mem J).integrable (by norm_num)
  rw [integral_hermiteTensorEntry_restrict_mul_coord_gaussianIBP]
  have hpoint (y : Fin m → ℝ) :
      gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a =
        ∑ p : Fin 5, A a (I p) *
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) := by
    exact gradient_hermiteTensorEntry_restrict A I a y
  rw [show (fun y : Fin m → ℝ =>
      gradient' (fun z : Fin m → ℝ => hermiteTensorEntry (embed A z) I) y a) =
        (fun y : Fin m → ℝ =>
          ∑ p : Fin 5, A a (I p) *
            hermiteTensorEntry (embed A y) (Fin.removeNth p I)) by
      funext y
      exact hpoint y]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_const_mul,
      integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ 2]
    ring
  · intro p hp
    exact (hentry_int (Fin.removeNth p I)).const_mul _

set_option maxHeartbeats 2000000 in
/-- The level-one Hermite coefficients of the restriction of `f^{=5}` to the hyperplane with
unit normal `θ`, in terms of the degree-five barycenter. -/
lemma hermiteCoeff_one_restrictPoly_levelTruncMv_five_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a : Fin m) :
    hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 5 f)))
        (unitMultiIndex (n := m) a) =
      (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ I : Fin 5 → Fin n, barycenter 5 f I *
          (normalEvenHermiteCoeff 2 *
            ∑ p : Fin 5, A a (I p) *
              ∏ j : Fin 4, θ ((Fin.removeNth p I) j)) := by
  classical
  have hpoly_mem : ∀ {t : ℕ} (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun : (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
        mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hcoeff :
      hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 5 f)))
          (unitMultiIndex (n := m) a) =
        ∫ y : Fin m → ℝ,
          mvEval (restrictPoly A (levelTruncMv (n := n) 5 f)) y * y a
            ∂(_root_.gaussianPi m) := by
    unfold hermiteCoeff
    have hden :
        (∏ j : Fin m,
          Real.sqrt (((unitMultiIndex (n := m) a j).factorial : ℕ) : ℝ)) = 1 := by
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
      mvEval (tensorPolyOfBarycenter (barycenter 5 f)) (embed A y) * y a
        ∂(_root_.gaussianPi m)) = _
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (tensorPolyOfBarycenter (barycenter 5 f)) (embed A y) * y a) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (hermiteTensorEntry (embed A y) I * y a)) := by
    funext y
    rw [mvEval_tensorPolyOfBarycenter]
    calc
      ((Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n, barycenter 5 f I *
            hermiteTensorEntry (embed A y) I) * y a =
          (Nat.factorial 5 : ℝ)⁻¹ *
            ((∑ I : Fin 5 → Fin n, barycenter 5 f I *
              hermiteTensorEntry (embed A y) I) * y a) := by ring
      _ = (Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n,
            (barycenter 5 f I * hermiteTensorEntry (embed A y) I) * y a := by
              rw [Finset.sum_mul]
      _ = (Nat.factorial 5 : ℝ)⁻¹ * ∑ I : Fin 5 → Fin n,
          barycenter 5 f I *
            (hermiteTensorEntry (embed A y) I * y a) := by
            congr 1
            apply Finset.sum_congr rfl
            intro I hI
            ring
  rw [hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_five_mul_coord_eq_normal
      hmn A hA hθ hAθ]
  · intro I hI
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
    exact (hpoly_mem I).integrable_mul hcoord |>.const_mul _

set_option maxHeartbeats 1000000 in
/-- The level-one squared norm of the restriction of `f^{=5}` to the hyperplane with unit normal
`θ`. -/
lemma norm_sq_levelProjL2_one_restrictPoly_levelTruncMv_five_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 =
      ∑ a : Fin m,
        ((Nat.factorial 5 : ℝ)⁻¹ *
          ∑ I : Fin 5 → Fin n, barycenter 5 f I *
            (normalEvenHermiteCoeff 2 *
              ∑ p : Fin 5, A a (I p) *
                ∏ j : Fin 4, θ ((Fin.removeNth p I) j))) ^ 2 := by
  rw [norm_sq_levelProjL2_one_mvL2_eq_sum_unit_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hermiteCoeff_one_restrictPoly_levelTruncMv_five_of_normal
    hmn A hA hθ hAθ f a]

set_option maxHeartbeats 3000000 in
/-- The level-three squared norm of the restriction of `f^{=2s+3}` to the hyperplane with unit
normal `θ`, obtained by inserting `integral_hermiteTensorEntry_even_of_normal` for the remaining
Hermite factor of degree `2s`. -/
lemma norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 3) f)))‖ ^ 2 =
      (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ J : Fin 3 → Fin m,
          ((Nat.factorial (2 * s + 3) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 3) → Fin n, barycenter (2 * s + 3) f I *
              (∑ p : Fin (2 * s + 3), A (J 0) (I p) *
                (∑ q : Fin (2 * s + 2), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (2 * s + 1),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (normalEvenHermiteCoeff s *
                        ∏ j : Fin (2 * s),
                          θ ((Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I))) j)))))) ^ 2 := by
  have hgeneric :=
    norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_of_contraction
      (A := A) (f := f) (k := 2 * s)
  simp_rw [integral_hermiteTensorEntry_even_of_normal hmn A hA hθ hAθ s] at hgeneric
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgeneric

/-- The three entries of `I` picked out by a path `(p, q, r)`: entry `p` of `I`, then entry `q`
after removing `p`, then entry `r` after removing both. -/
def oddThreePathIndex {n s : ℕ}
    (I : Fin (2 * s + 3) → Fin n) (p : Fin (2 * s + 3))
    (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1)) : Fin 3 → Fin n :=
  Fin.cases (I p) (fun j : Fin 2 =>
    Fin.cases ((Fin.removeNth p I) q)
      (fun _ : Fin 1 => (Fin.removeNth q (Fin.removeNth p I)) r) j)

/-- The `2 * s` entries of `I` left after removing the path slots `p`, `q`, `r`. -/
def oddThreeResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 3) → Fin n) (p : Fin (2 * s + 3))
    (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1)) : Fin (2 * s) → Fin n :=
  Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))

/-- The degree-three tensor `K ↦ ∑_{I, p, q, r} b_I c_s P_pm(residual) [path = K]`, with
`c_s = normalEvenHermiteCoeff s` and `P_pm = evenPairProductOfProjTwo pm`.  Contracted with
`pm` and divided by `(2s + 3)!`, it gives the level-three coefficients of the restriction of a
degree-`2s+3` source (see `oddThreeProjectionForm`). -/
def oddThreePathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 3) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 3 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
    ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
      b I * normalEvenHermiteCoeff s *
        evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r) *
          (if oddThreePathIndex I p q r = K then 1 else 0)

/-- The index tuple obtained from residual entries `R` by inserting `K 2`, `K 1`, `K 0` at the
slots `r`, `q`, `p`; its path is `K` and its residual is `R`. -/
def oddThreeInsertedPathGeneral {n s : ℕ}
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1))
    (K : Fin 3 → Fin n) (R : Fin (2 * s) → Fin n) : Fin (2 * s + 3) → Fin n :=
  p.insertNth (K 0) (q.insertNth (K 1) (r.insertNth (K 2) R))

lemma oddThreeInsertedPathGeneral_path {n s : ℕ}
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1))
    (K : Fin 3 → Fin n) (R : Fin (2 * s) → Fin n) :
    oddThreePathIndex (s := s) (oddThreeInsertedPathGeneral p q r K R) p q r = K := by
  funext j
  fin_cases j <;>
    simp [oddThreePathIndex, oddThreeInsertedPathGeneral] <;> rfl

lemma oddThreeInsertedPathGeneral_residual {n s : ℕ}
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1))
    (K : Fin 3 → Fin n) (R : Fin (2 * s) → Fin n) :
    oddThreeResidualIndex (s := s) (oddThreeInsertedPathGeneral p q r K R) p q r = R := by
  simp [oddThreeResidualIndex, oddThreeInsertedPathGeneral]

/-- Reindexing `oddThreePathAggregate` by `oddThreeInsertedPathGeneral`: the sum over source
indices becomes a sum over paths and residual tuples. -/

lemma oddThreePathAggregate_eq_insertedPathGeneral
    {n s : ℕ} (b : (Fin (2 * s + 3) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 3 → Fin n) :
    oddThreePathAggregate b pm K =
      ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
        ∑ R : Fin (2 * s) → Fin n,
          b (oddThreeInsertedPathGeneral p q r K R) *
            (normalEvenHermiteCoeff s * evenPairProductOfProjTwo pm R) := by
  classical
  unfold oddThreePathAggregate
  have hsum (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2))
      (r : Fin (2 * s + 1)) (F : (Fin (2 * s + 3) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 3) → Fin n,
        F I * (if oddThreePathIndex (s := s) I p q r = K then 1 else 0)) =
        ∑ R : Fin (2 * s) → Fin n,
          F (oddThreeInsertedPathGeneral p q r K R) := by
    let t : Finset (Fin (2 * s + 3) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 3) → Fin n)).filter
        (fun I => oddThreePathIndex (s := s) I p q r = K)
    have hfilter :
        (∑ I ∈ t, F I) =
          ∑ I : Fin (2 * s + 3) → Fin n,
            F I * (if oddThreePathIndex (s := s) I p q r = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : oddThreePathIndex (s := s) I p q r = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s) → Fin n,
          F (oddThreeInsertedPathGeneral p q r K R)) = ∑ I ∈ t, F I := by
      refine Finset.sum_bij
        (fun R _ => oddThreeInsertedPathGeneral p q r K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [t, oddThreeInsertedPathGeneral_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have h := congrArg
          (fun I => oddThreeResidualIndex (s := s) I p q r) h
        simpa [oddThreeInsertedPathGeneral_residual] using h
      · intro I hI
        refine ⟨oddThreeResidualIndex (s := s) I p q r, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        have hpath1 :
            oddThreePathIndex (s := s) I p q r 1 = (Fin.removeNth p I) q := by
          simp only [oddThreePathIndex]
          rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
          simp only [Fin.cases_zero]
        have hpath2 :
            oddThreePathIndex (s := s) I p q r 2 =
              (Fin.removeNth q (Fin.removeNth p I)) r := by
          simp only [oddThreePathIndex]
          rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ,
            show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 3)
          simpa [oddThreePathIndex, oddThreeInsertedPathGeneral] using h0.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h1 := congrFun hpath (1 : Fin 3)
            rw [hpath1] at h1
            exact h1.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h2 := congrFun hpath (2 : Fin 3)
              rw [hpath2] at h2
              exact h2.symm
            · simp [oddThreeResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
        ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
          b I * normalEvenHermiteCoeff s *
            evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r) *
              (if oddThreePathIndex (s := s) I p q r = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 3), ∑ I : Fin (2 * s + 3) → Fin n,
        ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
          b I * normalEvenHermiteCoeff s *
            evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r) *
              (if oddThreePathIndex (s := s) I p q r = K then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
        ∑ I : Fin (2 * s + 3) → Fin n, ∑ r : Fin (2 * s + 1),
          b I * normalEvenHermiteCoeff s *
            evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r) *
              (if oddThreePathIndex (s := s) I p q r = K then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
        ∑ r : Fin (2 * s + 1), ∑ I : Fin (2 * s + 3) → Fin n,
          b I * normalEvenHermiteCoeff s *
            evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r) *
              (if oddThreePathIndex (s := s) I p q r = K then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
        ∑ r : Fin (2 * s + 1), ∑ R : Fin (2 * s) → Fin n,
          b (oddThreeInsertedPathGeneral p q r K R) *
            (normalEvenHermiteCoeff s * evenPairProductOfProjTwo pm R) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsum p q r (fun I =>
        b I * normalEvenHermiteCoeff s *
          evenPairProductOfProjTwo pm (oddThreeResidualIndex I p q r))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [oddThreeInsertedPathGeneral_residual]
      ring
/-- `oddThreeInsertedPathGeneral` for source degree five. -/

def oddThreeInsertedPath {n : ℕ} (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (R : Fin 2 → Fin n) : Fin 5 → Fin n :=
  p.insertNth (K 0) (q.insertNth (K 1) (r.insertNth (K 2) R))

lemma oddThreeInsertedPath_path {n : ℕ} (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (R : Fin 2 → Fin n) :
    oddThreePathIndex (s := 1) (oddThreeInsertedPath p q r K R) p q r = K := by
  funext j
  fin_cases j <;>
    simp [oddThreePathIndex, oddThreeInsertedPath] <;> rfl

lemma oddThreeInsertedPath_residual {n : ℕ} (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (R : Fin 2 → Fin n) :
    oddThreeResidualIndex (s := 1) (oddThreeInsertedPath p q r K R) p q r = R := by
  simp [oddThreeResidualIndex, oddThreeInsertedPath]

lemma comp_insertNth {α β : Type*} {n : ℕ} (f : α → β)
    (p : Fin (n + 1)) (x : α) (g : Fin n → α) :
    f ∘ (Fin.insertNth p x g) = Fin.insertNth p (f x) (f ∘ g) := by
  funext j
  induction j using Fin.succAboveCases p with
  | x => simp [Function.comp_apply]
  | p j => simp [Function.comp_apply]

/-- The slots `3, …, 2s + 2` of `Fin (2 * s + 3)`. -/
def oddThreeTailSlotGeneral {s : ℕ} : Fin (2 * s) → Fin (2 * s + 3) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 3 j)

/-- The slot map sending the path slots `p`, `q`, `r` to `0`, `1`, `2` and the residual slots to
`3, …, 2s + 2` in order. -/
def oddThreeTransportSlotGeneral {s : ℕ} (p : Fin (2 * s + 3))
    (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1)) :
    Fin (2 * s + 3) → Fin (2 * s + 3) :=
  @Fin.insertNth (2 * s + 2) (fun _ : Fin (2 * s + 3) => Fin (2 * s + 3)) p
    (0 : Fin (2 * s + 3))
    (@Fin.insertNth (2 * s + 1) (fun _ : Fin (2 * s + 2) => Fin (2 * s + 3)) q
      (1 : Fin (2 * s + 3))
      (@Fin.insertNth (2 * s) (fun _ : Fin (2 * s + 1) => Fin (2 * s + 3)) r
        (2 : Fin (2 * s + 3)) oddThreeTailSlotGeneral))

/-- The index tuple `(K 0, K 1, K 2, R)` with the path in the first three slots. -/
def oddThreeCanonicalPath {n s : ℕ} (K : Fin 3 → Fin n)
    (R : Fin (2 * s) → Fin n) : Fin (2 * s + 3) → Fin n :=
  (0 : Fin (2 * s + 3)).insertNth (K 0)
    ((0 : Fin (2 * s + 2)).insertNth (K 1)
      ((0 : Fin (2 * s + 1)).insertNth (K 2) R))

lemma insertNth_injective_of_injective {n m : ℕ} (p : Fin (n + 1))
    (x : Fin m) (g : Fin n → Fin m) (hg : Function.Injective g)
    (hx : ∀ i, g i ≠ x) :
    Function.Injective
      (@Fin.insertNth n (fun _ : Fin (n + 1) => Fin m) p x g) := by
  intro a b hab
  induction a using Fin.succAboveCases p with
  | x =>
      induction b using Fin.succAboveCases p with
      | x => rfl
      | p b =>
          exfalso
          apply hx b
          simpa using hab.symm
  | p a =>
      induction b using Fin.succAboveCases p with
      | x =>
          exfalso
          apply hx a
          simpa using hab
      | p b =>
          exact congrArg p.succAbove (hg (by simpa using hab))

lemma insertNth_ne_of_ne_of_ne {n m : ℕ} (p : Fin (n + 1))
    (x y : Fin m) (g : Fin n → Fin m) (hxy : x ≠ y)
    (hg : ∀ i, g i ≠ y) (j : Fin (n + 1)) :
    @Fin.insertNth n (fun _ : Fin (n + 1) => Fin m) p x g j ≠ y := by
  induction j using Fin.succAboveCases p with
  | x => simpa using hxy
  | p j => simpa using hg j

lemma oddThreeTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1)) :
    Function.Injective (oddThreeTransportSlotGeneral p q r) := by
  have htail : Function.Injective (oddThreeTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [oddThreeTailSlotGeneral] using hv
  have htail_ne_one (j : Fin (2 * s)) :
      oddThreeTailSlotGeneral (s := s) j ≠ (1 : Fin (2 * s + 3)) := by
    intro h
    have hv := congrArg Fin.val h
    simp [oddThreeTailSlotGeneral] at hv
  have htail_ne_two (j : Fin (2 * s)) :
      oddThreeTailSlotGeneral (s := s) j ≠ (2 : Fin (2 * s + 3)) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [oddThreeTailSlotGeneral, Fin.natAdd] at hv
    have hmod : 2 % (2 * s + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    omega
  have htwo_inj : Function.Injective
      (r.insertNth (2 : Fin (2 * s + 3))
        (oddThreeTailSlotGeneral (s := s))) :=
    insertNth_injective_of_injective r 2 oddThreeTailSlotGeneral htail htail_ne_two
  have htwo_ne_one (j : Fin (2 * s + 1)) :
      @Fin.insertNth (2 * s) (fun _ : Fin (2 * s + 1) => Fin (2 * s + 3)) r
          (2 : Fin (2 * s + 3)) (oddThreeTailSlotGeneral (s := s)) j ≠
        (1 : Fin (2 * s + 3)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s) (2 * s + 3) r
        (2 : Fin (2 * s + 3)) (1 : Fin (2 * s + 3))
        (oddThreeTailSlotGeneral (s := s))
        (by
          intro h
          have hv := congrArg Fin.val h
          have hmod : 2 % (2 * s + 3) = 2 := Nat.mod_eq_of_lt (by omega)
          norm_num [hmod] at hv)
        htail_ne_one j)
  have hone_inj : Function.Injective
      (q.insertNth (1 : Fin (2 * s + 3))
        (r.insertNth (2 : Fin (2 * s + 3))
          (oddThreeTailSlotGeneral (s := s)))) :=
    insertNth_injective_of_injective q 1
      (r.insertNth (2 : Fin (2 * s + 3))
        (oddThreeTailSlotGeneral (s := s))) htwo_inj htwo_ne_one
  have htwo_ne_zero (j : Fin (2 * s + 1)) :
      @Fin.insertNth (2 * s) (fun _ : Fin (2 * s + 1) => Fin (2 * s + 3)) r
          (2 : Fin (2 * s + 3)) (oddThreeTailSlotGeneral (s := s)) j ≠
        (0 : Fin (2 * s + 3)) := by
    induction j using Fin.succAboveCases r with
    | x =>
        intro h
        have hv := congrArg Fin.val h
        have hmod : 2 % (2 * s + 3) = 2 := Nat.mod_eq_of_lt (by omega)
        norm_num [hmod] at hv
    | p j =>
        intro h
        have hv := congrArg Fin.val h
        norm_num [oddThreeTailSlotGeneral, Fin.natAdd] at hv
  have hone_ne_zero (j : Fin (2 * s + 2)) :
      @Fin.insertNth (2 * s + 1) (fun _ : Fin (2 * s + 2) => Fin (2 * s + 3)) q
          (1 : Fin (2 * s + 3))
          (@Fin.insertNth (2 * s) (fun _ : Fin (2 * s + 1) => Fin (2 * s + 3)) r
            (2 : Fin (2 * s + 3)) (oddThreeTailSlotGeneral (s := s))) j ≠
        (0 : Fin (2 * s + 3)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 1) (2 * s + 3) q
        (1 : Fin (2 * s + 3)) (0 : Fin (2 * s + 3))
        (@Fin.insertNth (2 * s)
          (fun _ : Fin (2 * s + 1) => Fin (2 * s + 3)) r
          (2 : Fin (2 * s + 3)) (oddThreeTailSlotGeneral (s := s)))
        (by
          intro h
          have hv := congrArg Fin.val h
          norm_num at hv)
        htwo_ne_zero j)
  exact insertNth_injective_of_injective p 0
    (q.insertNth (1 : Fin (2 * s + 3))
      (r.insertNth (2 : Fin (2 * s + 3))
        (oddThreeTailSlotGeneral (s := s)))) hone_inj hone_ne_zero

lemma oddThreeInsertedPathGeneral_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1))
    (K : Fin 3 → Fin n) (R : Fin (2 * s) → Fin n) :
    oddThreeInsertedPathGeneral p q r K R =
      oddThreeCanonicalPath K R ∘ oddThreeTransportSlotGeneral p q r := by
  let S : Fin (2 * s + 3) → Fin n := oddThreeCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, oddThreeCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, oddThreeCanonicalPath]
  have h2 : S 2 = K 2 := by
    have h2key : (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) := by
      apply Fin.ext
      rfl
    dsimp [S, oddThreeCanonicalPath]
    have houter : (2 : Fin (2 * s + 3)) =
        (1 : Fin (2 * s + 2)).succ := by
      apply Fin.ext
      rfl
    have hmiddle : (1 : Fin (2 * s + 2)) =
        (0 : Fin (2 * s + 1)).succ := by
      apply Fin.ext
      rfl
    simp only [Fin.insertNth_zero']
    rw [houter, Fin.cons_succ, hmiddle, Fin.cons_succ]
    simp only [Fin.cons_zero, h2key]
  have htail_index (j : Fin (2 * s)) :
      oddThreeTailSlotGeneral (s := s) j = Fin.succ (Fin.succ (Fin.succ j)) := by
    apply Fin.ext
    simp [oddThreeTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ oddThreeTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, oddThreeCanonicalPath]
  have hcomp1 := comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (oddThreeTailSlotGeneral (s := s))))
  have hcomp2 := comp_insertNth S q 1
    (r.insertNth 2 (oddThreeTailSlotGeneral (s := s)))
  have hcomp3 := comp_insertNth S r 2 (oddThreeTailSlotGeneral (s := s))
  calc
    oddThreeInsertedPathGeneral p q r K R =
        p.insertNth (S 0) (q.insertNth (S 1)
          (r.insertNth (S 2) (S ∘ oddThreeTailSlotGeneral (s := s)))) := by
      simp [oddThreeInsertedPathGeneral, h0, h1, h2, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2 (oddThreeTailSlotGeneral (s := s)))) := by
      rw [hcomp1, hcomp2, hcomp3]
    _ = oddThreeCanonicalPath K R ∘ oddThreeTransportSlotGeneral p q r := by
      rfl

lemma barycenter_oddThreeInsertedPathGeneral_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 3)) (q : Fin (2 * s + 2)) (r : Fin (2 * s + 1))
    (K : Fin 3 → Fin n) (R : Fin (2 * s) → Fin n) :
    barycenter (2 * s + 3) f (oddThreeInsertedPathGeneral p q r K R) =
      barycenter (2 * s + 3) f (oddThreeCanonicalPath K R) := by
  rw [oddThreeInsertedPathGeneral_eq_canonical_comp]
  simpa [oddThreeTransportSlotGeneral,
    oddThreeTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (oddThreeTransportSlotGeneral p q r)
        (Finite.injective_iff_bijective.1
          (oddThreeTransportSlotGeneral_injective p q r)))
      f (oddThreeCanonicalPath K R))

lemma oddThreePathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 3 → Fin n) :
    oddThreePathAggregate (s := s) (barycenter (2 * s + 3) f) pm K =
      ((2 * s + 3) * (2 * s + 2) * (2 * s + 1) : ℝ) *
        ∑ R : Fin (2 * s) → Fin n,
          barycenter (2 * s + 3) f (oddThreeCanonicalPath K R) *
            (normalEvenHermiteCoeff s * evenPairProductOfProjTwo pm R) := by
  rw [oddThreePathAggregate_eq_insertedPathGeneral]
  simp_rw [barycenter_oddThreeInsertedPathGeneral_eq_canonical]
  let F : (Fin (2 * s) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 3) f (oddThreeCanonicalPath K R) *
      (normalEvenHermiteCoeff s * evenPairProductOfProjTwo pm R)
  change (∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
      ∑ r : Fin (2 * s + 1), ∑ R : Fin (2 * s) → Fin n, F R) =
    ((2 * s + 3) * (2 * s + 2) * (2 * s + 1) : ℝ) * ∑ R, F R
  calc
    (∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
        ∑ r : Fin (2 * s + 1), ∑ R : Fin (2 * s) → Fin n, F R) =
      ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
        ∑ R : Fin (2 * s) → Fin n, ∑ r : Fin (2 * s + 1), F R := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 3), ∑ R : Fin (2 * s) → Fin n,
        ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1), F R := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ R : Fin (2 * s) → Fin n, ∑ p : Fin (2 * s + 3),
        ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1), F R := by
      rw [Finset.sum_comm]
    _ = ((2 * s + 3) * (2 * s + 2) * (2 * s + 1) : ℝ) * ∑ R, F R := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast
      ring

/-- `oddThreeTransportSlotGeneral` for source degree five. -/
def oddThreeTransportSlot (p : Fin 5) (q : Fin 4) (r : Fin 3) : Fin 5 → Fin 5 :=
  p.insertNth 0 (q.insertNth 1 (r.insertNth 2
    (fun j : Fin 2 => Fin.natAdd 3 j)))

lemma oddThreeTransportSlot_injective (p : Fin 5) (q : Fin 4) (r : Fin 3) :
    Function.Injective (oddThreeTransportSlot p q r) := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> decide

/-- `oddThreeTransportSlot p q r` as a permutation of `Fin 5`. -/
noncomputable def oddThreeTransportSlotEquiv
    (p : Fin 5) (q : Fin 4) (r : Fin 3) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (oddThreeTransportSlot p q r)
    (Finite.injective_iff_bijective.1 (oddThreeTransportSlot_injective p q r))

lemma oddThreeInsertedPath_eq_source_comp_transportSlot {n : ℕ}
    (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (k : Fin n) :
    oddThreeInsertedPath p q r K (fun _ : Fin 2 => k) =
      sourceFiveIndex (K 0) (K 1) (K 2) k k ∘ oddThreeTransportSlot p q r := by
  let S : Fin 5 → Fin n := sourceFiveIndex (K 0) (K 1) (K 2) k k
  have h0 : S 0 = K 0 := by simp [S, sourceFiveIndex]
  have h1 : S 1 = K 1 := by simp [S, sourceFiveIndex]
  have h2 : S 2 = K 2 := by simp [S, sourceFiveIndex]
  have htail : S ∘ (fun j : Fin 2 => Fin.natAdd 3 j) =
      (fun _ : Fin 2 => k) := by
    funext j
    fin_cases j <;> simp [S, sourceFiveIndex]
  have hcomp1 := comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (fun j : Fin 2 => Fin.natAdd 3 j)))
  have hcomp2 := comp_insertNth S q 1
    (r.insertNth 2 (fun j : Fin 2 => Fin.natAdd 3 j))
  have hcomp3 := comp_insertNth S r 2
    (fun j : Fin 2 => Fin.natAdd 3 j)
  calc
    oddThreeInsertedPath p q r K (fun _ : Fin 2 => k) =
        p.insertNth (S 0) (q.insertNth (S 1)
          (r.insertNth (S 2) (S ∘ (fun j : Fin 2 => Fin.natAdd 3 j)))) := by
      simp [oddThreeInsertedPath, h0, h1, h2, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2
          (fun j : Fin 2 => Fin.natAdd 3 j))) := by
      rw [hcomp1, hcomp2, hcomp3]
    _ = sourceFiveIndex (K 0) (K 1) (K 2) k k ∘ oddThreeTransportSlot p q r := by
      rfl

lemma barycenter_oddThreeInsertedPath_diag_eq_source {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (k : Fin n) :
    barycenter 5 f (oddThreeInsertedPath p q r K (fun _ : Fin 2 => k)) =
      barycenter 5 f (sourceFiveIndex (K 0) (K 1) (K 2) k k) := by
  rw [oddThreeInsertedPath_eq_source_comp_transportSlot]
  simpa [oddThreeTransportSlotEquiv] using
    (barycenter_comp_perm (oddThreeTransportSlotEquiv p q r) f
      (sourceFiveIndex (K 0) (K 1) (K 2) k k))

lemma sum_barycenter_oddThreeInsertedPath_diag {n : ℕ}
    (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hhom : IsZeroHomogeneous f)
    (p : Fin 5) (q : Fin 4) (r : Fin 3) (K : Fin 3 → Fin n) :
    ∑ k : Fin n,
      barycenter 5 f (oddThreeInsertedPath p q r K (fun _ : Fin 2 => k)) =
      -3 * barycenter 3 f K := by
  calc
    (∑ k : Fin n,
        barycenter 5 f (oddThreeInsertedPath p q r K (fun _ : Fin 2 => k))) =
        ∑ k : Fin n,
          barycenter 5 f (sourceFiveIndex (K 0) (K 1) (K 2) k k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact barycenter_oddThreeInsertedPath_diag_eq_source f p q r K k
    _ = -3 * barycenter 3 f (sourceTripleIndex (K 0) (K 1) (K 2)) :=
      sum_barycenter_five_diag_source hn f hf hhom (K 0) (K 1) (K 2)
    _ = -3 * barycenter 3 f K := by
      congr 2
      funext j
      fin_cases j <;> rfl

/-- The index `(i, j) : Fin 2 → Fin n`. -/
def oddThreeResidualPair {n : ℕ} (i j : Fin n) : Fin 2 → Fin n :=
  Fin.cases i (fun _ : Fin 1 => j)

lemma oddThreeResidualPair_zero {n : ℕ} (i j : Fin n) :
    oddThreeResidualPair i j 0 = i := by
  rfl

lemma oddThreeResidualPair_one {n : ℕ} (i j : Fin n) :
    oddThreeResidualPair i j 1 = j := by
  rfl

lemma oddThreeInsertedPath_eq_sourcePair_comp_transportSlot {n : ℕ}
    (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (i j : Fin n) :
    oddThreeInsertedPath p q r K (oddThreeResidualPair i j) =
      sourceFiveIndex (K 0) (K 1) (K 2) i j ∘ oddThreeTransportSlot p q r := by
  let S : Fin 5 → Fin n := sourceFiveIndex (K 0) (K 1) (K 2) i j
  have h0 : S 0 = K 0 := by simp [S, sourceFiveIndex]
  have h1 : S 1 = K 1 := by simp [S, sourceFiveIndex]
  have h2 : S 2 = K 2 := by simp [S, sourceFiveIndex]
  have htail : S ∘ (fun j : Fin 2 => Fin.natAdd 3 j) =
      oddThreeResidualPair i j := by
    funext j
    fin_cases j
    · change S 3 = oddThreeResidualPair i j 0
      rw [oddThreeResidualPair_zero]
      simp [S, sourceFiveIndex]
    · change S 4 = oddThreeResidualPair i j 1
      rw [oddThreeResidualPair_one]
      simp [S, sourceFiveIndex]
  have hcomp1 := comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2 (fun j : Fin 2 => Fin.natAdd 3 j)))
  have hcomp2 := comp_insertNth S q 1
    (r.insertNth 2 (fun j : Fin 2 => Fin.natAdd 3 j))
  have hcomp3 := comp_insertNth S r 2
    (fun j : Fin 2 => Fin.natAdd 3 j)
  calc
    oddThreeInsertedPath p q r K (oddThreeResidualPair i j) =
        p.insertNth (S 0) (q.insertNth (S 1)
          (r.insertNth (S 2) (S ∘ (fun j : Fin 2 => Fin.natAdd 3 j)))) := by
      simp [oddThreeInsertedPath, h0, h1, h2, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2
          (fun j : Fin 2 => Fin.natAdd 3 j))) := by
      rw [hcomp1, hcomp2, hcomp3]
    _ = sourceFiveIndex (K 0) (K 1) (K 2) i j ∘ oddThreeTransportSlot p q r := by
      rfl

/-- For a target index `K`, the matrix `(i, j) ↦ ∑_{p,q,r} b₅(f)(path K inserted into (i, j))`;
the level-three coefficient for source degree five is the quadratic form of this matrix in the
normal `θ`. -/
noncomputable def residualPairMatrix {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 3 → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
    barycenter 5 f (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))

lemma residualPairMatrix_isSymm {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (K : Fin 3 → Fin n) : (residualPairMatrix f K).IsSymm := by
  have hidx (p : Fin 5) (q : Fin 4) (r : Fin 3) (i j : Fin n) :
      oddThreeInsertedPath p q r K (oddThreeResidualPair j i) =
        oddThreeInsertedPath p q r K (oddThreeResidualPair i j) ∘
          ((oddThreeTransportSlotEquiv p q r).trans (Equiv.swap 3 4)).trans
            (oddThreeTransportSlotEquiv p q r).symm := by
    let τ : Equiv.Perm (Fin 5) := oddThreeTransportSlotEquiv p q r
    change oddThreeInsertedPath p q r K (oddThreeResidualPair j i) =
      oddThreeInsertedPath p q r K (oddThreeResidualPair i j) ∘
        ((τ.trans (Equiv.swap 3 4)).trans τ.symm)
    rw [oddThreeInsertedPath_eq_sourcePair_comp_transportSlot,
      oddThreeInsertedPath_eq_sourcePair_comp_transportSlot]
    have hsource :
        sourceFiveIndex (K 0) (K 1) (K 2) j i =
          sourceFiveIndex (K 0) (K 1) (K 2) i j ∘ Equiv.swap 3 4 := by
      funext t
      fin_cases t <;> simp [sourceFiveIndex, Equiv.swap_apply_def]
    rw [hsource]
    funext t
    simp only [Function.comp_apply]
    have hτ (u : Fin 5) : oddThreeTransportSlot p q r u = τ u := by
      rfl
    rw [hτ, hτ]
    have hmap := Function.Injective.map_swap τ.injective (τ.symm 3) (τ.symm 4) t
    simpa [τ, Function.comp_apply] using
      congrArg (fun u : Fin 5 => sourceFiveIndex (K 0) (K 1) (K 2) i j u) hmap.symm
  apply Matrix.IsSymm.ext
  intro i j
  dsimp [residualPairMatrix]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  rw [hidx, barycenter_comp_perm]

lemma oddThreePathIndex_one {n : ℕ} (I : Fin 5 → Fin n) (p : Fin 5) (q : Fin 4) (r : Fin 3) :
    oddThreePathIndex (s := 1) I p q r 1 = (Fin.removeNth p I) q := by
  simp only [oddThreePathIndex]
  rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
  simp only [Fin.cases_zero]

lemma oddThreePathIndex_two {n : ℕ} (I : Fin 5 → Fin n) (p : Fin 5) (q : Fin 4) (r : Fin 3) :
    oddThreePathIndex (s := 1) I p q r 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
  simp only [oddThreePathIndex]
  rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]

lemma sum_oddThreePath_indicator_one {n : ℕ} (p : Fin 5) (q : Fin 4) (r : Fin 3)
    (K : Fin 3 → Fin n) (F : (Fin 5 → Fin n) → ℝ) :
    (∑ I : Fin 5 → Fin n, F I *
      (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0)) =
      ∑ R : Fin 2 → Fin n, F (oddThreeInsertedPath p q r K R) := by
  classical
  let s : Finset (Fin 5 → Fin n) :=
    (Finset.univ : Finset (Fin 5 → Fin n)).filter
      (fun I => oddThreePathIndex (s := 1) I p q r = K)
  have hfilter :
      (∑ I ∈ s, F I) =
        ∑ I : Fin 5 → Fin n, F I *
          (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h : oddThreePathIndex (s := 1) I p q r = K <;> simp [h]
  have hbij :
      (∑ R : Fin 2 → Fin n, F (oddThreeInsertedPath p q r K R)) = ∑ I ∈ s, F I := by
    refine Finset.sum_bij (fun R _ => oddThreeInsertedPath p q r K R) ?_ ?_ ?_ ?_
    · intro R hR
      simp [s, oddThreeInsertedPath_path]
    · intro R₁ hR₁ R₂ hR₂ h
      have h := congrArg (fun I => oddThreeResidualIndex (s := 1) I p q r) h
      simpa [oddThreeInsertedPath_residual] using h
    · intro I hI
      refine ⟨oddThreeResidualIndex (s := 1) I p q r, Finset.mem_univ _, ?_⟩
      have hpath := (Finset.mem_filter.1 hI).2
      apply (Fin.insertNth_eq_iff).2
      constructor
      · have h0 := congrFun hpath (0 : Fin 3)
        simpa [oddThreePathIndex, oddThreeInsertedPath] using h0.symm
      · apply (Fin.insertNth_eq_iff).2
        constructor
        · have h1 := congrFun hpath (1 : Fin 3)
          rw [oddThreePathIndex_one] at h1
          exact h1.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h2 := congrFun hpath (2 : Fin 3)
            rw [oddThreePathIndex_two] at h2
            exact h2.symm
          · simp [oddThreeResidualIndex]
    · intro R hR
      rfl
  rw [← hfilter, hbij]

lemma sum_sq_insertedPath {n : ℕ} (g : (Fin 5 → Fin n) → ℝ)
    (p : Fin 5) (q : Fin 4) (r : Fin 3) :
    ∑ K : Fin 3 → Fin n, ∑ R : Fin 2 → Fin n,
      (g (oddThreeInsertedPath p q r K R)) ^ 2 =
      ∑ I : Fin 5 → Fin n, (g I) ^ 2 := by
  calc
    (∑ K : Fin 3 → Fin n, ∑ R : Fin 2 → Fin n,
        (g (oddThreeInsertedPath p q r K R)) ^ 2) =
        ∑ K : Fin 3 → Fin n, ∑ I : Fin 5 → Fin n,
          (g I) ^ 2 *
            (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro K hK
      symm
      exact sum_oddThreePath_indicator_one p q r K (fun I => (g I) ^ 2)
    _ = ∑ I : Fin 5 → Fin n, (g I) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I hI
      simp

lemma sum_sq_path_cauchy (G : Fin 5 → Fin 4 → Fin 3 → ℝ) :
    (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, G p q r) ^ 2 ≤
      60 * ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, (G p q r) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset (Fin 5 × Fin 4 × Fin 3)))
    (fun _ : Fin 5 × Fin 4 × Fin 3 => (1 : ℝ))
    (fun t => G t.1 t.2.1 t.2.2)
  simpa [Fintype.sum_prod_type] using h

lemma sum_oddThreeResidualPair {n : ℕ} (G : (Fin 2 → Fin n) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, G (oddThreeResidualPair i j)) =
      ∑ R : Fin 2 → Fin n, G R := by
  have hbij : Function.Bijective
      (fun p : Fin n × Fin n => oddThreeResidualPair p.1 p.2) := by
    constructor
    · intro a b hab
      apply Prod.ext
      · have h := congrFun hab 0
        simpa [oddThreeResidualPair] using h
      · have h := congrFun hab 1
        change a.2 = b.2 at h
        exact h
    · intro R
      refine ⟨(R 0, R 1), ?_⟩
      funext u
      fin_cases u
      · exact oddThreeResidualPair_zero _ _
      · exact oddThreeResidualPair_one _ _
  have h := Fintype.sum_bijective
    (fun p : Fin n × Fin n => oddThreeResidualPair p.1 p.2)
    hbij
    (fun p : Fin n × Fin n => G (oddThreeResidualPair p.1 p.2))
    (fun R : Fin 2 → Fin n => G R) (fun p => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_prod_type] using h

lemma sum_sq_residualPairMatrix_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (residualPairMatrix f K i j) ^ 2) ≤
      3600 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 := by
  have hentry (K : Fin 3 → Fin n) (i j : Fin n) :
      (residualPairMatrix f K i j) ^ 2 ≤
        60 * ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
          (barycenter 5 f
            (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2 := by
    dsimp [residualPairMatrix]
    exact sum_sq_path_cauchy (fun p q r =>
      barycenter 5 f (oddThreeInsertedPath p q r K (oddThreeResidualPair i j)))
  have hfactor (c : ℝ) (G : (Fin 3 → Fin n) → Fin n → Fin n → ℝ) :
      (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, c * G K i j) =
        c * (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, G K i j) := by
    calc
      (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, c * G K i j) =
          ∑ K : Fin 3 → Fin n, ∑ i : Fin n, c * (∑ j : Fin n, G K i j) := by
            apply Finset.sum_congr rfl
            intro K hK
            apply Finset.sum_congr rfl
            intro i hi
            exact (Finset.mul_sum Finset.univ (fun j : Fin n => G K i j) c).symm
      _ = ∑ K : Fin 3 → Fin n, c * (∑ i : Fin n, ∑ j : Fin n, G K i j) := by
            apply Finset.sum_congr rfl
            intro K hK
            exact (Finset.mul_sum Finset.univ
              (fun i : Fin n => ∑ j : Fin n, G K i j) c).symm
      _ = c * (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, G K i j) := by
            exact (Finset.mul_sum Finset.univ
              (fun K : Fin 3 → Fin n => ∑ i : Fin n, ∑ j : Fin n, G K i j) c).symm
  have hmass :
      (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin 5,
        ∑ q : Fin 4, ∑ r : Fin 3,
          (barycenter 5 f
            (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2) =
        60 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 := by
    let F : (Fin 3 → Fin n) → Fin n → Fin n → Fin 5 → Fin 4 → Fin 3 → ℝ :=
      fun K i j p q r =>
        (barycenter 5 f
          (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2
    change (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, F K i j p q r) = _
    calc
      (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, F K i j p q r) =
          ∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ p : Fin 5,
            ∑ j : Fin n, ∑ q : Fin 4, ∑ r : Fin 3, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro K hK
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ K : Fin 3 → Fin n, ∑ p : Fin 5, ∑ i : Fin n,
            ∑ j : Fin n, ∑ q : Fin 4, ∑ r : Fin 3, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ K : Fin 3 → Fin n, ∑ i : Fin n,
            ∑ j : Fin n, ∑ q : Fin 4, ∑ r : Fin 3, F K i j p q r := by
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ K : Fin 3 → Fin n, ∑ i : Fin n,
            ∑ q : Fin 4, ∑ j : Fin n, ∑ r : Fin 3, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro K hK
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ K : Fin 3 → Fin n, ∑ q : Fin 4, ∑ i : Fin n,
            ∑ j : Fin n, ∑ r : Fin 3, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ K : Fin 3 → Fin n, ∑ i : Fin n,
            ∑ j : Fin n, ∑ r : Fin 3, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ K : Fin 3 → Fin n, ∑ i : Fin n,
            ∑ r : Fin 3, ∑ j : Fin n, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro K hK
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ K : Fin 3 → Fin n, ∑ r : Fin 3,
            ∑ i : Fin n, ∑ j : Fin n, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ K : Fin 3 → Fin n,
            ∑ i : Fin n, ∑ j : Fin n, F K i j p q r := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ K : Fin 3 → Fin n,
            ∑ R : Fin 2 → Fin n,
              (barycenter 5 f (oddThreeInsertedPath p q r K R)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro K hK
        rw [← sum_oddThreeResidualPair]
      _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
            ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        exact sum_sq_insertedPath (fun I => barycenter 5 f I) p q r
      _ = 60 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 := by
        simp; ring
  calc
    (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (residualPairMatrix f K i j) ^ 2) ≤
        ∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, 60 *
          (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
            (barycenter 5 f
              (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2) := by
      apply Finset.sum_le_sum
      intro K hK
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hentry K i j
    _ = 60 *
        (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin 5,
          ∑ q : Fin 4, ∑ r : Fin 3,
            (barycenter 5 f
              (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2) := by
      exact hfactor 60 (fun K i j => ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
        (barycenter 5 f
          (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) ^ 2)
    _ = 3600 * ∑ I : Fin 5 → Fin n, (barycenter 5 f I) ^ 2 := by
      rw [hmass]
      ring

lemma integral_sum_sq_oddThreeResidualPair {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (r : Fin n) :
    ∫ θ, ∑ K : Fin 3 → Fin n,
        (∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) ^ 2 ∂(sphereLaw n) =
      (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
        (2 * ∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (residualPairMatrix f K i j) ^ 2 +
          ∑ K : Fin 3 → Fin n,
            (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) := by
  classical
  have hsq (K : Fin 3 → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    let M : Matrix (Fin n) (Fin n) ℝ := residualPairMatrix f K
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) := by
      fun_prop
    refine integrable_of_ae_bound
      (C := (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2) hmeas ?_
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hterm (i j : Fin n) :
        ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
      rw [norm_mul, norm_mul]
      calc
        ‖M i j‖ * ‖θ i‖ * ‖θ j‖ ≤ ‖M i j‖ * 1 * ‖θ j‖ := by
          gcongr
          simpa [Real.norm_eq_abs] using hθ i
        _ ≤ ‖M i j‖ * 1 * 1 := by
          gcongr
          simpa [Real.norm_eq_abs] using hθ j
        _ = ‖M i j‖ := by ring
    have hnorm :
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
          ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
      calc
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
            ∑ i : Fin n, ‖∑ j : Fin n, M i j * θ i * θ j‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
          gcongr with i hi
          exact norm_sum_le _ _
    calc
      ‖(∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2‖ =
          ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ^ 2 := by
        rw [norm_pow]
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖) ^ 2 := by
        gcongr
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2 := by
        gcongr with i hi j hj
        exact hterm i j
  have hfactor (c : ℝ) (G : (Fin 3 → Fin n) → ℝ) :
      (∑ K : Fin 3 → Fin n, c * G K) = c * (∑ K : Fin 3 → Fin n, G K) := by
    exact (Finset.mul_sum Finset.univ G c).symm
  calc
    ∫ θ, ∑ K : Fin 3 → Fin n,
        (∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) ^ 2 ∂(sphereLaw n) =
        ∑ K : Fin 3 → Fin n, ∫ θ,
          (∑ i : Fin n, ∑ j : Fin n,
            residualPairMatrix f K i j * θ i * θ j) ^ 2
            ∂(sphereLaw n) := by
      rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
        (hf := fun K hK => hsq K)]
    _ = ∑ K : Fin 3 → Fin n,
          (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
            (2 * ∑ i : Fin n, ∑ j : Fin n,
              (residualPairMatrix f K i j) ^ 2 +
              (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [integral_sq_quadraticForm_sphereLaw hn
        (residualPairMatrix f K) (residualPairMatrix_isSymm f K) r]
    _ = (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (∑ K : Fin 3 → Fin n,
            (2 * ∑ i : Fin n, ∑ j : Fin n,
              (residualPairMatrix f K i j) ^ 2 +
              (∑ i : Fin n, residualPairMatrix f K i i) ^ 2)) := by
      exact hfactor _ (fun K =>
        2 * ∑ i : Fin n, ∑ j : Fin n,
          (residualPairMatrix f K i j) ^ 2 +
          (∑ i : Fin n, residualPairMatrix f K i i) ^ 2)
    _ = (∫ θ, θ r ^ 4 ∂(sphereLaw n)) / 3 *
          (2 * ∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (residualPairMatrix f K i j) ^ 2 +
            ∑ K : Fin 3 → Fin n,
              (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) := by
      congr 1
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]

lemma sum_residualPairMatrix_diag {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (K : Fin 3 → Fin n) :
    ∑ i : Fin n, residualPairMatrix f K i i =
      -180 * barycenter 3 f K := by
  have hdiag (i : Fin n) : oddThreeResidualPair i i =
      (fun _ : Fin 2 => i) := by
    funext u
    fin_cases u
    · exact oddThreeResidualPair_zero i i
    · exact oddThreeResidualPair_one i i
  calc
    (∑ i : Fin n, residualPairMatrix f K i i) =
        ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ i : Fin n,
          barycenter 5 f
            (oddThreeInsertedPath p q r K (oddThreeResidualPair i i)) := by
      dsimp [residualPairMatrix]
      calc
        (∑ i : Fin n, ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
            barycenter 5 f
              (oddThreeInsertedPath p q r K (oddThreeResidualPair i i))) =
            ∑ p : Fin 5, ∑ i : Fin n, ∑ q : Fin 4, ∑ r : Fin 3,
              barycenter 5 f
                (oddThreeInsertedPath p q r K (oddThreeResidualPair i i)) := by
          rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ i : Fin n, ∑ r : Fin 3,
              barycenter 5 f
                (oddThreeInsertedPath p q r K (oddThreeResidualPair i i)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ i : Fin n,
              barycenter 5 f
                (oddThreeInsertedPath p q r K (oddThreeResidualPair i i)) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ i : Fin n,
          barycenter 5 f
            (oddThreeInsertedPath p q r K (fun _ : Fin 2 => i)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro i hi
      rw [hdiag]
    _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
          (-3 * barycenter 3 f K) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      exact sum_barycenter_oddThreeInsertedPath_diag hn f hf hhom p q r K
    _ = -180 * barycenter 3 f K := by norm_num; ring

lemma integral_sum_sq_oddThreeResidualPair_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫ θ, ∑ K : Fin 3 → Fin n,
        (∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) ^ 2 ∂(sphereLaw n) ≤
      1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
  classical
  have htrace :
      (∑ K : Fin 3 → Fin n,
        (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) =
        32400 * hsNormSqBarycenter 3 f := by
    calc
      (∑ K : Fin 3 → Fin n,
        (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) =
          ∑ K : Fin 3 → Fin n, (-180 * barycenter 3 f K) ^ 2 := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [sum_residualPairMatrix_diag hn f hf hhom K]
      _ = ∑ K : Fin 3 → Fin n, 32400 * (barycenter 3 f K) ^ 2 := by
        apply Finset.sum_congr rfl
        intro K hK
        ring
      _ = 32400 * hsNormSqBarycenter 3 f := by
        exact (Finset.mul_sum Finset.univ
          (fun K : Fin 3 → Fin n => (barycenter 3 f K) ^ 2) 32400).symm
  have h5 : hsNormSqBarycenter 5 f ≤ 120 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 5 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 5) (hf.toLp f)
    calc
      (Nat.factorial 5 : ℝ) *
          ‖levelProjL2 (n := n) 5 (hf.toLp f)‖ ^ 2 =
          120 * ‖levelProjL2 (n := n) 5 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 120 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have h3 : hsNormSqBarycenter 3 f ≤ 6 * ‖hf.toLp f‖ ^ 2 := by
    rw [hsNormSqBarycenter_eq_factorial_mul_levelProj 3 f hf]
    have hproj := norm_sq_levelProjL2_le_norm_sq (n := n) (k := 3) (hf.toLp f)
    calc
      (Nat.factorial 3 : ℝ) *
          ‖levelProjL2 (n := n) 3 (hf.toLp f)‖ ^ 2 =
          6 * ‖levelProjL2 (n := n) 3 (hf.toLp f)‖ ^ 2 := by norm_num
      _ ≤ 6 * ‖hf.toLp f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hproj (by norm_num)
  have hmass :
      2 * (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (residualPairMatrix f K i j) ^ 2) +
        ∑ K : Fin 3 → Fin n,
          (∑ i : Fin n, residualPairMatrix f K i i) ^ 2 ≤
        1058400 * ‖hf.toLp f‖ ^ 2 := by
    rw [htrace]
    have hF :
        (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (residualPairMatrix f K i j) ^ 2) ≤
          3600 * hsNormSqBarycenter 5 f := by
      simpa [hsNormSqBarycenter] using sum_sq_residualPairMatrix_le f
    linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by
    positivity
  rw [integral_sum_sq_oddThreeResidualPair hn f r,
    integral_pow_four_sphereLaw hn r]
  calc
    (3 / ((n : ℝ) * ((n : ℝ) + 2))) / 3 *
        (2 * (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (residualPairMatrix f K i j) ^ 2) +
          ∑ K : Fin 3 → Fin n,
            (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) =
        (2 * (∑ K : Fin 3 → Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (residualPairMatrix f K i j) ^ 2) +
          ∑ K : Fin 3 → Fin n,
            (∑ i : Fin n, residualPairMatrix f K i i) ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
      field_simp
    _ ≤ (1058400 * ‖hf.toLp f‖ ^ 2) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
      exact div_le_div_of_nonneg_right hmass (le_of_lt hden)
    _ = 1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
      ring

lemma oddThreePathAggregate_one_eq_residual {n : ℕ}
    (b : (Fin 5 → Fin n) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 3 → Fin n) :
    oddThreePathAggregate (s := 1) b pm K =
      ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ R : Fin 2 → Fin n,
        b (oddThreeInsertedPath p q r K R) *
          (-(evenPairProductOfProjTwo (s := 1) pm R)) := by
  classical
  unfold oddThreePathAggregate
  have hc : normalEvenHermiteCoeff 1 = (-1 : ℝ) := by
    norm_num [normalEvenHermiteCoeff]
  rw [hc]
  calc
    (∑ I : Fin 5 → Fin n, ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
        b I * (-1) * evenPairProductOfProjTwo (s := 1) pm
          (oddThreeResidualIndex I p q r) *
          (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0)) =
        ∑ p : Fin 5, ∑ I : Fin 5 → Fin n, ∑ q : Fin 4, ∑ r : Fin 3,
          b I * (-1) * evenPairProductOfProjTwo (s := 1) pm
            (oddThreeResidualIndex I p q r) *
            (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ I : Fin 5 → Fin n, ∑ r : Fin 3,
          b I * (-1) * evenPairProductOfProjTwo (s := 1) pm
            (oddThreeResidualIndex I p q r) *
            (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ I : Fin 5 → Fin n,
          b I * (-1) * evenPairProductOfProjTwo (s := 1) pm
            (oddThreeResidualIndex I p q r) *
            (if oddThreePathIndex (s := 1) I p q r = K then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm]
    _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ R : Fin 2 → Fin n,
          b (oddThreeInsertedPath p q r K R) *
            (-(evenPairProductOfProjTwo (s := 1) pm R)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      have hsum := sum_oddThreePath_indicator_one p q r K
        (fun I : Fin 5 → Fin n =>
          b I * (-1) * evenPairProductOfProjTwo (s := 1) pm
            (oddThreeResidualIndex I p q r))
      rw [hsum]
      apply Finset.sum_congr rfl
      intro R hR
      rw [oddThreeInsertedPath_residual]
      ring

lemma oddThreePathAggregate_one_projPerp_eq_neg_residualPairQuadratic
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) (K : Fin 3 → Fin n) :
    oddThreePathAggregate (s := 1) (barycenter 5 f) (projPerpMatrix θ) K =
      -(∑ i : Fin n, ∑ j : Fin n,
        residualPairMatrix f K i j * θ i * θ j) := by
  classical
  rw [oddThreePathAggregate_one_eq_residual]
  have hprod (R : Fin 2 → Fin n) :
      evenPairProductOfProjTwo (s := 1) (projPerpMatrix θ) R =
        θ (R 0) * θ (R 1) := by
    rw [← prod_eq_evenPairProductOfProjTwo_projPerpMatrix (s := 1) θ R]
    simp [Fin.prod_univ_two]
  simp_rw [hprod]
  calc
    (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ R : Fin 2 → Fin n,
        barycenter 5 f (oddThreeInsertedPath p q r K R) *
          (-(θ (R 0) * θ (R 1)))) =
        -(∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ R : Fin 2 → Fin n,
          barycenter 5 f (oddThreeInsertedPath p q r K R) *
            (θ (R 0) * θ (R 1))) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    _ = -(∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
          barycenter 5 f
            (oddThreeInsertedPath p q r K (oddThreeResidualPair i j)) *
            (θ i * θ j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      rw [← sum_oddThreeResidualPair]
      simp only [oddThreeResidualPair_zero, oddThreeResidualPair_one]
    _ = -(∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) := by
      congr 1
      let F : Fin 5 → Fin 4 → Fin 3 → Fin n → Fin n → ℝ :=
        fun p q r i j =>
          barycenter 5 f
            (oddThreeInsertedPath p q r K (oddThreeResidualPair i j)) *
            (θ i * θ j)
      change (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
        ∑ i : Fin n, ∑ j : Fin n, F p q r i j) = _
      calc
        (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
            ∑ i : Fin n, ∑ j : Fin n, F p q r i j) =
            ∑ p : Fin 5, ∑ q : Fin 4, ∑ i : Fin n,
              ∑ r : Fin 3, ∑ j : Fin n, F p q r i j := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ q : Fin 4, ∑ i : Fin n,
              ∑ j : Fin n, ∑ r : Fin 3, F p q r i j := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ i : Fin n, ∑ q : Fin 4,
              ∑ j : Fin n, ∑ r : Fin 3, F p q r i j := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_comm]
        _ = ∑ p : Fin 5, ∑ i : Fin n, ∑ j : Fin n,
              ∑ q : Fin 4, ∑ r : Fin 3, F p q r i j := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ p : Fin 5, ∑ j : Fin n,
              ∑ q : Fin 4, ∑ r : Fin 3, F p q r i j := by
          rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin 5,
              ∑ q : Fin 4, ∑ r : Fin 3, F p q r i j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (∑ p : Fin 5, ∑ q : Fin 4, ∑ r : Fin 3,
                barycenter 5 f
                  (oddThreeInsertedPath p q r K (oddThreeResidualPair i j))) *
                (θ i * θ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          simp only [F]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_mul]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              residualPairMatrix f K i j * (θ i * θ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [residualPairMatrix]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              residualPairMatrix f K i j * θ i * θ j := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring

lemma sum_sq_oddThreePathAggregate_one_projPerp_eq_residualPairQuadratic
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (θ : Fin n → ℝ) :
    ∑ K : Fin 3 → Fin n,
        (oddThreePathAggregate (s := 1) (barycenter 5 f)
          (projPerpMatrix θ) K) ^ 2 =
      ∑ K : Fin 3 → Fin n, (∑ i : Fin n, ∑ j : Fin n,
        residualPairMatrix f K i j * θ i * θ j) ^ 2 := by
  apply Finset.sum_congr rfl
  intro K hK
  rw [oddThreePathAggregate_one_projPerp_eq_neg_residualPairQuadratic]
  ring

lemma bilinear_applyTensor_of_symmetric {k n : ℕ}
    (Pm : Matrix (Fin n) (Fin n) ℝ) (hPsym : Pm.transpose = Pm)
    (T : (Fin k → Fin n) → ℝ) :
    (∑ I : Fin k → Fin n, T I * applyTensor Pm T I) =
      ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
        T I * T I' * ∏ j : Fin k, Pm (I j) (I' j) := by
  classical
  unfold applyTensor
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro I' hI'
  have hsym (a b : Fin n) : Pm a b = Pm b a := by
    calc
      Pm a b = Pm.transpose b a := rfl
      _ = Pm b a := by rw [hPsym]
  rw [Finset.prod_congr rfl (fun j _ => hsym _ _)]
  ring

lemma sum_sq_applyTensor_le_of_symmetric_idempotent {k n : ℕ}
    (Pm : Matrix (Fin n) (Fin n) ℝ) (hPsym : Pm.transpose = Pm)
    (hPid : Pm * Pm = Pm) (T : (Fin k → Fin n) → ℝ) :
    ∑ K : Fin k → Fin n, (applyTensor Pm T K) ^ 2 ≤
      ∑ I : Fin k → Fin n, T I ^ 2 := by
  have hproj := norm_sq_applyTensor_of_symmetric_idempotent Pm hPsym hPid T
  have hbilin := bilinear_applyTensor_of_symmetric Pm hPsym T
  have hnon : 0 ≤ ∑ I : Fin k → Fin n,
      (T I - applyTensor Pm T I) ^ 2 :=
    Finset.sum_nonneg (fun I _ => sq_nonneg _)
  have hexpand :
      (∑ I : Fin k → Fin n, (T I - applyTensor Pm T I) ^ 2) =
        (∑ I : Fin k → Fin n, T I ^ 2) -
          2 * (∑ I : Fin k → Fin n, T I * applyTensor Pm T I) +
            ∑ I : Fin k → Fin n, (applyTensor Pm T I) ^ 2 := by
    calc
      (∑ I : Fin k → Fin n, (T I - applyTensor Pm T I) ^ 2) =
          ∑ I : Fin k → Fin n,
            (T I ^ 2 - 2 * (T I * applyTensor Pm T I) +
              (applyTensor Pm T I) ^ 2) := by
        apply Finset.sum_congr rfl
        intro I hI
        ring
      _ = (∑ I : Fin k → Fin n, T I ^ 2) -
          (∑ I : Fin k → Fin n, 2 * (T I * applyTensor Pm T I)) +
            ∑ I : Fin k → Fin n, (applyTensor Pm T I) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by
        rw [← Finset.mul_sum]
  rw [hexpand, hbilin] at hnon
  linarith [hproj]

/-- The level-three squared norm for source degree `2s + 3` as a function of `pm = Aᵀ A`:
`(1/3!) ∑_K ((1/(2s+3)!) (pm · oddThreePathAggregate b pm)_K)²`. -/
def oddThreeProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 3) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Nat.factorial 3 : ℝ)⁻¹ *
    ∑ K : Fin 3 → Fin n,
      ((Nat.factorial (2 * s + 3) : ℝ)⁻¹ *
        applyTensor pm (oddThreePathAggregate b pm) K) ^ 2

set_option maxHeartbeats 3000000 in
lemma oddThreeProjectionForm_projPerp_le_aggregate
    {n s : ℕ} (b : (Fin (2 * s + 3) → Fin n) → ℝ) (θ : Fin n → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    oddThreeProjectionForm (s := s) b (projPerpMatrix θ) ≤
      (Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * s + 3) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 3 → Fin n,
          (oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
  classical
  have happly := sum_sq_applyTensor_le_of_symmetric_idempotent
    (projPerpMatrix θ) (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)
    (oddThreePathAggregate (s := s) b (projPerpMatrix θ))
  let c : ℝ := (Nat.factorial (2 * s + 3) : ℝ)⁻¹
  have hscaled :
      ∑ K : Fin 3 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddThreePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
        ∑ K : Fin 3 → Fin n,
          (c * oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
    calc
      ∑ K : Fin 3 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddThreePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 =
          c ^ 2 * ∑ K : Fin 3 → Fin n,
            (applyTensor (projPerpMatrix θ)
              (oddThreePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
      _ ≤ c ^ 2 * ∑ K : Fin 3 → Fin n,
          (oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left happly (sq_nonneg c)
      _ = ∑ K : Fin 3 → Fin n,
          (c * oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        simp only [mul_pow]
        rw [Finset.mul_sum]
  unfold oddThreeProjectionForm
  calc
    (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ K : Fin 3 → Fin n,
          ((Nat.factorial (2 * s + 3) : ℝ)⁻¹ *
            applyTensor (projPerpMatrix θ)
              (oddThreePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 ≤
      (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ K : Fin 3 → Fin n,
          (c * applyTensor (projPerpMatrix θ)
            (oddThreePathAggregate (s := s) b (projPerpMatrix θ)) K) ^ 2 := by
        rfl
    _ ≤ (Nat.factorial 3 : ℝ)⁻¹ *
        ∑ K : Fin 3 → Fin n,
          (c * oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial (2 * s + 3) : ℝ)⁻¹ ^ 2 *
        ∑ K : Fin 3 → Fin n,
          (oddThreePathAggregate (s := s) b (projPerpMatrix θ) K) ^ 2 := by
        dsimp [c]
        simp only [mul_pow]
        rw [← Finset.mul_sum]
        ring

lemma oddThreePathAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 3) → Fin n) → ℝ)
    {θ : Fin n → ℝ} (hpm : A.transpose * A = projPerpMatrix θ)
    (J : Fin 3 → Fin m) :
    ∑ I : Fin (2 * s + 3) → Fin n, b I *
      (∑ p : Fin (2 * s + 3), A (J 0) (I p) *
        (∑ q : Fin (2 * s + 2), A (J 1) ((Fin.removeNth p I) q) *
          (∑ r : Fin (2 * s + 1),
            A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (normalEvenHermiteCoeff s *
                ∏ j : Fin (2 * s),
                  θ ((Fin.removeNth r
                    (Fin.removeNth q (Fin.removeNth p I))) j))))) =
      applyRectTensor A (oddThreePathAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor oddThreePathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 3 → Fin n) → (Fin (2 * s + 3) → Fin n) →
      Fin (2 * s + 3) → Fin (2 * s + 2) → Fin (2 * s + 1) → ℝ :=
    fun K I p q r =>
      (b I * normalEvenHermiteCoeff s *
          evenPairProductOfProjTwo (A.transpose * A)
            (oddThreeResidualIndex I p q r) *
        (if oddThreePathIndex I p q r = K then 1 else 0)) *
        ∏ j : Fin 3, A (J j) (K j)
  change _ = ∑ K, ∑ I, ∑ p, ∑ q, ∑ r, G K I p q r
  have hswap :
      (∑ K : Fin 3 → Fin n, ∑ I : Fin (2 * s + 3) → Fin n,
        ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
          ∑ r : Fin (2 * s + 1), G K I p q r) =
        ∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
          ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
            ∑ K : Fin 3 → Fin n, G K I p q r := by
    calc
      _ = ∑ I : Fin (2 * s + 3) → Fin n, ∑ K : Fin 3 → Fin n,
          ∑ p : Fin (2 * s + 3), ∑ q : Fin (2 * s + 2),
            ∑ r : Fin (2 * s + 1), G K I p q r := by
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
          ∑ K : Fin 3 → Fin n, ∑ q : Fin (2 * s + 2),
            ∑ r : Fin (2 * s + 1), G K I p q r := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
          ∑ q : Fin (2 * s + 2), ∑ K : Fin 3 → Fin n,
            ∑ r : Fin (2 * s + 1), G K I p q r := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 3) → Fin n, ∑ p : Fin (2 * s + 3),
          ∑ q : Fin (2 * s + 2), ∑ r : Fin (2 * s + 1),
            ∑ K : Fin 3 → Fin n, G K I p q r := by
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have htheta :
      ∏ j : Fin (2 * s),
          θ ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) j) =
        evenPairProductOfProjTwo (A.transpose * A)
          (oddThreeResidualIndex I p q r) := by
    calc
      _ = evenPairProductOfProjTwo (projPerpMatrix θ)
          (oddThreeResidualIndex I p q r) :=
        prod_eq_evenPairProductOfProjTwo_projPerpMatrix θ _
      _ = _ := by rw [hpm]
  calc
    _ = (b I * normalEvenHermiteCoeff s *
          evenPairProductOfProjTwo (A.transpose * A)
            (oddThreeResidualIndex I p q r)) *
        ∏ j : Fin 3, A (J j) (oddThreePathIndex I p q r j) := by
      rw [htheta]
      simp [Fin.prod_univ_succ, oddThreePathIndex]
      ring
    _ = ∑ K : Fin 3 → Fin n, G K I p q r := by
      dsimp [G]
      symm
      calc
        _ = ∑ K : Fin 3 → Fin n,
            ((b I * normalEvenHermiteCoeff s *
                evenPairProductOfProjTwo (A.transpose * A)
                  (oddThreeResidualIndex I p q r)) *
              (if oddThreePathIndex I p q r = K then 1 else 0)) *
                ∏ j : Fin 3, A (J j) (K j) := by
          apply Finset.sum_congr rfl
          intro K hK
          ring
        _ = _ := by
          simp

lemma measurable_oddThreeProjectionForm {n s : ℕ}
    (b : (Fin (2 * s + 3) → Fin n) → ℝ) :
    Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      oddThreeProjectionForm b pm) := by
  classical
  have heven (I : Fin (2 * s) → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        evenPairProductOfProjTwo pm I) := by
    unfold evenPairProductOfProjTwo evenPairProductOfProj
    apply Finset.measurable_prod
    intro q hq
    exact measurable_const.sub (measurable_matrix_entry _ _)
  have hagg (K : Fin 3 → Fin n) :
      Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        oddThreePathAggregate b pm K) := by
    unfold oddThreePathAggregate
    apply Finset.measurable_sum
    intro I hI
    apply Finset.measurable_sum
    intro p hp
    apply Finset.measurable_sum
    intro q hq
    apply Finset.measurable_sum
    intro r hr
    have hind : Measurable (fun _ : Matrix (Fin n) (Fin n) ℝ =>
        if oddThreePathIndex I p q r = K then (1 : ℝ) else 0) := measurable_const
    exact ((measurable_const.mul measurable_const).mul
      (heven (oddThreeResidualIndex I p q r))).mul hind
  unfold oddThreeProjectionForm
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro K hK
  have happly : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
      applyTensor pm (oddThreePathAggregate b pm) K) := by
    unfold applyTensor
    apply Finset.measurable_sum
    intro I hI
    have hprod : Measurable (fun pm : Matrix (Fin n) (Fin n) ℝ =>
        ∏ j : Fin 3, pm (I j) (K j)) := by
      apply Finset.measurable_prod
      intro j hj
      exact measurable_matrix_entry _ _
    exact (hagg I).mul hprod
  exact (measurable_const.mul happly).pow_const 2

set_option maxHeartbeats 3000000 in
lemma norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal_eq_projectionForm
    {m n : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (s : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 3) f)))‖ ^ 2 =
      oddThreeProjectionForm (barycenter (2 * s + 3) f) (A.transpose * A) := by
  have hgeneric :=
    norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal
      (A := A) (f := f) hmn hA hθ hAθ s
  have hpm : A.transpose * A = projPerpMatrix θ :=
    transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ
  simp_rw [oddThreePathAggregate_applyRectTensor (A := A)
    (b := barycenter (2 * s + 3) f) hpm] at hgeneric
  rw [hgeneric]
  unfold oddThreeProjectionForm
  simp only [mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]

/-- For source degree `2s + 3`, the expected level-three squared norm of the restriction under
a uniform hyperplane frame law equals the sphere integral of `oddThreeProjectionForm` at
`1 - θθᵀ`. -/
theorem lintegral_levelProjL2_three_odd_frame_eq_sphere {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (s : ℕ) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 3) f)))‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (barycenter (2 * s + 3) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) := by
  have hmeas : Measurable (fun Pm : Matrix (Fin n) (Fin n) ℝ =>
      ENNReal.ofReal (oddThreeProjectionForm (barycenter (2 * s + 3) f) Pm)) :=
    (measurable_oddThreeProjectionForm (barycenter (2 * s + 3) f)).ennreal_ofReal
  have hae : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) 3
            (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 3) f)))‖ ^ 2) =
        ENNReal.ofReal (oddThreeProjectionForm (barycenter (2 * s + 3) f)
          (A.transpose * A)) := by
    filter_upwards [hν.coisometry] with A hA
    obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
    rw [norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal_eq_projectionForm
      hmn A hA hθ hAθ s f]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) (2 * s + 3) f)))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (oddThreeProjectionForm (barycenter (2 * s + 3) f)
          (A.transpose * A)) ∂ν := lintegral_congr_ae hae
    _ = ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (barycenter (2 * s + 3) f)
          (projPerpMatrix θ)) ∂(sphereLaw n) :=
      lintegral_comp_transpose_mul_self hmn ν hν hmeas

set_option maxHeartbeats 3000000 in
/-- For `0`-homogeneous `f`, the sphere integral of the level-three projection form for source
degree five is at most `(1/3!) (1/5!)² · 1058400 / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_oddThreeProjectionForm_one_sphere_le {n : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (r : Fin n) :
    ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (s := 1) (barycenter 5 f) (projPerpMatrix θ))
      ∂(sphereLaw n) ≤
      ENNReal.ofReal
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial 5 : ℝ)⁻¹ ^ 2 *
          (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
  classical
  let c : ℝ := (Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial 5 : ℝ)⁻¹ ^ 2
  let g : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ K : Fin 3 → Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        residualPairMatrix f K i j * θ i * θ j) ^ 2
  have hsq (K : Fin 3 → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n,
          residualPairMatrix f K i j * θ i * θ j) ^ 2)
        (sphereLaw n) := by
    let M : Matrix (Fin n) (Fin n) ℝ := residualPairMatrix f K
    have hmeas : Measurable (fun θ : Fin n → ℝ =>
        (∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2) := by
      fun_prop
    refine integrable_of_ae_bound
      (C := (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2) hmeas ?_
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hterm (i j : Fin n) :
        ‖M i j * θ i * θ j‖ ≤ ‖M i j‖ := by
      rw [norm_mul, norm_mul]
      calc
        ‖M i j‖ * ‖θ i‖ * ‖θ j‖ ≤ ‖M i j‖ * 1 * ‖θ j‖ := by
          gcongr
          simpa [Real.norm_eq_abs] using hθ i
        _ ≤ ‖M i j‖ * 1 * 1 := by
          gcongr
          simpa [Real.norm_eq_abs] using hθ j
        _ = ‖M i j‖ := by ring
    have hnorm :
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
          ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
      calc
        ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ≤
            ∑ i : Fin n, ‖∑ j : Fin n, M i j * θ i * θ j‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖ := by
          gcongr with i hi
          exact norm_sum_le _ _
    calc
      ‖(∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j) ^ 2‖ =
          ‖∑ i : Fin n, ∑ j : Fin n, M i j * θ i * θ j‖ ^ 2 := by
        rw [norm_pow]
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j * θ i * θ j‖) ^ 2 := by
        gcongr
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) ^ 2 := by
        gcongr with i hi j hj
        exact hterm i j
  have hg : Integrable g (sphereLaw n) := by
    unfold g
    apply MeasureTheory.integrable_finsetSum Finset.univ
    intro K hK
    exact hsq K
  have hcg : Integrable (fun θ => c * g θ) (sphereLaw n) := hg.const_mul c
  have hcg_nonneg : 0 ≤ᵐ[(sphereLaw n)] fun θ => c * g θ := by
    filter_upwards [] with θ
    dsimp [c, g]
    positivity
  have hpoint :
      (fun θ : Fin n → ℝ =>
        ENNReal.ofReal
          (oddThreeProjectionForm (s := 1) (barycenter 5 f)
            (projPerpMatrix θ))) ≤ᵐ[(sphereLaw n)]
      (fun θ => ENNReal.ofReal (c * g θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, g]
    have hform := oddThreeProjectionForm_projPerp_le_aggregate (s := 1)
      (barycenter 5 f) θ hθ
    rw [sum_sq_oddThreePathAggregate_one_projPerp_eq_residualPairQuadratic] at hform
    exact hform
  have hagg : c * ∫ θ, g θ ∂(sphereLaw n) ≤
      c * (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left
    · simpa [g] using
        (integral_sum_sq_oddThreeResidualPair_le hn f hf hhom r)
    · dsimp [c]
      positivity
  calc
    ∫⁻ θ, ENNReal.ofReal
        (oddThreeProjectionForm (s := 1) (barycenter 5 f)
          (projPerpMatrix θ)) ∂(sphereLaw n) ≤
      ∫⁻ θ, ENNReal.ofReal (c * g θ) ∂(sphereLaw n) :=
        MeasureTheory.lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (∫ θ, c * g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcg hcg_nonneg]
    _ = ENNReal.ofReal (c * ∫ θ, g θ ∂(sphereLaw n)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ ENNReal.ofReal
        (c * (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) :=
      ENNReal.ofReal_le_ofReal hagg
    _ = ENNReal.ofReal
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial 5 : ℝ)⁻¹ ^ 2 *
          (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
      congr 1

/-- TR20-093 §6, source degree five, target level three: under a uniform hyperplane frame law
and for `0`-homogeneous `f ∈ L²(γ_n)`, the expected value of `‖((f^{=5})|_V)^{=3}‖²` is at most
`(1/3!) (1/5!)² · 1058400 / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_levelProjL2_three_odd_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        ((Nat.factorial 3 : ℝ)⁻¹ * (Nat.factorial 5 : ℝ)⁻¹ ^ 2 *
          (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) := by
  have hn : 0 < n := by omega
  rw [lintegral_levelProjL2_three_odd_frame_eq_sphere hmn ν hν f 1]
  exact lintegral_oddThreeProjectionForm_one_sphere_le hn f hf hhom ⟨0, hn⟩

end
end UniqueGames.EldanMoshkovitz
