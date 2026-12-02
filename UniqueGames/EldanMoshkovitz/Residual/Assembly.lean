import UniqueGames.EldanMoshkovitz.Residual.Frame
import UniqueGames.EldanMoshkovitz.Radial.Argument

/-!
# Scalar coordinate assembly for the canonical residual frame

This file carries out the scalar substitution of §6.3 of Eldan–Moshkovitz before any Hermite
coefficient or Gaussian integral is formed.  The residual coordinates are ordered as
`(Γ₃, Γ₁, Γ₂)`, while the first two physical coordinates are the rotated active/normal pair.
The lemmas write the radial polynomial model in the rotated frame with the radial denominator
unexpanded and the affine numerator `s z_N + a z_{N+1}` of the paper, and then substitute these
identities into the hyperplane and full-Gaussian source integrals of equations (20) and (21).
-/

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

lemma gammaNorm_sq (N : ℕ) (y : Fin N → ℝ) :
    gammaNorm y ^ 2 = ∑ i : Fin N, y i ^ 2 := by
  rw [gammaNorm]
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq]

lemma canonicalResidual_dotProduct_eq (N : ℕ) (z : Fin (N + 1 + 1) → ℝ) :
    z ⬝ᵥ z =
      z (Fin.castSucc (Fin.last N)) ^ 2 +
        z (Fin.last (N + 1)) ^ 2 +
        gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2 := by
  rw [dotProduct]
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  rw [gammaNorm_sq]
  simp [pow_two]
  ring

lemma canonicalResidual_dotProduct_eq_of_normal_zero
    (N : ℕ) (z : Fin (N + 1 + 1) → ℝ)
    (hz : z (Fin.last (N + 1)) = 0) :
    z ⬝ᵥ z =
      z (Fin.castSucc (Fin.last N)) ^ 2 +
        gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2 := by
  rw [canonicalResidual_dotProduct_eq]
  simp [hz]

lemma canonicalResidualFrame_isCoIsometry_of_sqrt
    (N : ℕ) (a : ℝ) (ha : a ^ 2 ≤ 1) :
    IsCoIsometry
      (canonicalResidualFrame N a (Real.sqrt (1 - a ^ 2))) := by
  apply canonicalResidualFrame_isCoIsometry
  have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
  rw [Real.sq_sqrt hnonneg]
  ring

lemma canonicalResidualFrame_radialPolynomialFunction
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (z : Fin (N + 1 + 1) → ℝ) :
    radialPolynomialFunction p 0 (canonicalResidualFrame N a s *ᵥ z) =
      p.eval
        ((s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) /
          Real.sqrt
            ((z (Fin.castSucc (Fin.last N)) ^ 2 + z (Fin.last (N + 1)) ^ 2 +
                gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2) /
              ((N : ℝ) + 2))) := by
  unfold radialPolynomialFunction
  rw [radialPolynomialArgument_eq_div (by omega) 0
    (canonicalResidualFrame N a s *ᵥ z)]
  rw [canonicalResidualFrame_mulVec_zero]
  rw [dotProduct_mulVec_mulVec (canonicalResidualFrame_isCoIsometry N a s hs) z z]
  rw [canonicalResidual_dotProduct_eq]
  have hdim : ((N + 1 + 1 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  rw [hdim]

lemma canonicalResidualFrame_radialPolynomialFunction_of_normal_zero
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (z : Fin (N + 1 + 1) → ℝ)
    (hz : z (Fin.last (N + 1)) = 0) :
    radialPolynomialFunction p 0 (canonicalResidualFrame N a s *ᵥ z) =
      p.eval
        ((s * z (Fin.castSucc (Fin.last N))) /
          Real.sqrt
            ((z (Fin.castSucc (Fin.last N)) ^ 2 +
                gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2) /
              ((N : ℝ) + 2))) := by
  rw [canonicalResidualFrame_radialPolynomialFunction N p a s hs z]
  rw [hz]
  ring_nf

/-! ## The same rotation in residual-function coordinate order

The residual functions use `(Γ₃, Γ₁, W)` as their coordinate order, with the polynomial argument
in the last slot.  The following frame is the same two-dimensional rotation as above, with the
first two physical coordinates exchanged so that its last coordinate is `W`. -/

/-- The `j`-th column of `canonicalResidualAffineFrame`: the last column is
`s e_N + a e_{N+1}`, column `N` is `-a e_N + s e_{N+1}`, and column `i < N` is `e_i`. -/
def canonicalResidualAffineFrameColumn (N : ℕ) (a s : ℝ) (j : Fin (N + 1 + 1)) :
    Fin (N + 1 + 1) → ℝ :=
  Fin.lastCases
    (s • Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) +
      a • Pi.single (Fin.last (N + 1)) (1 : ℝ))
    (fun j' =>
      Fin.lastCases
        ((-a) • Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) +
          s • Pi.single (Fin.last (N + 1)) (1 : ℝ))
        (fun i => Pi.single (Fin.castSucc (Fin.castSucc i)) (1 : ℝ)) j') j

/-- The rotation by the angle with cosine `s` and sine `a` in the plane of the last two
coordinates, written in residual coordinate order; it is a co-isometry when `a² + s² = 1`. -/
def canonicalResidualAffineFrame (N : ℕ) (a s : ℝ) :
    Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
  Matrix.of fun i j => canonicalResidualAffineFrameColumn N a s j i

@[simp]
lemma canonicalResidualAffineFrameColumn_last (N : ℕ) (a s : ℝ) :
    canonicalResidualAffineFrameColumn N a s (Fin.last (N + 1)) =
      s • Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) +
        a • Pi.single (Fin.last (N + 1)) (1 : ℝ) := by
  simp [canonicalResidualAffineFrameColumn]

@[simp]
lemma canonicalResidualAffineFrameColumn_active (N : ℕ) (a s : ℝ) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.last N)) =
      (-a) • Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) +
        s • Pi.single (Fin.last (N + 1)) (1 : ℝ) := by
  simp [canonicalResidualAffineFrameColumn]

@[simp]
lemma canonicalResidualAffineFrameColumn_tail (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i)) =
      Pi.single (Fin.castSucc (Fin.castSucc i)) (1 : ℝ) := by
  simp [canonicalResidualAffineFrameColumn]

lemma canonicalResidualAffineTailIndex_ne_active (N : ℕ) (i : Fin N) :
    Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.last N) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  have hi : i.val < N := i.isLt
  omega

lemma canonicalResidualAffineTailIndex_ne_last (N : ℕ) (i : Fin N) :
    Fin.castSucc (Fin.castSucc i) ≠ Fin.last (N + 1) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  have hi : i.val < N := i.isLt
  omega

lemma canonicalResidualAffineFrameColumn_last_norm (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    canonicalResidualAffineFrameColumn N a s (Fin.last (N + 1))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.last (N + 1)) = 1 := by
  simp only [canonicalResidualAffineFrameColumn_last, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_single_one]
  norm_num
  nlinarith

lemma canonicalResidualAffineFrameColumn_active_norm (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.last N))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.last N)) = 1 := by
  simp only [canonicalResidualAffineFrameColumn_active, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_single_one]
  norm_num
  nlinarith

lemma canonicalResidualAffineFrameColumn_last_dot_active (N : ℕ) (a s : ℝ) :
    canonicalResidualAffineFrameColumn N a s (Fin.last (N + 1))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.last N)) = 0 := by
  rw [canonicalResidualAffineFrameColumn_last, canonicalResidualAffineFrameColumn_active]
  simp [Pi.smul_apply, Pi.add_apply]
  ring

lemma canonicalResidualAffineFrameColumn_tail_norm (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i)) = 1 := by
  rw [canonicalResidualAffineFrameColumn_tail]
  exact dotProduct_self_single_one _

lemma canonicalResidualAffineFrameColumn_tail_dot_tail (N : ℕ) (a s : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc j)) = 0 := by
  rw [canonicalResidualAffineFrameColumn_tail, canonicalResidualAffineFrameColumn_tail]
  rw [single_dotProduct_one]
  have htail : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.castSucc j) := by
    intro h
    apply hij
    apply Fin.ext
    simpa using congrArg Fin.val h
  simp [htail]

lemma canonicalResidualAffineFrameColumn_tail_dot_active (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.last N)) = 0 := by
  rw [canonicalResidualAffineFrameColumn_tail, canonicalResidualAffineFrameColumn_active]
  rw [single_dotProduct_one]
  simp [Pi.smul_apply, Pi.add_apply]

lemma canonicalResidualAffineFrameColumn_tail_dot_last (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualAffineFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualAffineFrameColumn N a s (Fin.last (N + 1)) = 0 := by
  rw [canonicalResidualAffineFrameColumn_tail, canonicalResidualAffineFrameColumn_last]
  rw [single_dotProduct_one]
  simp [Pi.smul_apply, Pi.add_apply]

lemma canonicalResidualAffineFrameColumn_dot_self (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (j : Fin (N + 1 + 1)) :
    canonicalResidualAffineFrameColumn N a s j ⬝ᵥ
        canonicalResidualAffineFrameColumn N a s j = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact canonicalResidualAffineFrameColumn_last_norm N a s hs
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact canonicalResidualAffineFrameColumn_active_norm N a s hs
    · exact canonicalResidualAffineFrameColumn_tail_norm N a s i

lemma canonicalResidualAffineFrameColumn_dot_eq_zero_of_ne (N : ℕ) (a s : ℝ)
    (j j' : Fin (N + 1 + 1)) (hjj : j ≠ j') :
    canonicalResidualAffineFrameColumn N a s j ⬝ᵥ
        canonicalResidualAffineFrameColumn N a s j' = 0 := by
  revert j'
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro j'
    refine Fin.lastCases ?_ (fun j' => ?_) j'
    · intro hjj
      exact (hjj rfl).elim
    · refine Fin.lastCases ?_ (fun i => ?_) j'
      · intro _
        exact canonicalResidualAffineFrameColumn_last_dot_active N a s
      · intro _
        have hdot := canonicalResidualAffineFrameColumn_tail_dot_last N a s i
        rw [dotProduct_comm] at hdot
        exact hdot
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · intro j'
      refine Fin.lastCases ?_ (fun j' => ?_) j'
      · intro _
        have hdot := canonicalResidualAffineFrameColumn_last_dot_active N a s
        rw [dotProduct_comm] at hdot
        exact hdot
      · refine Fin.lastCases ?_ (fun i' => ?_) j'
        · intro hjj
          exact (hjj rfl).elim
        · intro _
          have hdot := canonicalResidualAffineFrameColumn_tail_dot_active N a s i'
          rw [dotProduct_comm] at hdot
          exact hdot
    · intro j'
      refine Fin.lastCases ?_ (fun j' => ?_) j'
      · intro _
        have hdot := canonicalResidualAffineFrameColumn_tail_dot_last N a s i
        exact hdot
      · refine Fin.lastCases ?_ (fun i' => ?_) j'
        · intro _
          have hdot := canonicalResidualAffineFrameColumn_tail_dot_active N a s i
          exact hdot
        · intro hjj
          by_cases hij : i = i'
          · subst i'
            exact (hjj rfl).elim
          · exact canonicalResidualAffineFrameColumn_tail_dot_tail N a s hij

lemma canonicalResidualAffineFrame_transpose_mul_self (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    (canonicalResidualAffineFrame N a s).transpose * canonicalResidualAffineFrame N a s = 1 := by
  classical
  ext j j'
  by_cases hjj : j = j'
  · subst j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simpa [canonicalResidualAffineFrame, dotProduct] using
      canonicalResidualAffineFrameColumn_dot_self N a s hs j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_eq_right hjj]
    simpa [canonicalResidualAffineFrame, dotProduct] using
      canonicalResidualAffineFrameColumn_dot_eq_zero_of_ne N a s j j' hjj

lemma canonicalResidualAffineFrame_isCoIsometry (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    IsCoIsometry (canonicalResidualAffineFrame N a s) := by
  rw [IsCoIsometry]
  exact mul_eq_one_comm.2 (canonicalResidualAffineFrame_transpose_mul_self N a s hs)

lemma canonicalResidualAffineFrame_mulVec_active (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) :
    (canonicalResidualAffineFrame N a s *ᵥ z) (Fin.castSucc (Fin.last N)) =
      -a * z (Fin.castSucc (Fin.last N)) + s * z (Fin.last (N + 1)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualAffineFrameColumn N a s j (Fin.castSucc (Fin.last N)) * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualAffineFrameColumn]

lemma canonicalResidualAffineFrame_mulVec_last (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) :
    (canonicalResidualAffineFrame N a s *ᵥ z) (Fin.last (N + 1)) =
      s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualAffineFrameColumn N a s j (Fin.last (N + 1)) * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualAffineFrameColumn]

lemma canonicalResidualAffineFrame_mulVec_tail (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) (i : Fin N) :
    (canonicalResidualAffineFrame N a s *ᵥ z) (Fin.castSucc (Fin.castSucc i)) =
      z (Fin.castSucc (Fin.castSucc i)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualAffineFrameColumn N a s j (Fin.castSucc (Fin.castSucc i)) * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualAffineFrameColumn]
  have hsum :
      (∑ x : Fin N,
        ((Pi.single (Fin.castSucc (Fin.castSucc x)) (1 : ℝ) :
            Fin (N + 1 + 1) → ℝ) (Fin.castSucc (Fin.castSucc i))) *
          z (Fin.castSucc (Fin.castSucc x))) =
        z (Fin.castSucc (Fin.castSucc i)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Fin.castSucc (Fin.castSucc j) ≠ Fin.castSucc (Fin.castSucc i) := by
        intro h
        apply hji
        apply Fin.ext
        simpa using congrArg Fin.val h
      simp [hne]
    · simp
  rw [hsum]

lemma canonicalResidualAffineFrame_radialPolynomialFunction
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (z : Fin (N + 1 + 1) → ℝ) :
    radialPolynomialFunction p (Fin.last (N + 1))
        (canonicalResidualAffineFrame N a s *ᵥ z) =
      p.eval
        ((s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) /
          Real.sqrt
            ((z (Fin.castSucc (Fin.last N)) ^ 2 + z (Fin.last (N + 1)) ^ 2 +
                gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2) /
              ((N : ℝ) + 2))) := by
  unfold radialPolynomialFunction
  rw [radialPolynomialArgument_eq_div (by omega) (Fin.last (N + 1))
    (canonicalResidualAffineFrame N a s *ᵥ z)]
  rw [canonicalResidualAffineFrame_mulVec_last]
  rw [dotProduct_mulVec_mulVec
    (canonicalResidualAffineFrame_isCoIsometry N a s hs) z z]
  rw [canonicalResidual_dotProduct_eq]
  have hdim : ((N + 1 + 1 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  rw [hdim]

lemma canonicalResidualAffineFrame_radialPolynomialFunction_of_normal_zero
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (z : Fin (N + 1 + 1) → ℝ)
    (hz : z (Fin.last (N + 1)) = 0) :
    radialPolynomialFunction p (Fin.last (N + 1))
        (canonicalResidualAffineFrame N a s *ᵥ z) =
      p.eval
        ((s * z (Fin.castSucc (Fin.last N))) /
          Real.sqrt
            ((z (Fin.castSucc (Fin.last N)) ^ 2 +
                gammaNorm (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) ^ 2) /
              ((N : ℝ) + 2))) := by
  rw [canonicalResidualAffineFrame_radialPolynomialFunction N p a s hs z]
  rw [hz]
  ring_nf

/-! ## Scalar assembly of the residuals

The residual definitions use the base-minus-perturbed convention for the hyperplane term and
the full-minus-unperturbed convention for the full term.  These identities connect those
definitions pointwise to the two scalar expressions in equations (20) and (21). -/

lemma radialResidualGaussian_eq_base_sub_canonicalResidualAffineFrame
    (N : ℕ) (p : Polynomial ℝ) (a : ℝ) (ha : a ^ 2 ≤ 1)
    (z : Fin (N + 1 + 1) → ℝ)
    (hz : z (Fin.last (N + 1)) = 0) :
    radialResidualGaussian p a z =
      p.eval
          (z (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              z (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) -
        radialPolynomialFunction p (Fin.last (N + 1))
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ z) := by
  have hs : a ^ 2 + (Real.sqrt (1 - a ^ 2)) ^ 2 = 1 := by
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  rw [canonicalResidualAffineFrame_radialPolynomialFunction_of_normal_zero
    N p a (Real.sqrt (1 - a ^ 2)) hs z hz]
  unfold radialResidualGaussian
  rfl

lemma fullPerturbedResidualGaussian_comp_canonicalResidualAffineFrame
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1)
    (z : Fin (N + 1 + 1) → ℝ) :
    fullPerturbedResidualGaussian p
        (canonicalResidualAffineFrame N a s *ᵥ z) =
      p.eval
          ((s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) /
            Real.sqrt
              ((z (Fin.castSucc (Fin.last N)) ^ 2 + z (Fin.last (N + 1)) ^ 2 +
                  gammaNorm (fun i : Fin N =>
                    z (Fin.castSucc (Fin.castSucc i))) ^ 2) /
                ((N : ℝ) + 2))) -
        p.eval
          ((s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) /
            Real.sqrt
              (gammaNorm (fun i : Fin N =>
                z (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) := by
  have htail :
      (fun i : Fin N =>
          (canonicalResidualAffineFrame N a s *ᵥ z)
            (Fin.castSucc (Fin.castSucc i))) =
        (fun i : Fin N => z (Fin.castSucc (Fin.castSucc i))) := by
    funext i
    rw [canonicalResidualAffineFrame_mulVec_tail]
  unfold fullPerturbedResidualGaussian
  rw [canonicalResidualAffineFrame_mulVec_last,
    canonicalResidualAffineFrame_mulVec_active, htail]
  have hpair :
      (s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) ^ 2 +
          (-a * z (Fin.castSucc (Fin.last N)) + s * z (Fin.last (N + 1))) ^ 2 =
        z (Fin.castSucc (Fin.last N)) ^ 2 + z (Fin.last (N + 1)) ^ 2 := by
    nlinarith [hs]
  rw [hpair]

lemma canonicalResidualAffineFrame_radialPolynomialFunction_eq_fullResidual_add_intact
    (N : ℕ) (p : Polynomial ℝ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1)
    (z : Fin (N + 1 + 1) → ℝ) :
    radialPolynomialFunction p (Fin.last (N + 1))
        (canonicalResidualAffineFrame N a s *ᵥ z) =
      fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a s *ᵥ z) +
        p.eval
          ((s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1))) /
            Real.sqrt
              (gammaNorm (fun i : Fin N =>
                z (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) := by
  rw [canonicalResidualAffineFrame_radialPolynomialFunction N p a s hs z]
  have hfull := fullPerturbedResidualGaussian_comp_canonicalResidualAffineFrame
    N p a s hs z
  linarith

lemma measurable_radialPolynomialFunction {n : ℕ} (p : Polynomial ℝ) (i : Fin n) :
    Measurable (radialPolynomialFunction p i : (Fin n → ℝ) → ℝ) := by
  unfold radialPolynomialFunction
  have hi : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply _
  have hdot : Measurable (fun x : Fin n → ℝ => x ⬝ᵥ x) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ (fun j _ =>
      (measurable_pi_apply j).mul (measurable_pi_apply j))
  exact p.continuous.measurable.comp
    ((hi.mul (measurable_const : Measurable
      (fun _ : Fin n → ℝ => Real.sqrt (n : ℝ)))).div hdot.sqrt)

/-- For an index tuple `I` avoiding the last coordinate, the Hermite tensor entry factors as the
Hermite polynomial of coordinate `N` times the product of the Hermite polynomials of the tail
coordinates: the paper's `H_α · J_I` shape in residual order. -/
lemma hermiteTensorEntry_canonicalResidualAffine_split
    {N k : ℕ} (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1))
    (z : Fin (N + 1 + 1) → ℝ) :
    hermiteTensorEntry z I =
      Polynomial.aeval (z (Fin.castSucc (Fin.last N)))
          (Polynomial.hermite (multIdx I (Fin.castSucc (Fin.last N)))) *
        ∏ i : Fin N,
          Polynomial.aeval (z (Fin.castSucc (Fin.castSucc i)))
            (Polynomial.hermite (multIdx I (Fin.castSucc (Fin.castSucc i)))) := by
  classical
  unfold hermiteTensorEntry hermiteMulti
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hzero : multIdx I (Fin.last (N + 1)) = 0 :=
    (multIdx_eq_zero_iff I (Fin.last (N + 1))).2 hI
  simp [hzero, mul_comm]

/-! ## Coordinate assembly at the coefficient level -/

/-- The equation-(20) substitution on the axis hyperplane, before any coefficient square is
formed: the hyperplane integral of the radial source in the rotated frame against a rotated
Hermite form equals the axis-hyperplane integral of the unperturbed radial term minus
`radialResidualGaussian`, against `hermiteTensorEntry y I`. -/
lemma canonicalResidualAffineFrame_hyperplane_source_eq_axis_residual
    (N : ℕ) (p : Polynomial ℝ) (a : ℝ) (ha : a ^ 2 ≤ 1)
    {k : ℕ} (I : Fin k → Fin (N + 1 + 1)) :
    ∫ x, radialPolynomialFunction p (Fin.last (N + 1)) x * hermiteTensorForm x
        (fun j => canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (I j) (1 : ℝ))
      ∂(gaussianHyperplane
        (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (Fin.last (N + 1)) (1 : ℝ))) =
      ∫ y, (p.eval
          (y (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) -
        radialResidualGaussian p a y) * hermiteTensorEntry y I
        ∂(gaussianHyperplane (Pi.single (Fin.last (N + 1)) (1 : ℝ))) := by
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    have hs : a ^ 2 + (Real.sqrt (1 - a ^ 2)) ^ 2 = 1 := by
      have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
      rw [Real.sq_sqrt hnonneg]
      ring
    exact canonicalResidualAffineFrame_isCoIsometry N a
      (Real.sqrt (1 - a ^ 2)) hs
  have hf : Measurable (radialPolynomialFunction p l :
      (Fin (N + 1 + 1) → ℝ) → ℝ) := measurable_radialPolynomialFunction p l
  have haxis := integral_rotated_hyperplane_coefficient_eq_axis
    (n := N + 1 + 1) (k := k)
    (θ := Q *ᵥ Pi.single l (1 : ℝ)) (l := l) (Q := Q)
    hQ rfl hf I
  have hunit : (Pi.single l (1 : ℝ)) ⬝ᵥ (Pi.single l (1 : ℝ)) = 1 := by
    simp
  have hae := ae_dotProduct_gaussianHyperplane (θ := Pi.single l (1 : ℝ)) hunit
  calc
    ∫ x, radialPolynomialFunction p (Fin.last (N + 1)) x * hermiteTensorForm x
          (fun j => canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
            Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
            Pi.single (Fin.last (N + 1)) (1 : ℝ))) =
        ∫ y, radialPolynomialFunction p l (Q *ᵥ y) * hermiteTensorEntry y I
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
      simpa [Q, l] using haxis
    _ = ∫ y, (p.eval
          (y (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) -
        radialResidualGaussian p a y) * hermiteTensorEntry y I
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
      apply integral_congr_ae
      filter_upwards [hae] with y hy
      have hyl : y l = 0 := by
        simpa [dotProduct_single_one] using hy
      have hres := radialResidualGaussian_eq_base_sub_canonicalResidualAffineFrame
        N p a ha y hyl
      have hsource : radialPolynomialFunction p l (Q *ᵥ y) =
          p.eval
              (y (Fin.castSucc (Fin.last N)) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) -
            radialResidualGaussian p a y := by
        dsimp [Q, l]
        linarith
      rw [hsource]

/-- The full-Gaussian counterpart of
`canonicalResidualAffineFrame_hyperplane_source_eq_axis_residual`: the Gaussian integral of the
rotated source against a rotated Hermite form equals the integral of
`fullPerturbedResidualGaussian` at the rotated point plus the unperturbed affine term, against
`hermiteTensorEntry y I`. -/
lemma canonicalResidualAffineFrame_full_source_eq_rotated_residual_plus_intact
    (N : ℕ) (p : Polynomial ℝ) (a : ℝ) (ha : a ^ 2 ≤ 1)
    {k : ℕ} (I : Fin k → Fin (N + 1 + 1)) :
    ∫ x, radialPolynomialFunction p (Fin.last (N + 1)) x * hermiteTensorForm x
        (fun j => canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (I j) (1 : ℝ))
      ∂(_root_.gaussianPi (N + 1 + 1)) =
      ∫ y, (fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ y) +
        p.eval
          ((Real.sqrt (1 - a ^ 2) * y (Fin.castSucc (Fin.last N)) +
              a * y (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
        hermiteTensorEntry y I ∂(_root_.gaussianPi (N + 1 + 1)) := by
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
  have hs : a ^ 2 + (Real.sqrt (1 - a ^ 2)) ^ 2 = 1 := by
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a
      (Real.sqrt (1 - a ^ 2)) hs
  have hQt : Q.transpose * Q = 1 :=
    transpose_mul_self_of_isCoIsometry_square hQ
  have hpoly : Measurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        hermiteTensorEntry (Q.transpose *ᵥ x) I) :=
    (measurable_hermiteTensorEntry I).comp (measurable_mulVec Q.transpose)
  have hF : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry (Q.transpose *ᵥ x) I)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (measurable_radialPolynomialFunction p l).mul hpoly |>.aestronglyMeasurable
  have hmp : MeasurePreserving
      (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
      (_root_.gaussianPi (N + 1 + 1)) (_root_.gaussianPi (N + 1 + 1)) :=
    measurePreserving_mulVec hQ
  have hFmap : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l x * hermiteTensorEntry (Q.transpose *ᵥ x) I)
      (Measure.map (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
        (_root_.gaussianPi (N + 1 + 1))) := by
    rw [hmp.map_eq]
    exact hF
  change
    (∫ x, radialPolynomialFunction p l x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(_root_.gaussianPi (N + 1 + 1))) =
      ∫ y, (fullPerturbedResidualGaussian p (Q *ᵥ y) +
        p.eval
          ((Real.sqrt (1 - a ^ 2) * y (Fin.castSucc (Fin.last N)) +
              a * y (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
        hermiteTensorEntry y I ∂(_root_.gaussianPi (N + 1 + 1))
  calc
    (∫ x, radialPolynomialFunction p l x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(_root_.gaussianPi (N + 1 + 1))) =
        ∫ x, radialPolynomialFunction p l x *
          hermiteTensorEntry (Q.transpose *ᵥ x) I
          ∂(_root_.gaussianPi (N + 1 + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hermiteTensorForm_rotatedBasis hQ x I]
    _ = ∫ y, radialPolynomialFunction p l (Q *ᵥ y) *
          hermiteTensorEntry (Q.transpose *ᵥ (Q *ᵥ y)) I
          ∂(_root_.gaussianPi (N + 1 + 1)) := by
      calc
        (∫ x, radialPolynomialFunction p l x *
            hermiteTensorEntry (Q.transpose *ᵥ x) I
            ∂(_root_.gaussianPi (N + 1 + 1))) =
            ∫ x, radialPolynomialFunction p l x *
              hermiteTensorEntry (Q.transpose *ᵥ x) I
              ∂(Measure.map (fun y : Fin (N + 1 + 1) → ℝ => Q *ᵥ y)
                (_root_.gaussianPi (N + 1 + 1))) := by
          rw [hmp.map_eq]
        _ = ∫ y, radialPolynomialFunction p l (Q *ᵥ y) *
              hermiteTensorEntry (Q.transpose *ᵥ (Q *ᵥ y)) I
              ∂(_root_.gaussianPi (N + 1 + 1)) := by
          exact integral_map hmp.measurable.aemeasurable hFmap
    _ = ∫ y, radialPolynomialFunction p l (Q *ᵥ y) *
          hermiteTensorEntry y I ∂(_root_.gaussianPi (N + 1 + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]
    _ = ∫ y, (fullPerturbedResidualGaussian p (Q *ᵥ y) +
        p.eval
          ((Real.sqrt (1 - a ^ 2) * y (Fin.castSucc (Fin.last N)) +
              a * y (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
        hermiteTensorEntry y I ∂(_root_.gaussianPi (N + 1 + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [canonicalResidualAffineFrame_radialPolynomialFunction_eq_fullResidual_add_intact
        N p a (Real.sqrt (1 - a ^ 2)) hs y]

end

end UniqueGames.EldanMoshkovitz
