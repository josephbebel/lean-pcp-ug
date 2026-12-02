import PCP.GoldreichSudan.BSVW.CanonicalLine
import PCP.GoldreichSudan.Codes.TruncatedFS
import PCP.BSVW03.LowDegree.AugmentedTest
import PCP.DHK.Filler.CoordinateSection

/-!
# Lines through the origin in the augmented low-degree test

The augmented low-degree test of Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW03, Appendix A.1)
reads, besides the pseudorandom lines, one polynomial on every line through the origin. This file
stores one symbol per normalized direction (first nonzero coordinate equal to one), and turns this
word into the direction-indexed polynomial oracle `projectiveOriginPolynomial` used by
`PCP.BSVW03.exists_augmentedLowDegreeAnalysis`; the rescaling law `PCP.BSVW03.IsOriginRescaling`
that oracle must satisfy is proved (`projectiveOriginPolynomial_isOriginRescaling`).

The second part bounds the rejection probability of the augmented test, for the point table
decoded from one anchor direction, by the two observable two-query losses: the line-pair loss and
the pseudorandom-line against origin-line loss (`exists_anchorDirection_augRejectionProb_le`).
-/

namespace PCP.GoldreichSudan
section

open PCP.MRLowDegree
open PCP.BGHSV04
open DHK.HadLintest

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-- The polynomial on the line through the origin in direction `z`. For nonzero `z`, write
`z = u • v` with `v` the normalized representative; the polynomial is the stored symbol on `v`
evaluated at `u * t`. At `z = 0` it is the constant `f 0`, so the origin check never rejects there
and needs no code coordinate. -/
def projectiveOriginPolynomial
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) : Polynomial F :=
  match coordinateSectionEncode z with
  | none => Polynomial.C (f 0)
  | some du =>
      (symPoly (originWord du.1)).comp
        (Polynomial.C (du.2 : F) * Polynomial.X)

omit [Fintype F] in
/-- Each `projectiveOriginPolynomial f originWord z` has degree at most `d`. -/
theorem projectiveOriginPolynomial_natDegree_le
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) :
    (projectiveOriginPolynomial f originWord z).natDegree ≤ d := by
  unfold projectiveOriginPolynomial
  split
  · simp
  · rename_i du hdu
    calc
      ((symPoly (originWord du.1)).comp
          (Polynomial.C (du.2 : F) * Polynomial.X)).natDegree ≤
          (symPoly (originWord du.1)).natDegree *
            (Polynomial.C (du.2 : F) * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (symPoly_natDegree_le (originWord du.1)) (by simp)
      _ = d := Nat.mul_one d

omit [Fintype F] in
/-- `projectiveOriginPolynomial f originWord` satisfies the rescaling law
`PCP.BSVW03.IsOriginRescaling` of the augmented low-degree test. -/
theorem projectiveOriginPolynomial_isOriginRescaling
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1)) :
    PCP.BSVW03.IsOriginRescaling
      (projectiveOriginPolynomial f originWord) := by
  intro c hc z hz t
  let cu : Fˣ := Units.mk0 c hc
  have hcz : c • z = (cu : F) • z := by
    simp [cu]
  rw [hcz]
  have hsmul := coordinateSectionEncode_smul (F := F) (m := m) cu z
  cases henc : coordinateSectionEncode z with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := m) z
      rw [henc] at hdecode
      exact False.elim (hz (by simpa using hdecode.symm))
  | some du =>
      rw [henc] at hsmul
      rcases du with ⟨dir, u⟩
      simp only at hsmul
      unfold projectiveOriginPolynomial
      rw [henc, hsmul]
      simp [Polynomial.eval_comp, cu, mul_assoc, mul_left_comm]

/-- The value the origin-line word assigns to the point `z`: the stored symbol on the normalized
direction of `z`, evaluated at the scalar `u` with `z = u • v`. The zero point lies on no line
through the origin and is assigned `0`. -/
def projectiveOriginRead
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) : F :=
  match coordinateSectionEncode z with
  | none => 0
  | some du => symEval (originWord du.1) (du.2 : F)

omit [Fintype F] in
/-- At a nonzero point `z`, the polynomial `projectiveOriginPolynomial f originWord z` evaluated
at `1` equals `projectiveOriginRead originWord z`. -/
theorem projectiveOriginPolynomial_eval_one_of_ne_zero
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    {z : Fin m → F} (hz : z ≠ 0) :
    (projectiveOriginPolynomial f originWord z).eval 1 =
      projectiveOriginRead originWord z := by
  cases henc : coordinateSectionEncode z with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := m) z
      rw [henc] at hdecode
      exact False.elim (hz (by simpa using hdecode.symm))
  | some du =>
      simp [projectiveOriginPolynomial, projectiveOriginRead, henc, Polynomial.eval_comp]

omit [Fintype F] in
/-- At the zero point, `projectiveOriginPolynomial f originWord 0` evaluated at `1` is `f 0`. -/
theorem projectiveOriginPolynomial_eval_one_zero
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1)) :
    (projectiveOriginPolynomial f originWord 0).eval 1 = f 0 := by
  simp [projectiveOriginPolynomial]

section OriginLoss

variable {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}

/-- The point-line loss of the point table decoded from the anchor direction `y₀`: the
probability, over a uniform point `x` and direction `y`, that the decoded value at `x` differs from
the value at `x` of the received symbol on the line through `x` in direction `y`. -/
def canonicalAnchorPointLineLoss (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (y₀ : Y) : ℝ :=
  Probability.avg (fun x : Fin (n + 1) → F =>
    Probability.avg (fun y : Y =>
      if canonicalLinePointTable d direction pivot hdir w y₀ x =
          canonicalLineRead d direction pivot hdir w x y then 0 else 1))

/-- The rejection probability of the check comparing the pseudorandom line through `x` in direction
`y` with the origin line through `x`, for uniform `x` and `y`. The point `x = 0` is always
accepted. -/
def canonicalOriginObservedLoss (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1)) : ℝ :=
  Probability.avg (fun x : Fin (n + 1) → F =>
    Probability.avg (fun y : Y =>
      if x = 0 then 0
      else if canonicalLineRead d direction pivot hdir w x y =
          projectiveOriginRead originWord x then 0 else 1))

/-- The rejection probability of the origin-line test for the point table decoded from the anchor
direction `y₀`. This is `PCP.BSVW03.originRejectionProb` written as an average of indicators
(`canonicalDecodedOriginLoss_eq_originRejectionProb`). -/
def canonicalDecodedOriginLoss (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (y₀ : Y) : ℝ :=
  let f := canonicalLinePointTable d direction pivot hdir w y₀
  Probability.avg (fun x : Fin (n + 1) → F =>
    if (projectiveOriginPolynomial f originWord x).eval 1 = f x then 0 else 1)

omit [Field F] [Fintype F] in
/-- The indicator form of the triangle inequality for three values. -/
theorem mismatchIndicator_triangle (a b c : F) :
    (if a = c then (0 : ℝ) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  by_cases hac : a = c
  · rw [ite_eq_left hac]
    split <;> split <;> norm_num
  · by_cases hab : a = b
    · have hbc : b ≠ c := by
        intro h
        exact hac (hab.trans h)
      simp [hab, hbc]
    · rw [ite_eq_right hac, ite_eq_right hab]
      split <;> norm_num

/-- The origin-line rejection of the decoded point table is at most the anchor point-line loss
plus the observed pseudorandom-line against origin-line loss. -/
theorem canonicalDecodedOriginLoss_le (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (y₀ : Y) :
    canonicalDecodedOriginLoss d direction pivot hdir w originWord y₀ ≤
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
        canonicalOriginObservedLoss d direction pivot hdir w originWord := by
  let f := canonicalLinePointTable d direction pivot hdir w y₀
  unfold canonicalDecodedOriginLoss canonicalAnchorPointLineLoss
    canonicalOriginObservedLoss
  dsimp only
  calc
    Probability.avg (fun x : Fin (n + 1) → F =>
        if (projectiveOriginPolynomial f originWord x).eval 1 = f x then 0 else 1) ≤
      Probability.avg (fun x : Fin (n + 1) → F =>
        Probability.avg (fun y : Y =>
          (if f x = canonicalLineRead d direction pivot hdir w x y then 0 else 1) +
          (if x = 0 then 0 else
            if canonicalLineRead d direction pivot hdir w x y =
                projectiveOriginRead originWord x then 0 else 1))) := by
      apply Probability.avg_le_avg
      intro x
      rw [← Probability.avg_const (α := Y)
        (if (projectiveOriginPolynomial f originWord x).eval 1 = f x then 0 else 1)]
      apply Probability.avg_le_avg
      intro y
      by_cases hx : x = 0
      · subst x
        rw [projectiveOriginPolynomial_eval_one_zero]
        simp only [eq_self, ite_true, le_add_iff_nonneg_left]
        split <;> norm_num
      · rw [projectiveOriginPolynomial_eval_one_of_ne_zero f originWord hx]
        simpa [eq_comm, hx] using
          mismatchIndicator_triangle
            (f x) (canonicalLineRead d direction pivot hdir w x y)
              (projectiveOriginRead originWord x)
    _ = Probability.avg (fun x : Fin (n + 1) → F =>
          Probability.avg (fun y : Y =>
            if f x = canonicalLineRead d direction pivot hdir w x y then 0 else 1)) +
        Probability.avg (fun x : Fin (n + 1) → F =>
          Probability.avg (fun y : Y =>
            if x = 0 then 0 else
              if canonicalLineRead d direction pivot hdir w x y =
                  projectiveOriginRead originWord x then 0 else 1)) := by
      simp_rw [Probability.avg_add]

/-- The received symbols on the pseudorandom lines, read as polynomials on the lines of
`canonicalLineSystem`. -/
def canonicalReceivedLinePolynomial (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1)) :
    (canonicalLineSystem direction pivot hdir).Line → Polynomial F :=
  fun line => symPoly (w line)

/-- The anchor point-line loss equals the rejection probability of the first test of the
augmented low-degree test (`PCP.BSVW03.ldTestRejectionProb`), for the decoded point table and the
received line polynomials. -/
theorem canonicalAnchorPointLineLoss_eq_ldTestRejectionProb (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (y₀ : Y) :
    canonicalAnchorPointLineLoss d direction pivot hdir w y₀ =
      PCP.BSVW03.ldTestRejectionProb
        (canonicalLineSystem direction pivot hdir)
        (canonicalLinePointTable d direction pivot hdir w y₀)
        (canonicalReceivedLinePolynomial d direction pivot hdir w) := by
  classical
  unfold canonicalAnchorPointLineLoss PCP.BSVW03.ldTestRejectionProb
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold canonicalReceivedLinePolynomial canonicalLineSystem Probability.eventProb
  apply congrArg Probability.avg
  funext x
  apply congrArg Probability.avg
  funext y
  simp only [PCP.BSVW03.lineReadback, canonicalLineSystem, symPoly_eval,
    canonicalLinePointTable, canonicalLineRead]
  by_cases h :
      symEval (w (canonicalLineThrough direction pivot hdir x y₀))
          (canonicalLineParam direction pivot
            (canonicalLineThrough direction pivot hdir x y₀) x) =
        symEval (w (canonicalLineThrough direction pivot hdir x y))
          (canonicalLineParam direction pivot
            (canonicalLineThrough direction pivot hdir x y) x)
  · simp [h, eq_comm]
  · simp [h, eq_comm]

/-- The decoded origin loss equals the rejection probability of the second (origin-line) test of
the augmented low-degree test. -/
theorem canonicalDecodedOriginLoss_eq_originRejectionProb (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (y₀ : Y) :
    canonicalDecodedOriginLoss d direction pivot hdir w originWord y₀ =
      PCP.BSVW03.originRejectionProb
        (projectiveOriginPolynomial
          (canonicalLinePointTable d direction pivot hdir w y₀) originWord)
        (canonicalLinePointTable d direction pivot hdir w y₀) := by
  classical
  unfold canonicalDecodedOriginLoss PCP.BSVW03.originRejectionProb Probability.eventProb
  apply congrArg Probability.avg
  funext x
  by_cases h :
      (projectiveOriginPolynomial
        (canonicalLinePointTable d direction pivot hdir w y₀) originWord x).eval 1 =
          canonicalLinePointTable d direction pivot hdir w y₀ x
  · simp [h]
  · simp [h]

/-- For all received words on the pseudorandom lines and on the origin lines, there is an anchor
direction `y₀` whose point-line loss is at most the line-pair loss, and for whose decoded point
table the augmented test rejects with probability at most the line-pair loss plus the observed
origin loss. -/
theorem exists_anchorDirection_augRejectionProb_le (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1)) :
    ∃ y₀ : Y,
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ ≤
          canonicalLinePairLoss d direction pivot hdir w ∧
        PCP.BSVW03.augRejectionProb
            (canonicalLineSystem direction pivot hdir)
            (canonicalLinePointTable d direction pivot hdir w y₀)
            (canonicalReceivedLinePolynomial d direction pivot hdir w)
            (projectiveOriginPolynomial
              (canonicalLinePointTable d direction pivot hdir w y₀) originWord) ≤
          canonicalLinePairLoss d direction pivot hdir w +
            canonicalOriginObservedLoss d direction pivot hdir w originWord := by
  obtain ⟨y₀, hanchorRaw⟩ :=
    exists_anchorDirection_pointLineLoss_le_pairLoss d direction pivot hdir w
  have hanchor :
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ ≤
        canonicalLinePairLoss d direction pivot hdir w := by
    simpa [canonicalAnchorPointLineLoss] using hanchorRaw
  refine ⟨y₀, hanchor, ?_⟩
  have horigin :=
    canonicalDecodedOriginLoss_le d direction pivot hdir w originWord y₀
  have hobserved :
      0 ≤ canonicalOriginObservedLoss d direction pivot hdir w originWord := by
    unfold canonicalOriginObservedLoss
    apply Probability.avg_nonneg
    intro x
    apply Probability.avg_nonneg
    intro y
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hread : canonicalLineRead d direction pivot hdir w x y =
          projectiveOriginRead originWord x
      · simp [hx, hread]
      · simp [hx, hread]
  rw [PCP.BSVW03.augRejectionProb,
    ← canonicalAnchorPointLineLoss_eq_ldTestRejectionProb d direction pivot hdir w y₀,
    ← canonicalDecodedOriginLoss_eq_originRejectionProb d direction pivot hdir w originWord y₀]
  nlinarith

end OriginLoss

end
end
end PCP.GoldreichSudan
