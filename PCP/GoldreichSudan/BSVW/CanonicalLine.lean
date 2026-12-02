import PCP.GoldreichSudan.Codes.FSCode
import PCP.BGHSV04.LowDegree.TheoremB4
import Probability.Average.Fubini

/-!
# Lemma 5.1 of BSVW: the canonical two-line Friedl–Sudan tester

Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW) build a randomness-efficient low-degree test and
use it for the large-alphabet locally testable code of their Lemma 5.1. This module restricts the
Goldreich–Sudan FS-code (the Friedl–Sudan code of line restrictions) to the canonical lines of
the BSVW direction family and proves perfect completeness of the natural two-line consistency
test.

Soundness is not proved here. It requires deriving a point table from an arbitrary line word,
adding BSVW's origin-line augmentation, applying the augmented low-degree theorem, and converting
pointwise disagreement back to line-symbol distance; this is done in
`PCP.GoldreichSudan.BSVW.AugmentedTester`.
-/

namespace PCP.GoldreichSudan
section

open PCP.MRLowDegree
open PCP.BGHSV04

noncomputable section

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] {n d : ℕ}

/-- A canonical line representative, viewed as the affine line `t ↦ x + t·v` used by the FS
encoder. -/
def canonicalFSLine
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) : Line F (n + 1) :=
  ⟨line.2.1, direction line.1⟩

omit [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] in
@[simp] theorem canonicalFSLine_eval
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot) (t : F) :
    (canonicalFSLine direction pivot line).eval t =
      canonicalLinePoint direction pivot line t := by
  rfl

/-- The canonical-line restriction word of a multivariate polynomial. -/
def canonicalFSWord (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) :
    canonicalLineCarrier (F := F) pivot → Sym F (d + 1) :=
  fun line => fsEncode d p (canonicalFSLine direction pivot line)

omit [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- An FS line symbol of a polynomial, read at the parameter of a point on its line, equals the
multivariate polynomial at that point. -/
theorem canonicalFSReadback_eq_eval
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (p : MvPolynomial (Fin (n + 1)) F) (hp : p.totalDegree ≤ d)
    (x : Fin (n + 1) → F) (y : Y) :
    symEval (F := F) (d := d)
        (canonicalFSWord d direction pivot p
          (canonicalLineThrough (F := F) (n := n) direction pivot hdir x y))
        (canonicalLineParam (F := F) (n := n) direction pivot
          (canonicalLineThrough (F := F) (n := n) direction pivot hdir x y) x) =
      MvPolynomial.eval x p := by
  rw [canonicalFSWord, symEval_fsEncode hp, canonicalFSLine_eval]
  have hpoint :
      canonicalLinePoint (F := F) (n := n) direction pivot
          (canonicalLineThrough (F := F) (n := n) direction pivot hdir x y)
          (canonicalLineParam (F := F) (n := n) direction pivot
            (canonicalLineThrough (F := F) (n := n) direction pivot hdir x y) x) = x :=
    congrArg Prod.fst
      ((canonicalLineChartEquiv (F := F) (n := n) direction pivot hdir).right_inv (x, y))
  rw [hpoint]

/-- Point disagreement is no larger than disagreement of the intact canonical-line symbols.
The proof is the exact `(line,t) ≃ (point,direction)` chart reindex. -/
theorem evalDisagreement_le_canonicalFSWordDistance
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) ≤
      PCP.RobustLTC.relativeDistance
        (canonicalFSWord d direction pivot P)
        (canonicalFSWord d direction pivot Q) := by
  classical
  have hchart :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) =
        Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) := by
    refine Probability.eventProb_equiv
      (canonicalLineChartEquiv direction pivot hdir) _ _ ?_
    rintro ⟨line, t⟩
    rfl
  have hpointProduct :
      Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) =
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    unfold Probability.propIndicator Probability.eventProb
    apply congrArg Probability.avg
    funext x
    by_cases hx : MvPolynomial.eval x P ≠ MvPolynomial.eval x Q <;> simp [hx]
  have hmono :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) ≤
        Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) := by
    apply Probability.eventProb_mono
    intro lt hvalue hsymbol
    apply hvalue
    rw [← canonicalFSLine_eval]
    rw [← symEval_fsEncode hP, ← symEval_fsEncode hQ]
    exact congrArg (fun s => symEval (F := F) (d := d) s lt.2) hsymbol
  have hsymbolProduct :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) =
        Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    unfold Probability.propIndicator Probability.eventProb
    apply congrArg Probability.avg
    funext line
    by_cases hline : canonicalFSWord d direction pivot P line ≠
        canonicalFSWord d direction pivot Q line <;> simp [hline]
  have hdistance :
      PCP.RobustLTC.relativeDistance
          (canonicalFSWord d direction pivot P)
          (canonicalFSWord d direction pivot Q) =
        Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  calc
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
        Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) := hpointProduct.symm
    _ = Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) := hchart.symm
    _ ≤ Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) := hmono
    _ = Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := hsymbolProduct
    _ = _ := hdistance.symm

/-- Read an arbitrary canonical-line word at a point lying on the selected line through that
point.  This is the observable used by BSVW's two-line consistency test. -/
def canonicalLineRead (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (x : Fin (n + 1) → F) (y : Y) : F :=
  symEval (F := F) (d := d)
    (w (canonicalLineThrough direction pivot hdir x y))
    (canonicalLineParam direction pivot
      (canonicalLineThrough direction pivot hdir x y) x)

/-- The rejection probability of the canonical two-line consistency check, written in the
paper's order: anchor direction, shared point, comparison direction. -/
def canonicalLinePairLoss (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1)) : ℝ :=
  Probability.avg (fun y : Y =>
    Probability.avg (fun x : Fin (n + 1) → F =>
      Probability.avg (fun z : Y =>
        if canonicalLineRead d direction pivot hdir w x y =
            canonicalLineRead d direction pivot hdir w x z then 0 else 1)))

/-- The point table decoded from one fixed canonical direction. -/
def canonicalLinePointTable (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1)) (y₀ : Y) :
    (Fin (n + 1) → F) → F :=
  fun x => canonicalLineRead d direction pivot hdir w x y₀

/-- Fixed-direction decoding for the BSVW two-line test.  Some anchor direction defines a point
table whose average disagreement with a fresh canonical line is no larger than the original
two-line rejection probability. -/
theorem exists_anchorDirection_pointLineLoss_le_pairLoss (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1)) :
    ∃ y₀ : Y,
      Probability.avg (fun x : Fin (n + 1) → F =>
        Probability.avg (fun z : Y =>
          if canonicalLinePointTable d direction pivot hdir w y₀ x =
              canonicalLineRead d direction pivot hdir w x z then 0 else 1)) ≤
        canonicalLinePairLoss d direction pivot hdir w := by
  let loss : Y → ℝ := fun y =>
    Probability.avg (fun x : Fin (n + 1) → F =>
      Probability.avg (fun z : Y =>
        if canonicalLineRead d direction pivot hdir w x y =
            canonicalLineRead d direction pivot hdir w x z then 0 else 1))
  classical
  obtain ⟨y₀, _hy₀, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset Y).Nonempty) loss
  refine ⟨y₀, ?_⟩
  have hmin : ∀ y : Y, loss y₀ ≤ loss y := by
    intro y
    rw [← hEq]
    exact Finset.inf'_le _ (Finset.mem_univ y)
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  change loss y₀ ≤ Probability.avg loss
  unfold Probability.avg
  rw [le_div_iff₀ hcard]
  calc
    loss y₀ * (Fintype.card Y : ℝ) = ∑ _y : Y, loss y₀ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y : Y, loss y := Finset.sum_le_sum fun y _hy => hmin y

/-- Randomness for the canonical two-line test: one shared point and two direction indices. -/
abbrev CanonicalLineLineRand (F Y : Type) (n : ℕ) :=
  ((Fin (n + 1) → F) × Y) × Y

namespace CanonicalLineLineRand

/-- The shared point of a two-line tape. -/
def point (R : CanonicalLineLineRand F Y n) : Fin (n + 1) → F := R.1.1

/-- The direction index of the first line. -/
def direction₁ (R : CanonicalLineLineRand F Y n) : Y := R.1.2

/-- The direction index of the second line. -/
def direction₂ (R : CanonicalLineLineRand F Y n) : Y := R.2

/-- The canonical line through the shared point in the first direction. -/
def line₁
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) :
    canonicalLineCarrier (F := F) pivot :=
  canonicalLineThrough direction pivot hdir R.point R.direction₁

/-- The canonical line through the shared point in the second direction. -/
def line₂
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) :
    canonicalLineCarrier (F := F) pivot :=
  canonicalLineThrough direction pivot hdir R.point R.direction₂

/-- The parameter of the shared point on the first canonical line. -/
def param₁
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) : F :=
  canonicalLineParam direction pivot (line₁ direction pivot hdir R) R.point

/-- The parameter of the shared point on the second canonical line. -/
def param₂
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) : F :=
  canonicalLineParam direction pivot (line₂ direction pivot hdir R) R.point

/-- The same tape, embedded into the intersecting-lines tape of the full FS tester. -/
def raw
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) : IntersectingRand F (n + 1) :=
  ((R.point, (direction R.direction₁, direction R.direction₂)),
    (param₁ direction pivot hdir R, param₂ direction pivot hdir R))

omit [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] in
@[simp] theorem raw_line₁
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) :
    IntersectingRand.line₁ (raw direction pivot hdir R) =
      canonicalFSLine direction pivot (line₁ direction pivot hdir R) := by
  rfl

omit [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] in
@[simp] theorem raw_line₂
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) :
    IntersectingRand.line₂ (raw direction pivot hdir R) =
      canonicalFSLine direction pivot (line₂ direction pivot hdir R) := by
  rfl

end CanonicalLineLineRand

/-- A finite index for the canonical-line carrier. -/
def canonicalLineIdx (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Y : Type) [Fintype Y] (n : ℕ) (pivot : Y → Fin (n + 1)) :
    canonicalLineCarrier (F := F) pivot ≃
      Fin (Fintype.card (canonicalLineCarrier (F := F) pivot)) :=
  Fintype.equivFin _

/-- The canonical FS word in the finite-coordinate form expected by a codeword tester. -/
def canonicalFSWordFin (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) :
    Fin (Fintype.card (canonicalLineCarrier (F := F) pivot)) → Sym F (d + 1) :=
  fun j => canonicalFSWord d direction pivot p
    ((canonicalLineIdx F Y n pivot).symm j)

/-- Canonical-line words arising from total-degree-`≤ d` multivariate polynomials. -/
def canonicalFSCodewords (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    Set (Fin (Fintype.card (canonicalLineCarrier (F := F) pivot)) → Sym F (d + 1)) :=
  {w | ∃ p : MvPolynomial (Fin (n + 1)) F,
    p.totalDegree ≤ d ∧ w = canonicalFSWordFin d direction pivot p}

/-- BSVW §5's natural two-query test on canonical FS line symbols.  The checked equation is the
same homogeneous linear equation as the full FS tester; only its line carrier is reindexed. -/
def canonicalLineLineTester (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    LinearCodewordTester F
      (Fintype.card (canonicalLineCarrier (F := F) pivot)) (d + 1) 2
      (CanonicalLineLineRand F Y n) where
  query R := ![
    canonicalLineIdx F Y n pivot (CanonicalLineLineRand.line₁ direction pivot hdir R),
    canonicalLineIdx F Y n pivot (CanonicalLineLineRand.line₂ direction pivot hdir R)]
  cond R := (intersectingLinesTester F (n + 1) d).cond
    (CanonicalLineLineRand.raw direction pivot hdir R)

omit [Nonempty Y] in
/-- Every canonical FS word is accepted on every two-line tape.  Both queried symbols
evaluate to the same value `P(x)` at their shared point. -/
theorem canonicalLineLineTester_perfectCompleteness
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    (canonicalLineLineTester d direction pivot hdir).PerfectCompleteness
      (canonicalFSCodewords d direction pivot) := by
  rintro w ⟨p, hp, rfl⟩ R
  have hsymbol (j : Fin 2) :
      canonicalFSWordFin d direction pivot p
          ((canonicalLineLineTester d direction pivot hdir).query R j) =
        fsWord d p
          ((intersectingLinesTester F (n + 1) d).query
            (CanonicalLineLineRand.raw direction pivot hdir R) j) := by
    fin_cases j <;>
      simp [canonicalLineLineTester, canonicalFSWordFin, canonicalFSWord,
        canonicalLineIdx, intersectingLinesTester, fsWord, lineIdx]
  have hview :
      (canonicalLineLineTester d direction pivot hdir).view
          (canonicalFSWordFin d direction pivot p) R =
        (intersectingLinesTester F (n + 1) d).view (fsWord d p)
          (CanonicalLineLineRand.raw direction pivot hdir R) := by
    funext i
    unfold LinearCodewordTester.view
    rw [hsymbol]
  have hfull :=
    intersectingLinesTester_perfectCompleteness F (n + 1) d
      (fsWord d p) ⟨p, hp, rfl⟩ (CanonicalLineLineRand.raw direction pivot hdir R)
  change (canonicalLineLineTester d direction pivot hdir).accepts
    (canonicalFSWordFin d direction pivot p) R
  unfold LinearCodewordTester.accepts
  change ((intersectingLinesTester F (n + 1) d).cond
      (CanonicalLineLineRand.raw direction pivot hdir R)).Sat
    ((canonicalLineLineTester d direction pivot hdir).view
      (canonicalFSWordFin d direction pivot p) R)
  rw [hview]
  exact hfull

end
end
end PCP.GoldreichSudan
