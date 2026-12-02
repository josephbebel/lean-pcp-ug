import PCP.MRLowDegree.Sampling.AffineTranslate
import PCP.MRLowDegree.Section8.Spotting.Polynomial
import PCP.MRLowDegree.Section5.CharacterLineVariance

/-!
# Point marginal for the subfield-line query

The low degree test of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, queries points of the form `z + t y`, where the base point `z : F^m` is
uniform and the line direction `y : K^m` and parameter `t : F` are auxiliary randomness.  This
file proves that the queried point is exactly uniform on `F^m`, and instantiates the
polynomial-spotting bound (a nonzero degree-`≤ d` polynomial vanishes at the queried point with
probability at most `d / |F|`) for it.
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Sample space for a subfield-line query, with the uniform base point first. -/
abbrev SubfieldLinePointSample (K F : Type*) [Zero K] [Zero F] (m : ℕ) :=
  (Fin m → F) × ((Fin m → K) × F)

/-- The queried ambient point `z + t y` of a subfield-line sample `(z, (y, t))`. -/
def subfieldLinePoint {m : ℕ} (sample : SubfieldLinePointSample K F m) : Fin m → F :=
  sample.1 + subfieldLineMap (K := K) (F := F) m sample.2.1 sample.2.2

/--
Exact point marginal for the MR subfield-line query: after averaging over a
uniform base point, the queried point `z + t y` is uniform in `F^m`, regardless
of the subfield direction and line parameter.
-/
theorem eventProb_subfieldLinePoint_eq
    [Fintype K] [Fintype F] {m : ℕ} (E : (Fin m → F) → Prop) :
    eventProb
        (fun sample : SubfieldLinePointSample K F m => E (subfieldLinePoint sample)) =
      eventProb E := by
  simpa [SubfieldLinePointSample, subfieldLinePoint] using
    eventProb_uniform_add_offset_eq
      (V := Fin m → F) (Offset := (Fin m → K) × F)
      (shift := fun sample : (Fin m → K) × F =>
        subfieldLineMap (K := K) (F := F) m sample.1 sample.2)
      E

/--
The MR subfield-line query satisfies the exact point-marginal domination
hypothesis used by polynomial spotting and degree reduction.
-/
theorem pointMarginalDomination_subfieldLinePoint
    [Fintype K] [Fintype F] {m : ℕ} :
    PointMarginalDomination (subfieldLinePoint (K := K) (F := F) (m := m)) := by
  intro E
  exact le_of_eq (eventProb_subfieldLinePoint_eq (K := K) (F := F) E)

/--
Polynomial-spotting bound for the MR subfield-line query.  If every bad sample forces a nonzero
degree-`≤ d` polynomial over `F` to vanish at `z + t y`, then the bad-sample probability is at
most `d / |F|`.
-/
theorem eventProb_subfieldLinePoint_polynomial_spotting_failure_le_degree_div_card
    [Fintype K] [Fintype F] [DecidableEq F]
    {m d : ℕ}
    (Bad : SubfieldLinePointSample K F m → Prop)
    (P : MvPolynomial (Fin m) F)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d)
    (hBad :
      ∀ sample : SubfieldLinePointSample K F m, Bad sample →
        MvPolynomial.eval (subfieldLinePoint sample) P = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  exact eventProb_polynomial_spotting_failure_le_degree_div_card
    (K := F) (Ω := SubfieldLinePointSample K F m)
    (point := subfieldLinePoint (K := K) (F := F) (m := m))
    (pointMarginalDomination_subfieldLinePoint (K := K) (F := F) (m := m))
    Bad P hP_ne hP_deg hBad

end

end
end PCP.MRLowDegree
