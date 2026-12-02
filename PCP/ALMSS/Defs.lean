import Probability.Events.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# ALMSS line-vs-point low-degree test: basic objects

Basic objects for the constant-error line-point low-degree test of Arora, Lund, Motwani, Sudan
and Szegedy (Appendix A of *Proof Verification and the Hardness of Approximation Problems*),
used to prove `PCP.RazSafra.rs97_theorem6_linePoint`.

This module fixes the ALMSS sampling objects over `F^m`: the affine line map
`L_{x,h}(t) = x + t·h`, line restrictions, relative Hamming distance, the line
oracle, and the line-point test failure rate.
-/

namespace PCP.ALMSS
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The affine line map `L_{x,h}(t) = x + t·h`. -/
def lineMap (x h : Fin m → F) (t : F) : Fin m → F := fun i => x i + t * h i

omit [Fintype F] [DecidableEq F] in
@[simp] theorem lineMap_zero (x h : Fin m → F) : lineMap x h 0 = x := by
  funext i; simp [lineMap]

/-- The line restriction `f_{x,h}(t) = f(x + t·h)`. -/
def lineRestr (f : (Fin m → F) → F) (x h : Fin m → F) : F → F :=
  fun t => f (lineMap x h t)

/-- Relative Hamming distance `Δ(u,v) = Pr_x[u x ≠ v x]`. -/
def dist (u v : (Fin m → F) → F) : ℝ :=
  eventProb (fun x : Fin m → F => u x ≠ v x)

/-- A line oracle assigns a univariate polynomial to each parameterized line
`(x, h)`, the claimed restriction of the point table to `L_{x,h}`. -/
abbrev LineOracle (F : Type*) [Field F] (m : ℕ) : Type _ :=
  (Fin m → F) × (Fin m → F) → Polynomial F

/-- The line oracle assigns degree-`≤ r` polynomials to every line. -/
def OracleDegreeLE (B : LineOracle F m) (r : ℕ) : Prop :=
  ∀ p : (Fin m → F) × (Fin m → F), (B p).natDegree ≤ r

/-- The line-point test failure rate of oracle `B` against point table `f`:
`Pr_{x,h,t}[ (B (x,h)).eval t ≠ f (x + t·h) ]`. -/
def lineFailRate (f : (Fin m → F) → F) (B : LineOracle F m) : ℝ :=
  eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    (B p.1).eval p.2 ≠ f (lineMap p.1.1 p.1.2 p.2))

end

end
end PCP.ALMSS
