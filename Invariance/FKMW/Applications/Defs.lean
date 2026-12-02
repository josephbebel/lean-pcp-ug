import Invariance.FKMW.Overview
import Slice.PermAction

/-!
# Definitions for the applications of the slice invariance principle

Notation shared by the applications in Filmus–Kindler–Mossel–Wimmer: the low- and high-degree
parts `f^{≤k}`, `f^{>k}`, norm and variance on the slice, `±1`-valued functions, juntas, and
uniform, `t`-intersecting, star and Frankl families. They are used for Theorem 4.3 (harmonic
projection), Theorem 7.2 (Bourgain on the slice), Theorem 8.5 (Kindler–Safra) and Theorems 9.2
and 9.3 (Friedgut's `t`-intersecting theorem and its stability version).
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

section Slice

variable {n r : ℕ}

/-- `f^{≤k}`: the sum of the degree-`s` components of `f` for `s ≤ k`. -/
def lowPart (k : ℕ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => ∑ s ∈ Finset.range (k + 1), degreeProj s f S

/-- `f^{>k} = f - f^{≤k}`. -/
def highPart (k : ℕ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => f S - lowPart k f S

/-- `‖f‖²` with respect to the uniform measure `ν_{r}` on the slice. -/
def sliceNormSq (f : Slice n r → ℝ) : ℝ := avg (fun S : Slice n r => f S ^ 2)

/-- `Var[f]` on the slice. -/
def sliceVar (f : Slice n r → ℝ) : ℝ := avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2

/-- `f` takes values in `{±1}`. -/
def IsPlusMinusOne (f : Slice n r → ℝ) : Prop := ∀ S, f S = 1 ∨ f S = -1

/-- `f` has degree at most `k`: all components of degree `> k` vanish. -/
def HasDegreeAtMost (k : ℕ) (f : Slice n r → ℝ) : Prop := ∀ s, k < s → degreeProj s f = 0

/-- `f` is invariant under all permutations of the coordinates fixing `J` pointwise. -/
def SliceDependsOn (J : Finset (Fin n)) (f : Slice n r → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ J, σ i = i) → ∀ S, f (permOnSlice σ S) = f S

/-- `f` depends on at most `M` coordinates. -/
def SliceJunta (M : ℕ) (f : Slice n r → ℝ) : Prop :=
  ∃ J : Finset (Fin n), J.card ≤ M ∧ SliceDependsOn J f

end Slice

section Intersecting

variable {n : ℕ}

/-- `F ⊆ ([n] choose k)`. -/
def IsUniform (k : ℕ) (F : Finset (Finset (Fin n))) : Prop := ∀ A ∈ F, A.card = k

/-- Every two sets of `F` share at least `t` points. -/
def IsTIntersecting (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

/-- The `t`-star on `S`: all `k`-sets containing `S`. -/
def tStar (k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter fun A => S ⊆ A

/-- The `(t,1)`-Frankl family on `S` (`|S| = t+2`): all `k`-sets meeting `S` in at least `t+1`
points. -/
def franklFamily (t k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter fun A => t + 1 ≤ (A ∩ S).card

/-- Characteristic function of a family, as a function on the slice. -/
def famIndicator (k : ℕ) (F : Finset (Finset (Fin n))) : Slice n k → ℝ :=
  fun S => if S.1 ∈ F then 1 else 0

end Intersecting

end

end Applications

end

end Invariance.FKMW
