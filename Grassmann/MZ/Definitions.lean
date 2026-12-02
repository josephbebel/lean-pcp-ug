import Grassmann.EKL.Definitions

/-!
# Grassmann intervals and pseudorandom families of subspaces

The Grassmann interval `{L : dim L = l, Q ≤ L ≤ W}`, the conditional density `μ_{Q,W}` of a
family of `l`-dimensional subspaces on it, and the two pseudorandomness conditions compared in
this component: the two-sided condition of Definition D.1 of Fei–Minzer–Wang, *On the Hardness of
4-to-1 Games with Perfect Completeness* (ECCC TR26-179), which fixes `dim Q = codim W = q`, and the
condition of Minzer–Zheng, *Near optimal alphabet-soundness tradeoff PCPs*, which bounds the sum
`dim Q + codim W ≤ r`. `colIndicator` turns a family of subspaces into a `{0,1}`-valued function on
`n × l` matrices via their column spaces.
-/

noncomputable section
namespace Grassmann.MZ
open Finset EKL
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

open scoped Classical in
/-- The Grassmann interval `{L : dim L = l, Q ≤ L ≤ W}`. -/
def grInterval {n : ℕ} (l : ℕ) (Q W : Submodule K (Fin n → K)) :
    Finset (Submodule K (Fin n → K)) :=
  Finset.univ.filter fun L => Module.finrank K L = l ∧ Q ≤ L ∧ L ≤ W

open scoped Classical in
/-- The conditional Grassmann density `μ_{Q,W}(𝓛)`: the fraction of the interval
`grInterval l Q W` that lies in `𝓛`. -/
def zoomMeasure {n : ℕ} (l : ℕ) (Q W : Submodule K (Fin n → K))
    (𝓛 : Set (Submodule K (Fin n → K))) : ℝ :=
  avgOn (grInterval l Q W) fun L => if L ∈ 𝓛 then 1 else 0

/-- The two-sided pseudorandom family condition of TR26-179 (Definition D.1): `μ_{Q,W}(𝓛) ≤ ε`
for all `Q ≤ W` with `dim Q = q` and `codim W = q`. -/
def IsPseudorandomFamilyTR (n : ℕ) (l q : ℕ) (ε : ℝ)
    (𝓛 : Set (Submodule K (Fin n → K))) : Prop :=
  ∀ Q W : Submodule K (Fin n → K), Module.finrank K Q = q →
    Module.finrank K W + q = n → Q ≤ W →
    zoomMeasure l Q W 𝓛 ≤ ε

/-- Minzer–Zheng's pseudorandom family condition: `μ_{Q,W}(𝓛) ≤ ε` for all `Q ≤ W` with
`dim Q + codim W ≤ r`. -/
def IsPseudorandomFamily (n : ℕ) (l r : ℕ) (ε : ℝ)
    (𝓛 : Set (Submodule K (Fin n → K))) : Prop :=
  ∀ (Q W : Submodule K (Fin n → K)) (a b : ℕ), a + b ≤ r →
    Module.finrank K Q = a →
    Module.finrank K W + b = n → Q ≤ W → zoomMeasure l Q W 𝓛 ≤ ε

open scoped Classical in
/-- The indicator of the `n × l` matrices of full column rank `l` whose column space lies
in `𝓛`. -/
def colIndicator {n : ℕ} (l : ℕ) (𝓛 : Set (Submodule K (Fin n → K))) : Bil K n l → ℝ := fun X =>
  if Matrix.rank X = l ∧ LinearMap.range X.mulVecLin ∈ 𝓛 then 1 else 0

omit [Fintype K] [DecidableEq K] in
theorem colIndicator_mem_zero_one {n : ℕ} (l : ℕ) (𝓛 : Set (Submodule K (Fin n → K)))
    (X : Bil K n l) : colIndicator l 𝓛 X = 0 ∨ colIndicator l 𝓛 X = 1 := by
  classical
  unfold colIndicator
  split <;> simp
end Grassmann.MZ
