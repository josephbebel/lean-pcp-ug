import Grassmann.BilinearForms.DegreeOne
import Grassmann.BilinearForms.PhaseKernel.LinearAlgebra
import Grassmann.BilinearForms.Phase.TopDerivative
import Grassmann.BilinearForms.RulingMarginals
import Grassmann.BilinearForms.Phase.SystemFromTail
import Grassmann.BilinearForms.MainTheorem
import Grassmann.BilinearForms.ExactClassification

/-!
# Boolean degree-one functions on binary bilinear forms graphs

Statements of the main results of "Boolean Degree-One Functions on Binary Bilinear Forms
Graphs", under the paper's names and numbering. The proofs are in the other modules of
`Grassmann.BilinearForms`; this file restates them.

## Main results

* `mainTheorem` (Theorem 1.1): for `p ≥ 1`, a `{0,1}`-valued function on `F₂^{p×q}` has
  Fourier degree at most one if and only if it is a generalized cross.
* `filmusIhringerClassification` (Corollary 11.1): the same functions are the compatible
  unions of point- and hyperplane-incidence classes.
* `rankEigenspaces`, `crossDegreeOne`, `geometryEquivalence` (Propositions 2.1, 3.2, 3.3).
* `codim_completePhaseKernelOfBoolean_le_one` (Theorem 8.1, first clause): the complete
  phase kernel `K*` of a degree-one function has codimension at most one. The kernel is
  defined here as `completePhaseKernelOfBoolean`, from the derivative phases `phaseCocycle`
  of the row ruling marginals; the bound follows from the exact classification
  `exactGeneralizedCross_of_highRankTail_eq_zero` and the bound for crosses,
  `Cross.finrank_quotient_completeRowRulingPhaseKernel_le_one`.
-/

noncomputable section

namespace Grassmann.BilinearForms.Paper.DegreeOne

open Grassmann.BilinearForms

/-! ## Main theorems -/

/-- **Main theorem** (Theorem 1.1). For all `p ≥ 1` and all `q`, a Boolean
function `f : F₂^{p×q} → {0,1}` has Fourier degree at most one if and only if it is a
generalized cross or the complement of one: there are nonzero `u ∈ F₂^p`, `v ∈ F₂^q`, a bit
`σ`, and Boolean functions `φ, ψ` on the appropriate half-fibers such that, after possibly
replacing `f` by `1 - f`,
`f(T) = φ(uᵀT)` when `⟨v, uᵀT⟩ = σ`, and `f(T) = ψ(Tv)` when `⟨v, uᵀT⟩ = 1 - σ`.
Constants and pure row/column functions are the degenerate cases.

The complement needs no separate clause: `IsZeroOneGeometricGeneralizedCross` allows `φ, ψ`
to be arbitrary sign functions on their fibers, and that family is closed under
complementation. -/
theorem mainTheorem (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (f : MatrixSpace p q → Bool) :
    IsZeroOneMatrixDegreeOne f ↔ IsZeroOneGeometricGeneralizedCross f :=
  binaryBilinearFormsDegreeOne p hp q f

/-- **Corollary 11.1** (binary Filmus–Ihringer classification). For all `p, q ≥ 1`, a
Boolean function on the binary bilinear forms graph `H_2(p,q)` has degree at most one if and
only if it is, up to complementation, a compatible disjoint union of point-incidence and
hyperplane-incidence classes in the sense of Filmus–Ihringer. -/
theorem filmusIhringerClassification (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (f : MatrixSpace p q → Bool) :
    IsZeroOneMatrixDegreeOne f ↔ IsZeroOneCompatibleIncidenceUnion f :=
  binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion p hp q hq f

/-- **Proposition 2.1.** If some matrix `A` has rank `r`, the span of the characters `χ_B`
with `rank(B) = r` lies in an eigenspace of every distance relation of the bilinear-forms
association scheme (with eigenvalue `bilinearFormsRankEigenvalue j A`), and coincides with
the standard eigenspace `V_r`. Moreover `V_0 ⊕ V_1` is exactly the space of functions whose
Fourier support lies in matrices of rank at most one. -/
theorem rankEigenspaces (p q r : ℕ) (A : MatrixSpace p q) (hA : A.rank = r) :
    (∀ j : ℕ, bilinearFormsRankCharacterSpace p q r ≤
      Module.End.eigenspace (bilinearFormsAdjacencyOperator p q j)
        (bilinearFormsRankEigenvalue j A)) ∧
      bilinearFormsRankCharacterSpace p q r =
        bilinearFormsStandardEigenspace p q r ∧
      ∀ f : MatrixSpace p q → ℝ,
        (f ∈ bilinearFormsStandardEigenspace p q 0 ⊔
            bilinearFormsStandardEigenspace p q 1 ↔
          ∀ B : MatrixSpace p q, 2 ≤ B.rank → matrixFourierCoeff f B = 0) :=
  binaryBilinearFormsRankEigenspaces p q r A hA

/-- **Proposition 3.3** (finite-geometric translation). For `p, q ≥ 1`, under the graph
coordinatization `T ↦ Γ_T = {(Ty, y) : y ∈ W}`, the compatible unions of point- and
hyperplane-incidence classes are exactly the sign-valued generalized crosses (complements are
again absorbed into the arbitrary sign functions on the fibers). -/
theorem geometryEquivalence (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (hq : 1 ≤ q)
    (g : MatrixSpace p q → Sign) :
    IsCompatibleIncidenceUnion g ↔ IsGeometricGeneralizedCross g :=
  isCompatibleIncidenceUnion_iff_isGeometricGeneralizedCross p hp q hq g

/-- **Proposition 3.2.** Every sign-valued generalized cross has Fourier degree at most one
(the easy direction of the sign-valued form of `mainTheorem`). -/
theorem crossDegreeOne (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign)
    (hg : IsGeometricGeneralizedCross g) : IsBooleanMatrixDegreeOne g :=
  (isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross p hp q g).2 hg

/-! ## The codimension-one phase kernel (Theorem 8.1)

The paper's multiplicative-derivative phase family
`Φ_{u,t}(z) = exp(π i D_t a_u(z))`, `a_u` the row ruling marginal of `f` at direction `u`,
is represented by the `ι → V → V → Circle` cocycle used by `completePhaseKernel`.

Lemma 4.1 of the paper builds `a_u` from a `{±1}`-valued function `g` of degree at most one,
with `‖a_u‖_∞ ≤ 2`. The phases must be built from the `±1` lift `boolMatrixSign f`, not from
the `{0,1}` embedding `boolMatrixReal f`. Since `rowRulingMarginal` is linear and the constant
function has no nonzero-rank Fourier mass,
`rowRulingMarginal (boolMatrixSign f) u = -2 • rowRulingMarginal (boolMatrixReal f) u`,
so the two phase cocycles satisfy `Φ_sign = Φ_bool⁻²`, and the kernel `K*_bool` built from
`boolMatrixReal` is contained in `K*_sign` and can be strictly smaller. For example, for
`p = 1` every `f` satisfies `IsZeroOneMatrixDegreeOne` (no matrix has rank `≥ 2`), but
`f = AND` on `M_{1,2}` gives `K*_bool = {0}`, of codimension `2`. Hence `phaseCocycle` is
`Grassmann.BilinearForms.signDerivativePhaseSystem` applied to `boolMatrixSign f`, the
function the lemmas about `K*` in `Grassmann.BilinearForms` are stated for. -/

/-- The row-ruling multiplicative-derivative phase family `Φ_{u,t}(z)` of a Boolean matrix
function `f` (Section 4 of the paper), indexed by nonzero row directions `u : NonzeroVector p`,
with derivative direction `t` and evaluation point `z` in `Fin q → F2`. It is built from the
`±1` lift `boolMatrixSign f`, the function `g` of Lemma 4.1. -/
def phaseCocycle {p q : ℕ} (f : MatrixSpace p q → Bool) (u : NonzeroVector p) :
    (Fin q → F2) → (Fin q → F2) → Circle :=
  signDerivativePhaseSystem (boolMatrixSign f) u

/-- The phase family is normalized at the zero derivative direction. -/
theorem phaseCocycle_zero {p q : ℕ} (f : MatrixSpace p q → Bool) (u : NonzeroVector p)
    (z : Fin q → F2) : phaseCocycle f u 0 z = 1 :=
  signDerivativePhaseSystem_zero (boolMatrixSign f) u z

/-- The phase family obeys the translated multiplicative cocycle law. -/
theorem phaseCocycle_add {p q : ℕ} (f : MatrixSpace p q → Bool) (u : NonzeroVector p)
    (s t z : Fin q → F2) :
    phaseCocycle f u (s + t) z = phaseCocycle f u s (z + t) * phaseCocycle f u t z :=
  signDerivativePhaseSystem_cocycle (boolMatrixSign f) u s t z

/-- `phaseCocycle f` agrees with the row-ruling phase of any generalized cross that agrees
with `boolMatrixSign f` pointwise. -/
theorem phaseCocycle_eq_rowRulingPhase {p q : ℕ} (f : MatrixSpace p q → Bool)
    (G : Cross p q) (hG : ∀ T, boolMatrixSign f T = G T) :
    phaseCocycle f = G.rowRulingPhase := by
  have hfun : (fun T => ((boolMatrixSign f T : Sign) : ℝ)) =
      (fun T => ((G T : Sign) : ℝ)) := by
    funext T
    rw [hG T]
  funext u t z
  show signDerivativePhaseSystem (boolMatrixSign f) u t z = G.rowRulingPhase u t z
  unfold signDerivativePhaseSystem Cross.rowRulingPhase
  rw [hfun]

/-- The **complete phase kernel** `K*` of a literal Boolean matrix function `f`: the
subspace of column directions `t` on which every phase `Φ_{u,t}` is trivial. -/
def completePhaseKernelOfBoolean {p q : ℕ} (f : MatrixSpace p q → Bool) :
    Submodule F2 (Fin q → F2) :=
  completePhaseKernel (phaseCocycle f) (phaseCocycle_zero f) (phaseCocycle_add f)

/-- `completePhaseKernelOfBoolean f` agrees with the complete row-ruling phase kernel of
any generalized cross that agrees with `boolMatrixSign f` pointwise. -/
theorem completePhaseKernelOfBoolean_eq {p q : ℕ} (f : MatrixSpace p q → Bool)
    (G : Cross p q) (hG : ∀ T, boolMatrixSign f T = G T) :
    completePhaseKernelOfBoolean f = G.completeRowRulingPhaseKernel := by
  have heq := phaseCocycle_eq_rowRulingPhase f G hG
  apply SetLike.ext
  intro t
  show (∀ u z, phaseCocycle f u t z = 1) ↔ t ∈ G.completeRowRulingPhaseKernel
  rw [Cross.mem_completeRowRulingPhaseKernel_iff, heq]

/-- Every nonzero row direction is impossible when `p = 0`, so the complete phase kernel
of any `f : MatrixSpace 0 q → Bool` is the whole space. -/
theorem completePhaseKernelOfBoolean_eq_top_of_row_empty {q : ℕ}
    (f : MatrixSpace 0 q → Bool) :
    completePhaseKernelOfBoolean f = ⊤ := by
  apply eq_top_iff.mpr
  intro t _ u
  exact absurd (funext fun i : Fin 0 => i.elim0) u.2

/-- **Theorem 8.1** (codimension-one phase kernel), first clause. For every Boolean function
of Fourier degree at most one on `M_{p,q}`, the complete phase kernel `K*` has codimension at
most one.

The paper's second clause (when a nonconstant column-dependent phase layer exists,
`K* = ker v` for the functional `v` of Corollary 7.4) is not stated here. -/
theorem codim_completePhaseKernelOfBoolean_le_one
    {p q : ℕ} (f : MatrixSpace p q → Bool) (hf : IsZeroOneMatrixDegreeOne f) :
    Module.finrank F2 ((Fin q → F2) ⧸ completePhaseKernelOfBoolean f) ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    rw [completePhaseKernelOfBoolean_eq_top_of_row_empty f]
    have hdim := Submodule.finrank_quotient_add_finrank
      (⊤ : Submodule F2 (Fin q → F2))
    simp only [finrank_top] at hdim
    omega
  · have hdegree : IsBooleanMatrixDegreeOne (boolMatrixSign f) :=
      (isZeroOneMatrixDegreeOne_iff_signDegreeOne f).mp hf
    have htail : highRankTail (fun T => ((boolMatrixSign f T : Sign) : ℝ)) = 0 :=
      (isBooleanMatrixDegreeOne_iff_highRankTail_eq_zero (boolMatrixSign f)).mp hdegree
    obtain ⟨G, hG⟩ :=
      exactGeneralizedCross_of_highRankTail_eq_zero p hp q (boolMatrixSign f) htail
    rw [completePhaseKernelOfBoolean_eq f G hG]
    exact Cross.finrank_quotient_completeRowRulingPhaseKernel_le_one G

end Grassmann.BilinearForms.Paper.DegreeOne
