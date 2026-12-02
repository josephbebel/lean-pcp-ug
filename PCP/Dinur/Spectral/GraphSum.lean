import PCP.Dinur.Spectral.PerronPositivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The graph-sum spectral theorem (`G + X` spectral gap)

Dinur's gap-amplification proof (the expanderization step of the preprocessing) needs
the fact that **adding the edges of a spectral expander `X` to an arbitrary
`dG`-regular-with-loops constraint graph `G` keeps the second eigenvalue small**:
if `X` is `dX`-regular with second eigenvalue `≤ lamX`, then `G + X` is
`(dG + dX)`-regular with second eigenvalue `≤ dG + lamX` — the operator-norm bound
`λ_nontrivial(G + X) ≤ dG + λ(X)` (adding a bounded-degree graph shifts the
spectral gap by at most its own degree, and adding an expander's edges shifts it
by at most the expander's second eigenvalue).

The result is stated as a `SignedSpectralGapWitness` (from
`PCP.Dinur.Spectral.PerronPositivity`), the form of the spectral hypotheses `hb`/`hgap`
of the lazy powering argument (for example in `PCP.Dinur.SelfLoop.CrossTerm`). That argument needs
only `lam ≤ 2d`, and this theorem gives `lam = dG + lamX`, connecting the
expanderization step to the powering step.

## Contents

* **Part A** — sums of constraint graphs: an `Add` instance on `ConstraintGraph`, and
  additivity of `underlyingMultiset`, `adjCount`, `adjCountMatrix`,
  `IsRegularWithLoops`, `numEdges`, `unsatCount`, `edgeCountBetween`.
* **Part B** — quadratic-form bounds: the two-sided Rayleigh bound
  `|⟪x, A_G x⟫| ≤ dG‖x‖²` for a `dG`-regular graph, and the two-sided bound
  `|⟪x, A_X x⟫| ≤ lamX‖x‖²` on the orthogonal complement of the all-ones vector
  for a `SignedSpectralGapWitness`.
* **Part C** — the main lemma: from a two-sided quadratic-form gap bound plus the
  all-ones eigenvector fact alone (no irreducibility / Perron-uniqueness input),
  construct a full `SignedSpectralGapWitness`.  This is an elementary spectral
  argument (eigen-relation + a two-vector orthogonality trick) that does not use
  Perron–Frobenius theory.
* **Part D** — the main theorem: assembling Parts B + C for `G + X` gives
  `SignedSpectralGapWitness (G + X) (dG + dX) (dG + lamX)`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*}

/-! ## Part A: sums of constraint graphs -/

/-- The sum of two constraint graphs on the same vertex/label types: the
multiset union of their edges (parallel edges and self-loops from both summands
are retained). -/
instance : Add (ConstraintGraph V S) := ⟨fun G H => ⟨G.edges + H.edges⟩⟩

@[simp] theorem add_edges (G H : ConstraintGraph V S) :
    (G + H).edges = G.edges + H.edges := rfl

/-- The underlying endpoint-pair multiset of a graph sum is the multiset sum of
the underlying multisets. -/
theorem underlyingMultiset_add (G H : ConstraintGraph V S) :
    (G + H).underlyingMultiset = G.underlyingMultiset + H.underlyingMultiset := by
  unfold underlyingMultiset
  rw [add_edges, Multiset.map_add]

variable [DecidableEq V]

/-- `adjCount` is additive under graph sum. -/
theorem adjCount_add (G H : ConstraintGraph V S) (i j : V) :
    (G + H).adjCount i j = G.adjCount i j + H.adjCount i j := by
  unfold adjCount
  rw [underlyingMultiset_add, Multiset.count_add, Multiset.count_add]
  omega

/-- The adjacency matrix is additive under graph sum: `A(G + H) = A(G) + A(H)`. -/
theorem adjCountMatrix_add (G H : ConstraintGraph V S) :
    (G + H).adjCountMatrix = G.adjCountMatrix + H.adjCountMatrix := by
  ext i j
  simp only [adjCountMatrix, Matrix.of_apply, Matrix.add_apply]
  rw [adjCount_add]
  push_cast
  ring

variable [Fintype V]

/-- The sum of a `dG`-regular graph and a `dH`-regular graph is `(dG + dH)`-regular. -/
theorem IsRegularWithLoops.add {G H : ConstraintGraph V S} {dG dH : ℕ}
    (hG : G.IsRegularWithLoops dG) (hH : H.IsRegularWithLoops dH) :
    (G + H).IsRegularWithLoops (dG + dH) := by
  intro i
  have hstep : (∑ j : V, (G + H).adjCount i j)
      = ∑ j : V, (G.adjCount i j + H.adjCount i j) :=
    Finset.sum_congr rfl (fun j _ => adjCount_add G H i j)
  rw [hstep, Finset.sum_add_distrib, hG i, hH i]

omit [DecidableEq V] [Fintype V] in
/-- `numEdges` is additive under graph sum. -/
theorem numEdges_add (G H : ConstraintGraph V S) :
    (G + H).numEdges = G.numEdges + H.numEdges := by
  unfold numEdges
  rw [add_edges, Multiset.card_add]

variable [DecidableEq S]

omit [DecidableEq V] [Fintype V] in
/-- `unsatCount` is additive under graph sum: an assignment leaves unsatisfied
exactly the union (with multiplicity) of the edges each summand leaves
unsatisfied. -/
theorem unsatCount_add (G H : ConstraintGraph V S) (σ : Assignment V S) :
    (G + H).unsatCount σ = G.unsatCount σ + H.unsatCount σ := by
  unfold unsatCount unsatEdges
  rw [add_edges, Multiset.filter_add, Multiset.card_add]

omit [Fintype V] [DecidableEq S] in
/-- `edgeCountBetween` is additive under graph sum. -/
theorem edgeCountBetween_add (G H : ConstraintGraph V S) (X Y : Finset V) :
    (G + H).edgeCountBetween X Y = G.edgeCountBetween X Y + H.edgeCountBetween X Y := by
  unfold edgeCountBetween
  rw [underlyingMultiset_add, Multiset.filter_add, Multiset.card_add]

/-! ## Part B: quadratic-form bounds -/

omit [DecidableEq S] in
/-- **Two-sided Rayleigh bound for a regular graph.**  For a `d`-regular graph,
the adjacency quadratic form satisfies `|⟪x, A x⟫| ≤ d‖x‖²`, assembling the two
one-sided bounds `quadForm_adjCountMatrix_le_degree` /
`quadForm_adjCountMatrix_ge_neg_degree` from `PCP.Dinur.Spectral.CountedSelfLoop`. -/
theorem abs_quadForm_le_degree {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (x : EuclideanSpace ℝ V) :
    |⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫| ≤ (d : ℝ) * ‖x‖ ^ 2 :=
  abs_le.mpr ⟨quadForm_adjCountMatrix_ge_neg_degree hreg x,
    quadForm_adjCountMatrix_le_degree hreg x⟩

omit [DecidableEq S] in
/-- **Two-sided Rayleigh bound on the orthogonal complement of the all-ones
vector, from a signed spectral-gap witness.**  If `x ⊥ 𝟙`, the eigen-coordinate
of `x` at the distinguished top index `W.i₀` vanishes (since the `i₀`-th
eigenvector is all-ones-aligned), so the eigen-expansion of the quadratic form
only picks up indices with `|eigenvalue| ≤ lamX` (`W.gap`), giving
`|⟪x, A x⟫| ≤ lamX‖x‖²`. -/
theorem abs_quadForm_le_of_perp_allOnes {X : ConstraintGraph V S} {dX : ℕ} {lamX : ℝ}
    (W : SignedSpectralGapWitness X dX lamX) (x : EuclideanSpace ℝ V)
    (hx : ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0) :
    |⟪x, Matrix.toEuclideanLin X.adjCountMatrix x⟫| ≤ lamX * ‖x‖ ^ 2 := by
  classical
  have hperp : ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V),
      x⟫ = 0 := by
    rw [W.top_eigenvector_signed, inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  rw [ForMathlib.Spectral.quadForm_eq_eigen_sum X.adjCountMatrix X.isHermitian_adjCountMatrix x]
  have hbound : ∀ i : V,
      |X.eigenvalues i *
          ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫ ^ 2| ≤
        lamX * ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫ ^ 2 := by
    intro i
    by_cases hi : i = W.i₀
    · subst hi; rw [hperp]; simp
    · rw [abs_mul,
        abs_of_nonneg (sq_nonneg
          (⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫))]
      exact mul_le_mul_of_nonneg_right (W.gap i hi) (sq_nonneg _)
  calc |∑ i, X.eigenvalues i *
        ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫ ^ 2|
      ≤ ∑ i, |X.eigenvalues i *
          ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, lamX *
          ⟪(X.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V), x⟫ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hbound i)
    _ = lamX * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum,
          ← ForMathlib.Spectral.normSq_eq_eigen_sum X.adjCountMatrix X.isHermitian_adjCountMatrix x]

/-! ## Part C: a `SignedSpectralGapWitness` from a quadratic-form gap

The following elementary argument builds a `SignedSpectralGapWitness` directly
from a two-sided quadratic-form gap bound on the orthogonal complement of `𝟙`,
plus the fact that `𝟙` itself is an eigenvector at eigenvalue `D`.  No
irreducibility / connectivity hypothesis is needed: the argument is a direct
eigen-relation computation, not a Perron-uniqueness statement. -/

omit [DecidableEq S] in
/-- If `𝟙` is an eigenvector of `H`'s adjacency matrix with eigenvalue `D`, there is an
eigenbasis index `i₀` at which `𝟙` has a nonzero eigen-coordinate, and the eigenvalue there
is `D`.  (Some coordinate is nonzero since `𝟙 ≠ 0`; the eigen-relation then forces the
eigenvalue at that index to be `D`.) -/
theorem keystone_exists_topIndex [Nonempty V] (H : ConstraintGraph V S) (D : ℕ)
    (hone : Matrix.toEuclideanLin H.adjCountMatrix (indicatorVec (Finset.univ : Finset V)) =
      (D : ℝ) • indicatorVec (Finset.univ : Finset V)) :
    ∃ i₀ : V, H.isHermitian_adjCountMatrix.eigenvalues i₀ = (D : ℝ) ∧
      ⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
          indicatorVec (Finset.univ : Finset V)⟫ ≠ 0 := by
  classical
  set hA := H.isHermitian_adjCountMatrix with hAdef
  have hnormpos : (0 : ℝ) < ‖indicatorVec (Finset.univ : Finset V)‖ ^ 2 := by
    have h0 : ‖indicatorVec (Finset.univ : Finset V)‖ ≠ (0 : ℝ) :=
      norm_ne_zero_iff.mpr indicatorVec_univ_ne_zero
    positivity
  have hpars := ForMathlib.Spectral.normSq_eq_eigen_sum H.adjCountMatrix hA
      (indicatorVec (Finset.univ : Finset V))
  rw [hpars] at hnormpos
  have hex : ∃ i : V, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ V),
      indicatorVec (Finset.univ : Finset V)⟫ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : (∑ i, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ V),
        indicatorVec (Finset.univ : Finset V)⟫ ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hcon i]; ring)
    rw [hz] at hnormpos
    exact lt_irrefl _ hnormpos
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ?_, hi₀⟩
  have hrel := ForMathlib.Spectral.eigen_inner_relation_of_eigenvector H.adjCountMatrix hA (D : ℝ)
      (indicatorVec (Finset.univ : Finset V)) hone i₀
  exact mul_right_cancel₀ hi₀ hrel

omit [DecidableEq S] in
/-- If the adjacency quadratic form of `H` has a two-sided gap bound `≤ lam` on the
orthogonal complement of `𝟙`, and `i₀` carries the eigenvalue `D > lam`, then every other
eigenbasis index `i ≠ i₀` has a vanishing eigen-coordinate of `𝟙`.

Proof: if the coordinate at `i` were nonzero, the eigen-relation would force
`eigenvalue i = D` too; then the vector
`w = a i • (basis i₀) - a i₀ • (basis i)` is a nonzero `D`-eigenvector
orthogonal to `𝟙`, so the quadratic-form gap bound would force `D ≤ lam`,
contradicting `lam < D`. -/
theorem keystone_coeff_eq_zero_of_ne [Nonempty V] (H : ConstraintGraph V S) (D : ℕ) (lam : ℝ)
    (hltD : lam < (D : ℝ))
    (hone : Matrix.toEuclideanLin H.adjCountMatrix (indicatorVec (Finset.univ : Finset V)) =
      (D : ℝ) • indicatorVec (Finset.univ : Finset V))
    (hquad : ∀ x : EuclideanSpace ℝ V, ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
      |⟪x, Matrix.toEuclideanLin H.adjCountMatrix x⟫| ≤ lam * ‖x‖ ^ 2)
    {i₀ i : V} (hval0 : H.isHermitian_adjCountMatrix.eigenvalues i₀ = (D : ℝ)) (hne : i ≠ i₀) :
    ⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
        indicatorVec (Finset.univ : Finset V)⟫ = 0 := by
  classical
  set hA := H.isHermitian_adjCountMatrix with hAdef
  by_contra hai
  set a : V → ℝ := fun j => ⟪(hA.eigenvectorBasis j : EuclideanSpace ℝ V),
      indicatorVec (Finset.univ : Finset V)⟫ with ha
  have hrel := ForMathlib.Spectral.eigen_inner_relation_of_eigenvector H.adjCountMatrix hA (D : ℝ)
      (indicatorVec (Finset.univ : Finset V)) hone i
  have hvali : hA.eigenvalues i = (D : ℝ) := mul_right_cancel₀ hai hrel
  set w : EuclideanSpace ℝ V :=
      a i • (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V) -
        a i₀ • (hA.eigenvectorBasis i : EuclideanSpace ℝ V) with hw
  have hw0 : w ≠ 0 := by
    intro hzero
    have heq : a i • (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = a i₀ • (hA.eigenvectorBasis i : EuclideanSpace ℝ V) := by
      rwa [hw, sub_eq_zero] at hzero
    have hstep := congrArg (fun y => ⟪(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V), y⟫) heq
    simp only [inner_smul_right] at hstep
    rw [hA.eigenvectorBasis.orthonormal.inner_eq_zero (Ne.symm hne), mul_zero,
      real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i₀] at hstep
    norm_num at hstep
    exact hai hstep
  have hAw : Matrix.toEuclideanLin H.adjCountMatrix w = (D : ℝ) • w := by
    have e1 := ForMathlib.Spectral.toEuclideanLin_eigenvectorBasis H.adjCountMatrix hA i₀
    have e2 := ForMathlib.Spectral.toEuclideanLin_eigenvectorBasis H.adjCountMatrix hA i
    rw [hw, map_sub, map_smul, map_smul, e1, e2, hval0, hvali, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul, mul_comm (a i) (D : ℝ), mul_comm (a i₀) (D : ℝ)]
  have hperp : ⟪indicatorVec (Finset.univ : Finset V), w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        (indicatorVec (Finset.univ : Finset V)),
      real_inner_comm (hA.eigenvectorBasis i : EuclideanSpace ℝ V)
        (indicatorVec (Finset.univ : Finset V))]
    ring
  have hbound := hquad w hperp
  have hquadeq : ⟪w, Matrix.toEuclideanLin H.adjCountMatrix w⟫ = (D : ℝ) * ‖w‖ ^ 2 := by
    rw [hAw, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hquadeq] at hbound
  have hnormsq_pos : (0 : ℝ) < ‖w‖ ^ 2 := by
    have hwne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    positivity
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D : ℝ) * ‖w‖ ^ 2)] at hbound
  nlinarith [hbound, hnormsq_pos, hltD]

omit [DecidableEq S] in
/-- If the eigen-coordinate of `𝟙` at index `i` vanishes, the quadratic-form gap bound
applied at the unit eigenvector `basis i` gives `|eigenvalue i| ≤ lam`. -/
theorem keystone_gap_of_perp (H : ConstraintGraph V S) (lam : ℝ)
    (hquad : ∀ x : EuclideanSpace ℝ V, ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
      |⟪x, Matrix.toEuclideanLin H.adjCountMatrix x⟫| ≤ lam * ‖x‖ ^ 2)
    {i : V}
    (hperp : ⟪indicatorVec (Finset.univ : Finset V),
        (H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)⟫ = 0) :
    |H.eigenvalues i| ≤ lam := by
  have hbound := hquad (H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)
    hperp
  rw [quadForm_at_eigenvector H i] at hbound
  have hnorm : ‖(H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)‖ = 1 :=
    H.isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.1 i
  rw [hnorm] at hbound
  simpa using hbound

omit [DecidableEq S] in
/-- If the eigen-coordinate of `𝟙` vanishes at every index but
`i₀`, expanding `𝟙` in the orthonormal eigenbasis collapses to the single term
`a i₀ • basis i₀`, so `basis i₀` is proportional to `𝟙` with scale `(a i₀)⁻¹`. -/
theorem keystone_alignment [Nonempty V] (H : ConstraintGraph V S)
    {i₀ : V}
    (hi₀ne0 : ⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
        indicatorVec (Finset.univ : Finset V)⟫ ≠ 0)
    (hzero : ∀ i : V, i ≠ i₀ →
      ⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
          indicatorVec (Finset.univ : Finset V)⟫ = 0) :
    (H.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      (⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
          indicatorVec (Finset.univ : Finset V)⟫)⁻¹ •
        indicatorVec (Finset.univ : Finset V) := by
  classical
  set hA := H.isHermitian_adjCountMatrix with hAdef
  set u : EuclideanSpace ℝ V := indicatorVec (Finset.univ : Finset V) with hu
  have hsum : (∑ i, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ V), u⟫ •
      (hA.eigenvectorBasis i : EuclideanSpace ℝ V)) = u := hA.eigenvectorBasis.sum_repr' u
  have hreduce : (∑ i, ⟪(hA.eigenvectorBasis i : EuclideanSpace ℝ V), u⟫ •
      (hA.eigenvectorBasis i : EuclideanSpace ℝ V)) =
      ⟪(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V), u⟫ •
        (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V) := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hine; rw [hzero i hine]; simp
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hreduce] at hsum
  nth_rewrite 2 [← hsum]
  rw [smul_smul, inv_mul_cancel₀ hi₀ne0, one_smul]

omit [DecidableEq S] in
/-- **A signed spectral-gap witness from a quadratic-form gap.** A two-sided quadratic-form
gap bound `≤ lam` on the
orthogonal complement of `𝟙`, together with `𝟙` being a `D`-eigenvector and
`lam < D`, gives a `SignedSpectralGapWitness H D lam`, with no
irreducibility or connectivity hypothesis. -/
theorem signedWitness_of_quadGap [Nonempty V] (H : ConstraintGraph V S) (D : ℕ) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hltD : lam < (D : ℝ))
    (hone : Matrix.toEuclideanLin H.adjCountMatrix (indicatorVec (Finset.univ : Finset V)) =
      (D : ℝ) • indicatorVec (Finset.univ : Finset V))
    (hquad : ∀ x : EuclideanSpace ℝ V, ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
      |⟪x, Matrix.toEuclideanLin H.adjCountMatrix x⟫| ≤ lam * ‖x‖ ^ 2) :
    Nonempty (SignedSpectralGapWitness H D lam) := by
  classical
  obtain ⟨i₀, hval0, hi₀ne0⟩ := keystone_exists_topIndex H D hone
  have hzero : ∀ i : V, i ≠ i₀ →
      ⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
          indicatorVec (Finset.univ : Finset V)⟫ = 0 :=
    fun i hne => keystone_coeff_eq_zero_of_ne H D lam hltD hone hquad hval0 hne
  have htop := keystone_alignment H hi₀ne0 hzero
  set topScale : ℝ :=
      (⟪(H.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
          indicatorVec (Finset.univ : Finset V)⟫)⁻¹ with hts
  refine ⟨{
    lam_nonneg := hlam0
    i₀ := i₀
    topScale := topScale
    top_eigenvector_signed := htop
    top_scale_sq := sq_scale_mul_card i₀ topScale htop
    top_eigenvalue := hval0
    gap_lt := hltD
    gap := fun i hne => keystone_gap_of_perp H lam hquad
      (by rw [real_inner_comm]; exact hzero i hne)
  }⟩

/-! ## Part D: the graph-sum spectral theorem -/

omit [DecidableEq S] in
/-- `𝟙` remains an eigenvector of the summed adjacency matrix `A(G + X)`, at the
summed degree `dG + dX`. -/
theorem toEuclideanLin_add_indicatorVec_univ {G X : ConstraintGraph V S} {dG dX : ℕ}
    (hregG : G.IsRegularWithLoops dG) (hregX : X.IsRegularWithLoops dX) :
    Matrix.toEuclideanLin (G + X).adjCountMatrix (indicatorVec (Finset.univ : Finset V)) =
      ((dG + dX : ℕ) : ℝ) • indicatorVec (Finset.univ : Finset V) :=
  toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq (hregG.add hregX)

omit [DecidableEq S] in
/-- **The operator-norm bound.**  On the orthogonal complement of `𝟙`, the
quadratic form of `A(G + X)` splits additively as `A(G) + A(X)`, so its two-sided
gap bound is `dG` (from `G`'s regularity alone, Part B) plus `lamX` (from `X`'s
signed spectral-gap witness, Part B). -/
theorem abs_quadForm_add_le {G X : ConstraintGraph V S} {dG dX : ℕ} {lamX : ℝ}
    (hregG : G.IsRegularWithLoops dG) (W : SignedSpectralGapWitness X dX lamX)
    (x : EuclideanSpace ℝ V) (hx : ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0) :
    |⟪x, Matrix.toEuclideanLin (G + X).adjCountMatrix x⟫| ≤ ((dG : ℝ) + lamX) * ‖x‖ ^ 2 := by
  have hsplit : Matrix.toEuclideanLin (G + X).adjCountMatrix x =
      Matrix.toEuclideanLin G.adjCountMatrix x + Matrix.toEuclideanLin X.adjCountMatrix x := by
    rw [adjCountMatrix_add, map_add, LinearMap.add_apply]
  rw [hsplit, inner_add_right]
  calc |⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ +
        ⟪x, Matrix.toEuclideanLin X.adjCountMatrix x⟫|
      ≤ |⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫| +
          |⟪x, Matrix.toEuclideanLin X.adjCountMatrix x⟫| := abs_add_le _ _
    _ ≤ (dG : ℝ) * ‖x‖ ^ 2 + lamX * ‖x‖ ^ 2 :=
        add_le_add (abs_quadForm_le_degree hregG x) (abs_quadForm_le_of_perp_allOnes W x hx)
    _ = ((dG : ℝ) + lamX) * ‖x‖ ^ 2 := by ring

omit [DecidableEq S] in
/-- **The graph-sum spectral theorem.** Adding the edges of a
`dX`-regular expander `X` with signed spectral-gap witness `(dX, lamX)` to a
`dG`-regular-with-loops constraint graph `G` yields a
`SignedSpectralGapWitness (G + X) (dG + dX) (dG + lamX)`, the form of the spectral
hypotheses `hb`/`hgap` of the lazy powering argument. -/
theorem signedSpectralGapWitness_add [Nonempty V] {G X : ConstraintGraph V S} {dG dX : ℕ}
    {lamX : ℝ} (hregG : G.IsRegularWithLoops dG) (hregX : X.IsRegularWithLoops dX)
    (W : SignedSpectralGapWitness X dX lamX) :
    Nonempty (SignedSpectralGapWitness (G + X) (dG + dX) ((dG : ℝ) + lamX)) := by
  have hone := toEuclideanLin_add_indicatorVec_univ hregG hregX
  have hquad : ∀ x : EuclideanSpace ℝ V, ⟪indicatorVec (Finset.univ : Finset V), x⟫ = 0 →
      |⟪x, Matrix.toEuclideanLin (G + X).adjCountMatrix x⟫| ≤ ((dG : ℝ) + lamX) * ‖x‖ ^ 2 :=
    fun x hx => abs_quadForm_add_le hregG W x hx
  have hlam0 : (0 : ℝ) ≤ (dG : ℝ) + lamX := add_nonneg (Nat.cast_nonneg dG) W.lam_nonneg
  have hltD : (dG : ℝ) + lamX < ((dG + dX : ℕ) : ℝ) := by
    push_cast
    linarith [W.gap_lt]
  exact signedWitness_of_quadGap (G + X) (dG + dX) ((dG : ℝ) + lamX) hlam0 hltD hone hquad

end ConstraintGraph
end
end PCP.Dinur
