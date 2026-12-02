import PCP.Dinur.Spectral.CountedSelfLoop
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Perron simplicity: the all-ones vector is the top eigenvector

This file proves the spectral fact behind the expander arguments of Dinur, *The PCP theorem by
gap amplification* (Theorem 2.3 and Corollary 2.4): for a connected `d`-regular
`ConstraintGraph G`, there is a top eigenindex `i₀` with `eigenvectorBasis i₀ = c • 𝟙`, that
is, the top eigenspace is spanned by the all-ones vector (**Perron simplicity** for connected
graphs). It supplies the `hb` hypothesis of `crossTerm_le_assembled` (through
`eigenCoord_perpVec_eq_zero`) and the field `SpectralGapWitness.top_eigenvector`.

Mathlib provides irreducibility of matrices (`Matrix.IsIrreducible`,
`Matrix.isIrreducible_iff_exists_pow_pos`) but no Perron–Frobenius simplicity theorem.
This file proves:

* **[1] The all-ones eigenvector:** `𝟙_univ` is an eigenvector at eigenvalue `d` (the
  degree), `d` is the *top* eigenvalue (every eigenvalue is `≤ d`), and the normalized
  `(√|V|)⁻¹ • 𝟙` is a *unit* eigenvector:
  `toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq`, `norm_indicatorVec_univ`,
  `norm_normalizedAllOnes_eq_one`, and the existence of a top index `i₀` with
  `eigenvalues i₀ = d` (`exists_top_index_eq_degree`).

* **[2] Max-coordinate propagation:** if `A x = d • x` for a `d`-regular nonnegative
  adjacency matrix and `v` is a global argmax of `x`, then every neighbour `u`
  (with `adjCount v u > 0`) also attains the max, `x u = x v` (`eq_max_of_adjCount_pos`).
  This is the local step of the Perron-uniqueness argument.

* **[3] Simplicity under connectivity:** if `G.adjCountMatrix.IsIrreducible` (the
  underlying digraph is strongly connected; for a symmetric adjacency this is graph
  connectedness), any `d`-eigenvector is constant, hence proportional to `𝟙`, and the
  orthonormal eigenbasis member at a top index is `±(√|V|)⁻¹ • 𝟙`. The propagation from
  the local step [2] across the strongly connected digraph uses
  `Matrix.isIrreducible_iff_exists_pow_pos`. The exact positive normalization
  `(√|V|)⁻¹ • 𝟙` (`exists_top_index_eigenvectorBasis_eq_normalizedAllOnes`) also takes
  the sign hypothesis `hsign`, since mathlib's sorted eigenbasis fixes eigenvectors only
  up to sign.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## [1] `𝟙` is a top (Perron) eigenvector at eigenvalue `d` -/

/-- The Euclidean-linear action of `G.adjCountMatrix` on the all-ones indicator
vector is `d • 𝟙_univ` for a `d`-regular graph: `toEuclideanLin A 𝟙 = d • 𝟙`.
This restates `MixingLemma.allOnes_eigen` (`A *ᵥ 𝟙 = d·𝟙`) in the
`EuclideanSpace`/`toEuclideanLin` form used by the eigen-identification lemmas. -/
theorem toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d) :
    Matrix.toEuclideanLin G.adjCountMatrix
        (indicatorVec (Finset.univ : Finset V)) =
      ((d : ℝ)) • indicatorVec (Finset.univ : Finset V) := by
  have hone : (WithLp.equiv 2 (V → ℝ)) (indicatorVec (Finset.univ : Finset V))
      = (fun _ : V => (1 : ℝ)) := by
    funext i; simp [indicatorVec]
  rw [← ForMathlib.Spectral.toEuclideanLin_apply']
  rw [hone, allOnes_eigen G d hreg]
  apply (WithLp.equiv 2 (V → ℝ)).injective
  funext i
  simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply]
  rw [show (((d : ℝ)) • indicatorVec (Finset.univ : Finset V)) i
        = ((d : ℝ)) * indicatorVec (Finset.univ : Finset V) i from rfl]
  rw [indicatorVec_apply]
  simp

/-- **[1] Top-index existence.**  For a `d`-regular graph `G` on a nonempty vertex
type, there is a sorted-eigenbasis index `i₀` carrying the top eigenvalue `d`
(`eigenvalues i₀ = d`), and every eigenvalue is `≤ d` (`eigenvalues_le_degree`).
Hence `i₀` is a Perron (top) index. -/
theorem exists_top_index_eq_degree [Nonempty V] {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) :
    ∃ i₀ : V, G.eigenvalues i₀ = (d : ℝ) ∧ ∀ i : V, G.eigenvalues i ≤ (d : ℝ) := by
  obtain ⟨i₀, hi₀⟩ :=
    ForMathlib.Spectral.exists_eigenvalue_eq_of_eigenvector
      G.adjCountMatrix G.isHermitian_adjCountMatrix
      ((d : ℝ)) (indicatorVec (Finset.univ : Finset V))
      indicatorVec_univ_ne_zero
      (toEuclideanLin_adjCountMatrix_indicatorVec_univ_eq hreg)
  exact ⟨i₀, hi₀, fun i => eigenvalues_le_degree hreg i⟩

/-! ## The normalized all-ones unit vector `(√|V|)⁻¹ • 𝟙` -/

/-- `‖𝟙_univ‖² = |V|`: the squared norm of the all-ones indicator vector is the
number of vertices. -/
theorem norm_sq_indicatorVec_univ :
    ‖indicatorVec (Finset.univ : Finset V)‖ ^ 2 = (Fintype.card V : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_indicatorVec]
  simp [Finset.card_univ]

/-- `‖𝟙_univ‖ = √|V|`. -/
theorem norm_indicatorVec_univ :
    ‖indicatorVec (Finset.univ : Finset V)‖ = Real.sqrt (Fintype.card V) := by
  have h := norm_sq_indicatorVec_univ (V := V)
  rw [← Real.sqrt_sq (norm_nonneg _), h]

/-- The normalized all-ones vector `(√|V|)⁻¹ • 𝟙` has unit norm (for nonempty `V`). -/
theorem norm_normalizedAllOnes_eq_one [Nonempty V] :
    ‖(Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V)‖ = 1 := by
  rw [norm_smul, norm_indicatorVec_univ, Real.norm_eq_abs]
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card V) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Fintype.card_pos
  rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

/-! ## [2] The combinatorial core of simplicity: max-coordinate propagation

The local Perron step.  If `x` is a `d`-eigenvector of the adjacency action
(`toEuclideanLin A x = d • x`) of a `d`-regular graph, the pointwise eigen-relation
at a vertex `v` reads `∑_u adjCount v u · x u = d · x v`.  Combined with the row sum
`∑_u adjCount v u = d` and nonnegativity `adjCount ≥ 0`, this forces every neighbour
`u` of an argmax vertex `v` to also attain the max: `adjCount v u > 0 → x u = x v`.
-/

/-- The pointwise eigen-relation of a `d`-eigenvector: if
`toEuclideanLin A x = d • x` then at every vertex `v`,
`∑ u, adjCount v u · (x u) = d · x v`. -/
theorem sum_adjCount_mul_eq_of_eigen {G : ConstraintGraph V S} {d : ℕ}
    {x : EuclideanSpace ℝ V}
    (hx : Matrix.toEuclideanLin G.adjCountMatrix x = (d : ℝ) • x) (v : V) :
    (∑ u : V, (G.adjCount v u : ℝ) * x u) = (d : ℝ) * x v := by
  have hpt : (Matrix.toEuclideanLin G.adjCountMatrix x) v = ((d : ℝ) • x) v := by
    rw [hx]
  rw [← ForMathlib.Spectral.toEuclideanLin_apply'] at hpt
  simp only [WithLp.equiv_symm_apply, WithLp.ofLp_toLp] at hpt
  rw [Matrix.mulVec] at hpt
  simp only [dotProduct, adjCountMatrix, Matrix.of_apply, WithLp.equiv_apply] at hpt
  exact hpt

/-- **The slack-sum identity.**  Let `x` be a `d`-eigenvector
(`toEuclideanLin A x = d • x`) of a `d`-regular graph.  Then at every vertex `v` the
"slack" sum `∑ u, adjCount v u · (x v − x u)` is zero (the eigen-relation balances
the row-sum-weighted average of `x` against `x v`).  When `v` is an argmax of `x`
every summand is nonnegative, so each must vanish — the content of
`eq_max_of_adjCount_pos`. -/
theorem sum_adjCount_slack_eq_zero {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) {x : EuclideanSpace ℝ V}
    (hx : Matrix.toEuclideanLin G.adjCountMatrix x = (d : ℝ) • x)
    (v : V) :
    (∑ u : V, (G.adjCount v u : ℝ) * (x v - x u)) = 0 := by
  have heigen := sum_adjCount_mul_eq_of_eigen hx v
  have hrow : (∑ u : V, (G.adjCount v u : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_sum, hreg v]
  -- ∑ adjCount v u · (x v − x u) = (∑ adjCount v u) · x v − ∑ adjCount v u · x u
  have hsplit : (∑ u : V, (G.adjCount v u : ℝ) * (x v - x u)) =
      (∑ u : V, (G.adjCount v u : ℝ)) * x v -
        (∑ u : V, (G.adjCount v u : ℝ) * x u) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hsplit, hrow, heigen]
  ring

/-- **[2] Max-coordinate propagation (the local Perron step).**  Let `x` be a
`d`-eigenvector (`toEuclideanLin A x = d • x`) of a `d`-regular graph, and let `v`
be a global argmax of `x`.  Then every neighbour `u` of `v` (`adjCount v u > 0`)
also attains the max: `x u = x v`.

Proof: the slack sum `∑ u, adjCount v u · (x v − x u)` is zero
(`sum_adjCount_slack_eq_zero`), and each term is `≥ 0` (nonnegative count times
nonnegative slack), so every term vanishes; for a neighbour the count is positive,
forcing the slack `x v − x u = 0`. -/
theorem eq_max_of_adjCount_pos {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) {x : EuclideanSpace ℝ V}
    (hx : Matrix.toEuclideanLin G.adjCountMatrix x = (d : ℝ) • x)
    (v : V) (hv : ∀ u : V, x u ≤ x v)
    (u : V) (hu : 0 < G.adjCount v u) :
    x u = x v := by
  have hzero := sum_adjCount_slack_eq_zero hreg hx v
  -- every summand is nonnegative
  have hnonneg : ∀ w ∈ (Finset.univ : Finset V),
      (0 : ℝ) ≤ (G.adjCount v w : ℝ) * (x v - x w) := by
    intro w _
    have h1 : (0 : ℝ) ≤ (G.adjCount v w : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ x v - x w := by linarith [hv w]
    exact mul_nonneg h1 h2
  -- a nonneg sum that is zero forces each term to be zero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero u (Finset.mem_univ u)
  -- adjCount v u > 0, so the slack factor is zero
  have hcu : (0 : ℝ) < (G.adjCount v u : ℝ) := by exact_mod_cast hu
  have : x v - x u = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h (ne_of_gt hcu)
    · exact h
  linarith

/-! ## Generic argmax forcing for a nonnegative, constant-row-sum matrix

To propagate the max across a *walk* (not just a single edge) we abstract the local
step to an arbitrary nonnegative matrix `M` with constant row sum `r` and
eigenvector relation `M *ᵥ x = r • x`. Applied with `M = A^k` (whose row sums are
`d^k` and which has `x` as a `d^k`-eigenvector) this becomes max-propagation along
length-`k` walks, the global Perron step. These lemmas are purely matrix-level. -/

omit [DecidableEq V] in
/-- Generic argmax forcing.  Let `M` be a matrix with nonnegative entries
(`hnn`), constant row sum `r` (`hrow`), and let `x : V → ℝ` satisfy
`M *ᵥ x = r • x` (`heig`).  If `v` is a global argmax of `x` (`hv`), then every
`u` with `0 < M v u` attains the max: `x u = x v`. -/
theorem eq_of_mulVec_pos_generic {M : Matrix V V ℝ} {r : ℝ} {x : V → ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, (∑ j : V, M i j) = r)
    (heig : M *ᵥ x = r • x) (v : V) (hv : ∀ u : V, x u ≤ x v)
    (u : V) (hu : 0 < M v u) :
    x u = x v := by
  -- pointwise eigen-relation at v: ∑ w, M v w * x w = r * x v
  have heigen : (∑ w : V, M v w * x w) = r * x v := by
    have hpt : (M *ᵥ x) v = (r • x) v := by rw [heig]
    rwa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hpt
  -- slack sum is zero
  have hslack : (∑ w : V, M v w * (x v - x w)) = 0 := by
    have hsplit : (∑ w : V, M v w * (x v - x w)) =
        (∑ w : V, M v w) * x v - (∑ w : V, M v w * x w) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hrow v, heigen]; ring
  -- each summand nonnegative
  have hnonneg : ∀ w ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ M v w * (x v - x w) := by
    intro w _
    exact mul_nonneg (hnn v w) (by linarith [hv w])
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hslack u (Finset.mem_univ u)
  have : x v - x u = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h (ne_of_gt hu)
    · exact h
  linarith

/-- The powers of a nonnegative matrix have nonnegative entries. -/
theorem pow_nonneg_entries {M : Matrix V V ℝ} (hnn : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  intro i j
  exact Matrix.pow_apply_nonneg hnn k i j

/-- If `M *ᵥ x = r • x` then `M^k *ᵥ x = r^k • x` (the eigenvector relation lifts to
powers). -/
theorem pow_mulVec_eq {M : Matrix V V ℝ} {r : ℝ} {x : V → ℝ}
    (heig : M *ᵥ x = r • x) (k : ℕ) :
    (M ^ k) *ᵥ x = (r ^ k) • x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, pow_succ]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- If `M` has constant row sum `r` then `M^k` has constant row sum `r^k`.
Proof: `M^k *ᵥ 𝟙 = r^k • 𝟙` (from `pow_mulVec_eq` with the all-ones eigenvector),
and a row sum is the value of `M^k *ᵥ 𝟙`. -/
theorem pow_rowSum {M : Matrix V V ℝ} {r : ℝ}
    (hrow : ∀ i, (∑ j : V, M i j) = r) (k : ℕ) :
    ∀ i, (∑ j : V, (M ^ k) i j) = r ^ k := by
  have hone : M *ᵥ (fun _ : V => (1 : ℝ)) = r • (fun _ : V => (1 : ℝ)) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, mul_one]
    exact hrow i
  have hpow := pow_mulVec_eq hone k
  intro i
  have hpt : ((M ^ k) *ᵥ (fun _ : V => (1 : ℝ))) i = ((r ^ k) • (fun _ : V => (1 : ℝ))) i := by
    rw [hpow]
  rw [Matrix.mulVec, dotProduct] at hpt
  simp only [mul_one, Pi.smul_apply, smul_eq_mul] at hpt
  exact hpt

/-- **Walk-level max propagation.**  If `x` is a `d^k`-eigenvector of `M^k` (where `M`
is nonnegative with constant row sum `r`), `v` is a global argmax, and
`0 < (M^k) v u`, then `x u = x v`.  This is `eq_of_mulVec_pos_generic` instantiated
at the power `M^k`. -/
theorem eq_of_pow_mulVec_pos {M : Matrix V V ℝ} {r : ℝ} {x : V → ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, (∑ j : V, M i j) = r)
    (heig : M *ᵥ x = r • x) (v : V) (hv : ∀ u : V, x u ≤ x v)
    (k : ℕ) (u : V) (hu : 0 < (M ^ k) v u) :
    x u = x v :=
  eq_of_mulVec_pos_generic (pow_nonneg_entries hnn k) (pow_rowSum hrow k)
    (pow_mulVec_eq heig k) v hv u hu

/-! ## [3] Perron simplicity under irreducibility (connectivity)

Under irreducibility of the (nonnegative, symmetric) adjacency matrix (the
underlying digraph is strongly connected, which for the symmetric `adjCountMatrix`
is graph connectedness), the max propagates from an argmax vertex to *every*
vertex (via `isIrreducible_iff_exists_pow_pos`), so any `d`-eigenvector is constant,
hence a scalar multiple of the all-ones vector. -/

/-- **[3] Perron uniqueness: a `d`-eigenvector of an irreducible regular graph is
constant.**  If `G.adjCountMatrix` is irreducible (strongly connected digraph of
positive entries), `G` is `d`-regular, and `M *ᵥ x = d • x`, then `x` is constant:
`x u = x v` for all `u, v`.

Proof: pick a global argmax `v₀` (it exists since `V` is finite nonempty); for any
`u`, irreducibility gives `k > 0` with `(M^k) v₀ u > 0`, and walk-level propagation
forces `x u = x v₀`.  Hence every coordinate equals `x v₀`. -/
theorem eigenvector_const_of_irreducible [Nonempty V] {G : ConstraintGraph V S}
    {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (hirr : G.adjCountMatrix.IsIrreducible) {x : V → ℝ}
    (heig : G.adjCountMatrix *ᵥ x = (d : ℝ) • x) :
    ∀ u v : V, x u = x v := by
  classical
  -- nonnegativity of adjCountMatrix entries
  have hnn : ∀ i j, 0 ≤ G.adjCountMatrix i j := fun i j => Nat.cast_nonneg _
  have hrow : ∀ i, (∑ j : V, G.adjCountMatrix i j) = (d : ℝ) := by
    intro i
    simp only [adjCountMatrix, Matrix.of_apply]
    rw [← Nat.cast_sum, hreg i]
  -- global argmax vertex
  obtain ⟨v₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) x Finset.univ_nonempty
  have hv : ∀ u : V, x u ≤ x v₀ := fun u => hmax u (Finset.mem_univ u)
  -- every coordinate equals x v₀
  have hall : ∀ u : V, x u = x v₀ := by
    intro u
    obtain ⟨k, _, hk⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hirr v₀ u
    exact eq_of_pow_mulVec_pos hnn hrow heig v₀ hv k u hk
  intro u v
  rw [hall u, hall v]

/-- A vector in `EuclideanSpace ℝ V` whose coordinate function is constant `c`
equals `c • 𝟙_univ`. -/
theorem eq_smul_indicatorVec_univ_of_const (y : EuclideanSpace ℝ V) (c : ℝ)
    (hconst : ∀ i : V, y i = c) :
    y = c • indicatorVec (Finset.univ : Finset V) := by
  apply (WithLp.equiv 2 (V → ℝ)).injective
  funext i
  have hy : (WithLp.equiv 2 (V → ℝ)) y i = c := hconst i
  rw [hy]
  show c = (c • indicatorVec (Finset.univ : Finset V)) i
  simp [indicatorVec_apply]

/-- **[3] Perron top eigenvector, up to scale.** For a
`d`-regular graph `G` on a nonempty vertex type whose adjacency matrix is
irreducible (connected), the eigenbasis member at *any* top index `i₀` (an index
with `eigenvalues i₀ = d`) is a scalar multiple of the all-ones vector:
`eigenvectorBasis i₀ = c • 𝟙` for some `c`.

This is the form of the `hb` hypothesis of `crossTerm_le_assembled` (used via
`eigenCoord_perpVec_eq_zero`), and the up-to-scale form of the Cheeger
`SpectralGapWitness.top_eigenvector` field. The `c` is `±(√|V|)⁻¹` (the sign is not
fixed by mathlib's sorted eigenbasis); the absolute value is fixed by
`‖eigenvectorBasis i₀‖ = 1`. -/
theorem exists_eigenvectorBasis_top_eq_smul_allOnes [Nonempty V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (hirr : G.adjCountMatrix.IsIrreducible) (i₀ : V)
    (hval : G.eigenvalues i₀ = (d : ℝ)) :
    ∃ c : ℝ, (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V) := by
  set hA := G.isHermitian_adjCountMatrix
  -- the eigenbasis member is a `d`-eigenvector at the function (`ofLp`) level
  have heig : G.adjCountMatrix *ᵥ (hA.eigenvectorBasis i₀).ofLp
      = (d : ℝ) • (hA.eigenvectorBasis i₀).ofLp := by
    have h := hA.mulVec_eigenvectorBasis i₀
    rw [show hA.eigenvalues i₀ = G.eigenvalues i₀ from rfl, hval] at h
    exact h
  -- hence its coordinate function is constant
  have hconst := eigenvector_const_of_irreducible hreg hirr heig
  refine ⟨(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V) (Classical.arbitrary V), ?_⟩
  apply eq_smul_indicatorVec_univ_of_const
  intro i
  exact hconst i (Classical.arbitrary V)

/-- The scale `c` in `eigenvectorBasis i₀ = c • 𝟙` has `|c| = (√|V|)⁻¹`, fixed by the
unit norm of the eigenbasis member. (The *sign* of `c` is not determined by the Perron
data: mathlib's sorted eigenbasis fixes eigenvectors only up to sign.) -/
theorem abs_scale_eq_of_eigenvectorBasis_eq_smul [Nonempty V]
    {G : ConstraintGraph V S} (i₀ : V) (c : ℝ)
    (hb : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V)) :
    |c| = (Real.sqrt (Fintype.card V))⁻¹ := by
  set hA := G.isHermitian_adjCountMatrix
  have hnorm : ‖(hA.eigenvectorBasis i₀ : EuclideanSpace ℝ V)‖ = 1 :=
    hA.eigenvectorBasis.orthonormal.1 i₀
  rw [hb, norm_smul, norm_indicatorVec_univ, Real.norm_eq_abs] at hnorm
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card V) := by
    apply Real.sqrt_pos.mpr; exact_mod_cast Fintype.card_pos
  -- |c| * √|V| = 1 ⟹ |c| = (√|V|)⁻¹
  field_simp
  linarith [hnorm]

/-- **The sign dichotomy of the Perron scale.** The scale `c` in
`eigenvectorBasis i₀ = c • 𝟙` is exactly `±(√|V|)⁻¹`: either the positive
normalized all-ones vector or its negation. Since `|c| = (√|V|)⁻¹`, the only two values
are `c = (√|V|)⁻¹` and `c = -(√|V|)⁻¹`; which one mathlib's sorted eigenbasis selects
is not determined (mathlib has no Perron–Frobenius eigenvector-positivity theorem). -/
theorem scale_eq_or_eq_neg_of_eigenvectorBasis_eq_smul [Nonempty V]
    {G : ConstraintGraph V S} (i₀ : V) (c : ℝ)
    (hb : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V)) :
    c = (Real.sqrt (Fintype.card V))⁻¹ ∨ c = -(Real.sqrt (Fintype.card V))⁻¹ := by
  have habs := abs_scale_eq_of_eigenvectorBasis_eq_smul i₀ c hb
  rcases abs_cases c with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; rw [← h1, habs]
  · right; rw [habs] at h1; linarith [h1]

/-- **The exact Cheeger `top_eigenvector` form, given the sign.** If the eigenbasis
member at a top index `i₀` is `c • 𝟙` with `c` *nonnegative*
(`exists_eigenvectorBasis_top_eq_smul_allOnes` provides the `c • 𝟙` shape; `0 ≤ c`
is the Perron sign normalization), then it is exactly the normalized
all-ones vector `(√|V|)⁻¹ • 𝟙`, the `SpectralGapWitness.top_eigenvector` field. -/
theorem eigenvectorBasis_top_eq_normalizedAllOnes_of_nonneg [Nonempty V]
    {G : ConstraintGraph V S} (i₀ : V) (c : ℝ) (hc : 0 ≤ c)
    (hb : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V)) :
    (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V) := by
  have habs := abs_scale_eq_of_eigenvectorBasis_eq_smul i₀ c hb
  rw [abs_of_nonneg hc] at habs
  rw [hb, habs]

/-! ## The Perron top-eigenvector witness from connectivity

Combining [1] and [3]: for a connected (`irreducible`) `d`-regular graph there is a top
index `i₀` (eigenvalue `d`) whose eigenbasis member is a scalar multiple of the
all-ones vector. This is the data needed by the cross-term bound (via `eigenCoord`)
and by the Cheeger `top_eigenvector` field, up to the sign of `c`. -/

/-- **Perron top eigenvector from connectivity (up to scale).** For a connected
(`adjCountMatrix.IsIrreducible`) `d`-regular graph on a nonempty vertex type, there is a
top index `i₀` with eigenvalue `d` whose eigenbasis member is `c • 𝟙` for some `c` (with
`|c| = (√|V|)⁻¹`). This gives the `hb` hypothesis of `crossTerm_le_assembled` and the
up-to-scale Cheeger top-eigenvector fact. -/
theorem exists_top_index_eigenvectorBasis_eq_smul_allOnes [Nonempty V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (hirr : G.adjCountMatrix.IsIrreducible) :
    ∃ (i₀ : V) (c : ℝ), G.eigenvalues i₀ = (d : ℝ) ∧
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
        c • indicatorVec (Finset.univ : Finset V) := by
  obtain ⟨i₀, hval, _⟩ := exists_top_index_eq_degree hreg
  obtain ⟨c, hc⟩ :=
    exists_eigenvectorBasis_top_eq_smul_allOnes hreg hirr i₀ hval
  exact ⟨i₀, c, hval, hc⟩

/-- **Perron top eigenvector from connectivity (exact normalized form, sign
supplied).** For a connected `d`-regular graph on a nonempty vertex type, there is a top
index `i₀` with eigenvalue `d` whose eigenbasis member is exactly `(√|V|)⁻¹ • 𝟙`,
provided the Perron sign hypothesis `hsign` (that the all-ones scale at `i₀` is
nonnegative) holds. This is the `SpectralGapWitness.top_eigenvector` field of the Cheeger
output, from connectivity and the sign normalization. -/
theorem exists_top_index_eigenvectorBasis_eq_normalizedAllOnes [Nonempty V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (hirr : G.adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : V) (c : ℝ),
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
        c • indicatorVec (Finset.univ : Finset V) → 0 ≤ c) :
    ∃ i₀ : V, G.eigenvalues i₀ = (d : ℝ) ∧
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
        (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V) := by
  obtain ⟨i₀, c, hval, hc⟩ :=
    exists_top_index_eigenvectorBasis_eq_smul_allOnes hreg hirr
  refine ⟨i₀, hval, ?_⟩
  exact eigenvectorBasis_top_eq_normalizedAllOnes_of_nonneg i₀ c (hsign i₀ c hc) hc

end ConstraintGraph
end
end PCP.Dinur
