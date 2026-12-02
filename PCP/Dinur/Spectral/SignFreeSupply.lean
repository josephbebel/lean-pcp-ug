import PCP.Dinur.Spectral.PerronPositivity
import PCP.Dinur.Cheeger.Median
import PCP.Dinur.Spectral.PerronAllOnes
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Positive edge expansion ⟹ irreducibility, and the sign-free spectral expander

This module removes both side conditions from the spectral expander construction for the
self-looped graph in the Cheeger step of Dinur, *The PCP theorem by gap amplification*
(Corollary 2.4; module `PCP.Dinur.Cheeger.Median`):

* the Perron sign `hsign`, which is not needed for building an `Expander` by the
  sign-invariant `expander_of_irreducible`;
* connectivity / irreducibility `hirr`, derived here from the graph's *positive edge
  expansion*.

## Main results

`edgeExpansion_pos_imp_irreducible`: if `0 < G.edgeExpansion` then
`G.adjCountMatrix.IsIrreducible`.

The adjacency matrix is entrywise nonnegative and symmetric (`adjCount_symm`).  For a
nonnegative matrix, `IsIrreducible` is equivalent (mathlib
`Matrix.isIrreducible_iff_exists_pow_pos`) to: every ordered pair `(i, j)` admits a
positive integer `k` with `0 < (A ^ k) i j` — i.e. *positive-power reachability*
`Reaches G i j`.  We prove the **contrapositive**: if reachability fails for some pair,
take the reachability-closure `C` of a vertex; it is a nonempty proper out-edge-closed
set, so the smaller of `C, Cᶜ` is an admissible cut with *zero* crossing edges (the
matrix is symmetric, so a set closed under out-edges has no boundary), forcing
`edgeExpansion G ≤ 0`.

The converse-Cheeger bounds `edgeExpansion_sq_le_eigenvalue_signfree` and
`addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul` hold for a top eigenvector `c • 𝟙` of
either sign.

`signedSpectralGapWitness_of_connected_signfree` and `expander_of_connected_signfree`
produce a `SignedSpectralGapWitness` and an `Expander (Fin n) S (2*d) (cheegerLam d h)` from
positive edge expansion alone (no `hsign`, no `hirr` input): irreducibility of the
self-looped graph is derived from `edgeExpansion_pos_imp_irreducible` (edge expansion is
self-loop invariant), the top index from `exists_top_index_eq_degree`, and the gap from
the sign-free converse-Cheeger sweep `addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul`,
all fed into `expander_of_irreducible`.
-/

open scoped BigOperators

namespace PCP.Dinur
section
namespace ConstraintGraph

open Matrix Finset
open scoped RealInnerProductSpace

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## Positive-power reachability on the adjacency-matrix quiver -/

/-- **Positive-power reachability.**  `Reaches G i j` holds iff some positive power of the
adjacency matrix has a strictly positive `(i, j)` entry — equivalently (mathlib
`Matrix.pow_apply_pos_iff_nonempty_path`), there is a positive-length walk `i → j` in the
quiver of positive entries.  This is exactly the per-pair condition of
`Matrix.isIrreducible_iff_exists_pow_pos`. -/
def Reaches (G : ConstraintGraph V S) (i j : V) : Prop :=
  ∃ k > 0, 0 < (G.adjCountMatrix ^ k) i j

omit [Fintype V] in
/-- Entrywise nonnegativity of any constraint graph's adjacency matrix. -/
theorem adjCountMatrix_nonneg' (G : ConstraintGraph V S) (i j : V) :
    0 ≤ G.adjCountMatrix i j := by
  simp only [adjCountMatrix, Matrix.of_apply]
  positivity

omit [Fintype V] in
/-- Entrywise symmetry of the adjacency matrix. -/
theorem adjCountMatrix_symm_apply (G : ConstraintGraph V S) (i j : V) :
    G.adjCountMatrix i j = G.adjCountMatrix j i := by
  simp only [adjCountMatrix, Matrix.of_apply]
  exact_mod_cast G.adjCount_symm i j

/-- A single positive adjacency entry gives one-step reachability. -/
theorem reaches_of_adjCountMatrix_pos (G : ConstraintGraph V S) {i j : V}
    (h : 0 < G.adjCountMatrix i j) : G.Reaches i j :=
  ⟨1, one_pos, by rwa [pow_one]⟩

/-- **Composition of reachability.**  Super-multiplicativity of nonnegative matrix powers:
a positive `A^a` entry from `i` to `l` and a positive `A^b` entry from `l` to `j` give a
positive `A^(a+b)` entry from `i` to `j`. -/
theorem reaches_trans (G : ConstraintGraph V S) {i l j : V}
    (h1 : G.Reaches i l) (h2 : G.Reaches l j) : G.Reaches i j := by
  obtain ⟨a, ha, ha'⟩ := h1
  obtain ⟨b, hb, hb'⟩ := h2
  refine ⟨a + b, by omega, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  apply Finset.sum_pos'
  · intro x _
    exact mul_nonneg
      (Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg' G p q) a i x)
      (Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg' G p q) b x j)
  · exact ⟨l, Finset.mem_univ l, mul_pos ha' hb'⟩

/-- **Symmetry of reachability.**  Since the adjacency matrix is symmetric, so is every
power, hence reachability is symmetric. -/
theorem reaches_symm (G : ConstraintGraph V S) {i j : V} (h : G.Reaches i j) :
    G.Reaches j i := by
  obtain ⟨k, hk, hk'⟩ := h
  refine ⟨k, hk, ?_⟩
  have hsymm : (G.adjCountMatrix ^ k).IsSymm :=
    (G.isSymm_adjCountMatrix).pow k
  have heq : (G.adjCountMatrix ^ k) j i = (G.adjCountMatrix ^ k) i j := by
    conv_lhs => rw [← hsymm]
    rw [Matrix.transpose_apply]
  rwa [heq]

/-- Irreducibility is *exactly* universal reachability. -/
theorem isIrreducible_iff_forall_reaches (G : ConstraintGraph V S) :
    G.adjCountMatrix.IsIrreducible ↔ ∀ i j : V, G.Reaches i j := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j => adjCountMatrix_nonneg' G i j)]
  rfl

/-! ## The reachability-closed set and its zero cut

When `2 ≤ card V`, if reachability fails for some ordered pair, then there exist
*distinct* `a ≠ b` with `¬ Reaches a b` (otherwise composing `a → b → a` would force
`Reaches a a`, giving full reachability for the `≥ 2`-vertex type).  The
reachability-closure `C = insert a {x | Reaches a x}` is a nonempty, proper,
out-edge-closed set; its boundary carries no edges. -/

/-- If reachability is not universal on a `≥ 2`-vertex type, there is a *distinct*
unreachable pair.  (Each vertex of a `≥ 2`-vertex type has another vertex `b ≠ i`, so if
*all* distinct pairs were reachable, `i → b → i` would give `Reaches i i` too.) -/
theorem exists_distinct_not_reaches (G : ConstraintGraph V S) (hV2 : 2 ≤ Fintype.card V)
    (h : ¬ ∀ i j : V, G.Reaches i j) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Reaches a b := by
  by_contra hcon
  push Not at hcon
  -- Every distinct pair is reachable; it remains to get `Reaches i i`.
  apply h
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · -- `Reaches i i`: pick `b ≠ i` (exists since `2 ≤ card V`) and compose `i → b → i`.
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    exact reaches_trans G (hcon i b (Ne.symm hb)) (hcon b i hb)
  · exact hcon i j hij

/-- Positive edge expansion forces at least two vertices: with `card V ≤ 1` there are no
admissible (nonempty, `2|S| ≤ |V|`) cuts, so the expansion is `0`. -/
theorem two_le_card_of_edgeExpansion_pos (G : ConstraintGraph V S)
    (hpos : 0 < G.edgeExpansion) : 2 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  -- `card V ≤ 1`: every nonempty `S` has `card ≥ 1`, so `2 * card ≥ 2 > card V`,
  -- hence no admissible cut, so `edgeExpansion = 0`.
  have : G.edgeExpansion = 0 := by
    unfold edgeExpansion
    rw [dite_eq_right]
    rintro ⟨X, hX⟩
    rw [Finset.mem_filter] at hX
    obtain ⟨_, hXne, hadm⟩ := hX
    have : 1 ≤ X.card := Finset.card_pos.mpr hXne
    omega
  rw [this] at hpos; exact lt_irrefl _ hpos

open Classical in
/-- The reachability-closure of a vertex `a`: `a` together with everything it reaches. -/
noncomputable def reachClosure (G : ConstraintGraph V S) (a : V) : Finset V :=
  insert a (Finset.univ.filter (fun x => G.Reaches a x))

theorem mem_reachClosure_self (G : ConstraintGraph V S) (a : V) :
    a ∈ G.reachClosure a := Finset.mem_insert_self _ _

theorem reachClosure_nonempty (G : ConstraintGraph V S) (a : V) :
    (G.reachClosure a).Nonempty := ⟨a, mem_reachClosure_self G a⟩

/-- Membership in the closure: either you are `a`, or `a` reaches you. -/
theorem mem_reachClosure_iff (G : ConstraintGraph V S) (a x : V) :
    x ∈ G.reachClosure a ↔ x = a ∨ G.Reaches a x := by
  classical
  unfold reachClosure
  rw [Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨Finset.mem_univ _, h⟩

/-- **Out-edge closure.**  If `i` is in the reachability-closure of `a` and there is a
positive adjacency entry `i → j`, then `j` is in the closure too. -/
theorem reachClosure_closed (G : ConstraintGraph V S) (a : V) {i j : V}
    (hi : i ∈ G.reachClosure a) (hadj : 0 < G.adjCountMatrix i j) :
    j ∈ G.reachClosure a := by
  rw [mem_reachClosure_iff] at hi ⊢
  rcases hi with rfl | hreach
  · exact Or.inr (reaches_of_adjCountMatrix_pos G hadj)
  · exact Or.inr (reaches_trans G hreach (reaches_of_adjCountMatrix_pos G hadj))

/-- A distinct unreachable target `b` lies *outside* the closure of `a`. -/
theorem not_mem_reachClosure_of_not_reaches (G : ConstraintGraph V S) {a b : V}
    (hab : a ≠ b) (hnr : ¬ G.Reaches a b) : b ∉ G.reachClosure a := by
  rw [mem_reachClosure_iff]
  rintro (rfl | h)
  · exact hab rfl
  · exact hnr h

/-! ## Zero crossing count of a closed set

A set `C` closed under out-edges (and `Cᶜ` closed too, by symmetry of the adjacency
matrix) has no edges crossing its boundary: any underlying ordered pair `(p.1, p.2)` with
`p.1 ∈ C, p.2 ∉ C` would witness `adjCount p.1 p.2 > 0`, hence `adjCountMatrix p.1 p.2 > 0`,
contradicting closure. -/

omit [Fintype V] in
/-- A positive count of the underlying multiset at `(i, j)` gives a positive
`adjCountMatrix i j`. -/
theorem adjCountMatrix_pos_of_count_pos (G : ConstraintGraph V S) {i j : V}
    (h : 0 < Multiset.count (i, j) (underlyingMultiset G)) :
    0 < G.adjCountMatrix i j := by
  simp only [adjCountMatrix, Matrix.of_apply, adjCount]
  have : 0 < Multiset.count (i, j) (underlyingMultiset G) +
      Multiset.count (j, i) (underlyingMultiset G) := by omega
  exact_mod_cast this

omit [Fintype V] in
/-- **Zero crossing count of an out-edge-closed set.**  If `C` is closed under out-edges
(`reachClosure_closed` shape) and so is its complement, then `cutEdgeCount G C = 0`. -/
theorem cutEdgeCount_eq_zero_of_closed (G : ConstraintGraph V S) (C : Finset V)
    (hC : ∀ {i j : V}, i ∈ C → 0 < G.adjCountMatrix i j → j ∈ C)
    (hCc : ∀ {i j : V}, i ∉ C → 0 < G.adjCountMatrix i j → j ∉ C) :
    G.cutEdgeCount C = 0 := by
  unfold cutEdgeCount
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp
  -- `p` is in the underlying multiset, so `count p > 0`.
  have hcount : 0 < Multiset.count p (underlyingMultiset G) :=
    Multiset.count_pos.mpr hp
  obtain ⟨i, j⟩ := p
  have hadj : 0 < G.adjCountMatrix i j := adjCountMatrix_pos_of_count_pos G hcount
  -- a cut pair `(i,j)` would cross the boundary of the closed set `C`.
  rintro (⟨hiC, hjC⟩ | ⟨hiC, hjC⟩)
  · exact hjC (hC hiC hadj)
  · exact (hCc hiC hadj) hjC

/-! ## The key lemma -/

/-- **Positive edge expansion implies irreducibility.**  If `0 < G.edgeExpansion`, the
adjacency matrix `G.adjCountMatrix` is irreducible.

The matrix is entrywise nonnegative; irreducibility (mathlib) is universal
positive-power reachability.  If reachability fails, there are distinct `a ≠ b` with
`¬ Reaches a b`; the reachability-closure `C` of `a` is then a nonempty proper
out-edge-closed set (its complement is closed too, by symmetry).  Taking the smaller of
`C, Cᶜ` as an admissible cut, `cutEdgeCount = 0`, so `edgeExpansion G ≤ 0`, contradicting
positivity. -/
theorem edgeExpansion_pos_imp_irreducible (G : ConstraintGraph V S)
    (hpos : 0 < G.edgeExpansion) : G.adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_forall_reaches]
  by_contra hnr
  have hV2 := two_le_card_of_edgeExpansion_pos G hpos
  obtain ⟨a, b, hab, hnreach⟩ := exists_distinct_not_reaches G hV2 hnr
  -- The reachability-closure `C` of `a`.
  set C := G.reachClosure a with hCdef
  have hCne : C.Nonempty := reachClosure_nonempty G a
  have haC : a ∈ C := mem_reachClosure_self G a
  have hbC : b ∉ C := not_mem_reachClosure_of_not_reaches G hab hnreach
  -- `C` is out-edge-closed; `Cᶜ` is out-edge-closed by symmetry.
  have hClosed : ∀ {i j : V}, i ∈ C → 0 < G.adjCountMatrix i j → j ∈ C :=
    fun hi hadj => reachClosure_closed G a hi hadj
  have hClosedC : ∀ {i j : V}, i ∉ C → 0 < G.adjCountMatrix i j → j ∉ C := by
    intro i j hi hadj hjC
    -- if `i ∉ C` but `i → j` with `j ∈ C`, then by symmetry `j → i`, so `i ∈ C` (closed),
    -- contradiction.
    have hsymadj : 0 < G.adjCountMatrix j i := by
      rw [adjCountMatrix_symm_apply]; exact hadj
    exact hi (hClosed hjC hsymadj)
  -- Both `C` and `Cᶜ` have zero crossing count (`cutEdgeCount C = cutEdgeCount Cᶜ`).
  have hcutC : G.cutEdgeCount C = 0 :=
    cutEdgeCount_eq_zero_of_closed G C hClosed hClosedC
  -- `Cᶜ` is nonempty (it contains `b`); and its crossing count is `0` too.
  have hCcne : Cᶜ.Nonempty := ⟨b, Finset.mem_compl.mpr hbC⟩
  have hClosed' : ∀ {i j : V}, i ∈ Cᶜ → 0 < G.adjCountMatrix i j → j ∈ Cᶜ := by
    intro i j hi hadj
    rw [Finset.mem_compl] at hi ⊢
    exact hClosedC hi hadj
  have hClosedC' : ∀ {i j : V}, i ∉ Cᶜ → 0 < G.adjCountMatrix i j → j ∉ Cᶜ := by
    intro i j hi hadj
    rw [Finset.mem_compl, not_not] at hi ⊢
    exact hClosed hi hadj
  have hcutCc : G.cutEdgeCount Cᶜ = 0 :=
    cutEdgeCount_eq_zero_of_closed G Cᶜ hClosed' hClosedC'
  -- The smaller of `C, Cᶜ` is an admissible cut with `cutEdgeCount = 0`.
  -- `card C + card Cᶜ = card V`, so one of them has `2 * card ≤ card V`.
  have hsum : Cᶜ.card + C.card = Fintype.card V := Finset.card_compl_add_card C
  -- pick the smaller side `Sₘ`.
  rcases le_or_gt (2 * C.card) (Fintype.card V) with hle | hgt
  · -- `C` is admissible, with cut ratio `0`.
    have hexp0 : G.edgeExpansion ≤ 0 :=
      edgeExpansion_le_of_admissible_cut G C hCne hle 0 (by rw [hcutC]; simp)
    linarith
  · -- then `Cᶜ` is admissible (`2 * Cᶜ.card ≤ card V`), with cut ratio `0`.
    have hCccard : 2 * Cᶜ.card ≤ Fintype.card V := by omega
    have hexp0 : G.edgeExpansion ≤ 0 :=
      edgeExpansion_le_of_admissible_cut G Cᶜ hCcne hCccard 0 (by rw [hcutCc]; simp)
    linarith

/-- **Self-loops preserve positive-expansion irreducibility.**  Since adding self-loops
leaves the edge expansion unchanged (`edgeExpansion_addSelfLoopsCount`), positive edge
expansion of `G` makes the self-looped graph `addSelfLoopsCount G c` irreducible too. -/
theorem irreducible_addSelfLoopsCount_of_edgeExpansion_pos (G : ConstraintGraph V S)
    (c : ℕ) (hpos : 0 < G.edgeExpansion) :
    (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible := by
  apply edgeExpansion_pos_imp_irreducible
  rwa [edgeExpansion_addSelfLoopsCount]

/-! ## The sign-free converse-Cheeger sweep

The sweep `addSelfLoopsCount_eigenvalue_le_cheegerLam` requires the top eigenvector
in the *specific* normalized form `(√n)⁻¹ • 𝟙`.  Its only use of that hypothesis is
`sum_eigVec_eq_zero` (centeredness of a non-top eigenvector), which only needs the top
eigenvector to be *some nonzero* scalar multiple of `𝟙` — sign-invariant, in fact
scale-invariant.  We re-derive the whole chain from the `±`-shaped
`exists_eigenvectorBasis_top_eq_smul_allOnes` (`c • 𝟙` with `c² n = 1`, hence `c ≠ 0`),
so that the gap bound holds with no Perron-sign hypothesis. -/

/-- **Sign-free centeredness of a non-top eigenvector.**  If `i₀` carries *any* nonzero
scalar multiple `c • 𝟙` of the all-ones top eigenvector (`c ≠ 0`) and `i ≠ i₀`, then the
`i`-th eigenvector is centered: `∑ x, v_i x = 0`.  The `(√n)⁻¹` value of the scale plays
no role — only `c ≠ 0`. -/
theorem sum_eigVec_eq_zero_of_smul {V S : Type*} [Fintype V] [DecidableEq V]
    (G : ConstraintGraph V S) (i₀ : V) (c : ℝ) (hc : c ≠ 0)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) :
    (∑ x, eigVec G i x) = 0 := by
  rw [sum_eigVec_eq_inner_indicator]
  have hortho : ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V),
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i :
        EuclideanSpace ℝ V)⟫ = 0 :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.2 (Ne.symm hi)
  rw [htop, inner_smul_left] at hortho
  simp only [RCLike.conj_to_real] at hortho
  rcases mul_eq_zero.mp hortho with h | h
  · exact absurd h hc
  · exact h

/-- **Sign-free eigenvector converse-Cheeger bound (median form).**  The statement of
`edgeExpansion_sq_le_eigenvector_of_median` with the `(√n)⁻¹ • 𝟙` top eigenvector replaced
by the `±`-shape `c • 𝟙` (`c ≠ 0`).  The proof is the same median sweep, with
`sum_eigVec_eq_zero_of_smul` in place of `sum_eigVec_eq_zero`. -/
theorem edgeExpansion_sq_le_eigenvector_of_median_signfree {V S : Type*} [Fintype V]
    [DecidableEq V] {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hD : 0 < D) (hV2 : 2 ≤ Fintype.card V)
    (i₀ : V) (c : ℝ) (hc : c ≠ 0)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) (hgap : G.eigenvalues i ≤ (D : ℝ)) (τ : ℝ)
    (hmedhi : 2 * ((Finset.univ : Finset V).filter (fun x => τ < eigVec G i x)).card ≤
      Fintype.card V)
    (hmedlo : 2 * ((Finset.univ : Finset V).filter (fun x => eigVec G i x < τ)).card ≤
      Fintype.card V) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by
  have hV : 0 < Fintype.card V := by omega
  set vvec : EuclideanSpace ℝ V :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis i with hvvec
  have hvnorm : ‖vvec‖ ^ 2 = 1 := normSq_eigenvectorBasis G i
  have hvray : ⟪vvec, Matrix.toEuclideanLin G.adjCountMatrix vvec⟫ = G.eigenvalues i :=
    quadForm_eigenvectorBasis G i
  have hcentered : (∑ x, eigVec G i x) = 0 :=
    sum_eigVec_eq_zero_of_smul G i₀ c hc htop i hi
  set gap : ℝ := (D : ℝ) - G.eigenvalues i with hgapdef
  have hgapnn : 0 ≤ gap := by rw [hgapdef]; linarith
  -- numerators / denominators of the two sides
  set yp := truncPosVec G i τ with hyp
  set ym := truncNegVec G i τ with hym
  set np : ℝ := (D : ℝ) * ‖yp‖ ^ 2 -
    ⟪yp, Matrix.toEuclideanLin G.adjCountMatrix yp⟫ with hnp
  set nm : ℝ := (D : ℝ) * ‖ym‖ ^ 2 -
    ⟪ym, Matrix.toEuclideanLin G.adjCountMatrix ym⟫ with hnm
  set dp : ℝ := ‖yp‖ ^ 2 with hdp
  set dm : ℝ := ‖ym‖ ^ 2 with hdm
  have hnp_nn : 0 ≤ np := by
    rw [hnp]; have := quadForm_adjCountMatrix_le_degree hreg yp; linarith
  have hnm_nn : 0 ≤ nm := by
    rw [hnm]; have := quadForm_adjCountMatrix_le_degree hreg ym; linarith
  have hdp_nn : 0 ≤ dp := by rw [hdp]; positivity
  have hdm_nn : 0 ≤ dm := by rw [hdm]; positivity
  have hsum : np + nm ≤ gap := by
    have h := halfDirichlet_truncations_le hreg i τ
    rw [← hyp, ← hym] at h
    rw [hnp, hnm, hgapdef]
    rw [hvvec] at hvnorm hvray
    rw [hvnorm, hvray] at h
    linarith [h]
  have hden : (1 : ℝ) ≤ dp + dm := by
    have hmass := sum_truncPos_truncNeg_sq_ge_of_centered (eigVec G i) τ hcentered
    rw [hdp, hdm, normSq_truncPosVec, normSq_truncNegVec]
    have hvsum : (∑ x, (eigVec G i x) ^ 2) = 1 := by
      rw [hvnorm.symm]; rw [normSq_eq_sum_sq]
      apply Finset.sum_congr rfl; intro x _; rw [eigVec, hvvec]
    linarith [hmass, hvsum]
  rcases exists_rayleigh_good_side hnp_nn hnm_nn hdp_nn hdm_nn hsum hgapnn
    (by norm_num : (0:ℝ) < 1) (by linarith [hden]) with
    ⟨hdppos, hratio⟩ | ⟨hdmpos, hratio⟩
  · rw [div_one] at hratio
    have hray : (D : ℝ) * ‖yp‖ ^ 2 -
        ⟪yp, Matrix.toEuclideanLin G.adjCountMatrix yp⟫ ≤ gap * ‖yp‖ ^ 2 := by
      have := (div_le_iff₀ hdppos).mp hratio
      rw [hnp, hdp] at this; linarith [this]
    have hypos : 0 < ‖yp‖ ^ 2 := by rw [← hdp]; exact hdppos
    have hadm : ∀ k ∈ Finset.range (gridCard (fun v => (yp v) ^ 2)),
        0 < (levelCut (fun v => (yp v) ^ 2)
              (gridFun (fun v => (yp v) ^ 2) k)).card →
          2 * (levelCut (fun v => (yp v) ^ 2)
              (gridFun (fun v => (yp v) ^ 2) k)).card ≤ Fintype.card V := by
      intro k _ _
      have ht0 : 0 ≤ gridFun (fun v => (yp v) ^ 2) k :=
        gridFun_nonneg _ (fun v => by positivity) k
      have := levelCut_truncPos_admissible (eigVec G i) τ hmedhi ht0
      simpa [hyp] using this
    have hconcl := edgeExpansion_sq_le_of_good_vector hreg hD yp hypos gap hgapnn hadm hray
    rw [hgapdef] at hconcl; exact hconcl
  · rw [div_one] at hratio
    have hray : (D : ℝ) * ‖ym‖ ^ 2 -
        ⟪ym, Matrix.toEuclideanLin G.adjCountMatrix ym⟫ ≤ gap * ‖ym‖ ^ 2 := by
      have := (div_le_iff₀ hdmpos).mp hratio
      rw [hnm, hdm] at this; linarith [this]
    have hypos : 0 < ‖ym‖ ^ 2 := by rw [← hdm]; exact hdmpos
    have hadm : ∀ k ∈ Finset.range (gridCard (fun v => (ym v) ^ 2)),
        0 < (levelCut (fun v => (ym v) ^ 2)
              (gridFun (fun v => (ym v) ^ 2) k)).card →
          2 * (levelCut (fun v => (ym v) ^ 2)
              (gridFun (fun v => (ym v) ^ 2) k)).card ≤ Fintype.card V := by
      intro k _ _
      have ht0 : 0 ≤ gridFun (fun v => (ym v) ^ 2) k :=
        gridFun_nonneg _ (fun v => by positivity) k
      have := levelCut_truncNeg_admissible (eigVec G i) τ hmedlo ht0
      simpa [hym] using this
    have hconcl := edgeExpansion_sq_le_of_good_vector hreg hD ym hypos gap hgapnn hadm hray
    rw [hgapdef] at hconcl; exact hconcl

/-- **Sign-free eigenvector converse-Cheeger bound.**  The statement of
`edgeExpansion_sq_le_eigenvalue` with the `(√n)⁻¹ • 𝟙` top eigenvector replaced by `c • 𝟙`,
`c ≠ 0`. -/
theorem edgeExpansion_sq_le_eigenvalue_signfree {V S : Type*} [Fintype V] [DecidableEq V]
    {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hD : 0 < D) (hV2 : 2 ≤ Fintype.card V)
    (i₀ : V) (c : ℝ) (hc : c ≠ 0)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) (hgap : G.eigenvalues i ≤ (D : ℝ)) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by
  have : Nonempty V := by rw [← Fintype.card_pos_iff]; omega
  obtain ⟨τ, hmedlo, hmedhi⟩ := exists_median (eigVec G i)
  exact edgeExpansion_sq_le_eigenvector_of_median_signfree hreg hD hV2 i₀ c hc htop i hi
    hgap τ hmedhi hmedlo

/-- **Sign-free per-non-top signed Cheeger bound for the self-looped graph.**  The statement
of `addSelfLoopsCount_eigenvalue_le_cheegerLam` with the `(√n)⁻¹ • 𝟙` top eigenvector
replaced by `c • 𝟙` (`c ≠ 0`), proved through the sign-free sweep. -/
theorem addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul {V S : Type*} [Fintype V]
    [DecidableEq V] {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d) (hV2 : 2 ≤ Fintype.card V) (h : ℝ)
    (hh : 0 ≤ h) (hexp : h ≤ G.edgeExpansion) (i₀ : V) (cc : ℝ) (hcc : cc ≠ 0)
    (htop :
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = cc • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) :
    (addSelfLoopsCount G c).eigenvalues i ≤ cheegerLam d h := by
  have hreg2 : (addSelfLoopsCount G c).IsRegularWithLoops (d + 2 * c) :=
    isRegularWithLoops_addSelfLoopsCount hreg c
  have hdeg : d + 2 * c = 2 * d := by omega
  have hDpos : 0 < d + 2 * c := by omega
  have hgap : (addSelfLoopsCount G c).eigenvalues i ≤ ((d + 2 * c : ℕ) : ℝ) := by
    push_cast; exact eigenvalues_addSelfLoopsCount_le hreg c i
  have hsweep :=
    edgeExpansion_sq_le_eigenvalue_signfree hreg2 hDpos hV2 i₀ cc hcc htop i hi hgap
  have hexp2 : h ≤ (addSelfLoopsCount G c).edgeExpansion := by
    rw [edgeExpansion_addSelfLoopsCount]; exact hexp
  have hexp2_nn : 0 ≤ (addSelfLoopsCount G c).edgeExpansion := edgeExpansion_nonneg _
  have hsq : h ^ 2 ≤ 4 * (d : ℝ) * ((2 * d : ℝ) - (addSelfLoopsCount G c).eigenvalues i) := by
    have hmono : h ^ 2 ≤ (addSelfLoopsCount G c).edgeExpansion ^ 2 := by
      nlinarith [hexp2, hexp2_nn, hh]
    have hcast : (2 * ((d + 2 * c : ℕ) : ℝ) *
        (((d + 2 * c : ℕ) : ℝ) - (addSelfLoopsCount G c).eigenvalues i)) =
        4 * (d : ℝ) * ((2 * d : ℝ) - (addSelfLoopsCount G c).eigenvalues i) := by
      push_cast
      rw [show ((d : ℝ) + 2 * c) = 2 * d from by push_cast [← hd2]; ring]
      ring
    rw [hcast] at hsweep
    linarith [hmono, hsweep]
  exact secondEigenvalue_le_cheegerLam_of_sq' hd hsq

/-! ## The sign-free spectral expander, from positive edge expansion alone

`expander_of_connected_signfree` builds the spectral `Expander` from positive edge
expansion alone — no `hsign` (the Perron sign), no `hirr` input.  Irreducibility of the
self-looped graph is derived from the edge expansion (above); the top index comes from
`exists_top_index_eq_degree`; the gap from the sign-free converse-Cheeger sweep
`addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul`; all fed into
`expander_of_irreducible`. -/

/-- **The signed spectral-gap witness from positive edge expansion alone**, without
`hsign` or `hirr`.

For a `d`-regular edge-`h`-expander `G` on `Fin n` (`n ≥ 2`, `d = 2c` even, `d > 0`,
`0 < h ≤ h(G)`), the degree-doubled self-looped graph `addSelfLoopsCount G c` has
a signed spectral-gap witness at degree `2d` and eigenvalue bound `cheegerLam d h`.

Connectivity of the self-looped graph is derived from the positive edge expansion via
`irreducible_addSelfLoopsCount_of_edgeExpansion_pos`; the all-ones top index (eigenvalue
`d + 2c = 2d`) comes from `exists_top_index_eq_degree`; the non-top gap from the
converse-Cheeger sweep. Unlike an `Expander`, the witness also records the top vector as
`cc • 𝟙` with `cc²·n = 1`. -/
noncomputable def signedSpectralGapWitness_of_connected_signfree (n : ℕ)
    [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d)
    (hV2 : 2 ≤ Fintype.card (Fin n)) (hh : 0 < h) (hexp : h ≤ G.edgeExpansion) :
    SignedSpectralGapWitness (addSelfLoopsCount G c) (2 * d) (cheegerLam d h) := by
  have hexp_pos : 0 < G.edgeExpansion := lt_of_lt_of_le hh hexp
  have hh2d : h ≤ (2 * d : ℝ) := by
    have hle := edgeExpansion_le_degree hreg
    have : (d : ℝ) ≤ (2 * d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [hexp, hle]
  have hlam_pos : 0 < cheegerLam d h := cheegerLam_pos hd hh hh2d
  have hlam_lt : cheegerLam d h < (2 * d : ℝ) := cheegerLam_lt hd hh
  have hreg2 : (addSelfLoopsCount G c).IsRegularWithLoops (d + 2 * c) :=
    isRegularWithLoops_addSelfLoopsCount hreg c
  have hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible :=
    irreducible_addSelfLoopsCount_of_edgeExpansion_pos G c hexp_pos
  set i₀ : Fin n := (exists_top_index_eq_degree hreg2).choose with hi₀def
  have hval : (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ) :=
    (exists_top_index_eq_degree hreg2).choose_spec.1
  set cc : ℝ := (exists_eigenvectorBasis_top_eq_smul_allOnes hreg2 hirr i₀ hval).choose
    with hccdef
  have hcc :
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = cc • indicatorVec (Finset.univ : Finset (Fin n)) :=
    (exists_eigenvectorBasis_top_eq_smul_allOnes hreg2 hirr i₀ hval).choose_spec
  have hcc2 : cc ^ 2 * (Fintype.card (Fin n) : ℝ) = 1 :=
    sq_scale_mul_card i₀ cc hcc
  have hgap : ∀ i : Fin n, i ≠ i₀ →
      |(addSelfLoopsCount G c).eigenvalues i| ≤ cheegerLam d h := by
    intro i hi
    exact abs_eigenvalues_addSelfLoopsCount_le hreg (by omega) i
      (addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul hreg hd2 hd hV2 h hh.le hexp
        i₀ cc (by
          intro h0
          rw [h0] at hcc2
          simp at hcc2) hcc i hi)
  have hdegR : ((d + 2 * c : ℕ) : ℝ) = (2 * d : ℝ) := by
    have hdeg : d + 2 * c = 2 * d := by omega
    rw [hdeg]
    push_cast
    ring
  have htwodR : ((2 * d : ℕ) : ℝ) = (2 * d : ℝ) := by
    push_cast
    ring
  exact
    { lam_nonneg := hlam_pos.le
      i₀ := i₀
      topScale := cc
      top_eigenvector_signed := hcc
      top_scale_sq := hcc2
      top_eigenvalue := by
        rw [hval, hdegR]
        exact htwodR.symm
      gap_lt := by
        rwa [htwodR]
      gap := hgap }

/-- **The spectral `Expander` from positive edge expansion alone**, without `hsign` or
`hirr`.

For a `d`-regular edge-`h`-expander `G` on `Fin n` (`n ≥ 2`, `d = 2c` even, `d > 0`,
`0 < h ≤ h(G)`), the degree-doubled self-looped graph `addSelfLoopsCount G c` is a
spectral `Expander (Fin n) S (2d) (cheegerLam d h)`.

No Perron sign or connectivity hypothesis is taken as input: connectivity of the
self-looped graph is *derived* from the positive edge expansion via
`irreducible_addSelfLoopsCount_of_edgeExpansion_pos`; the all-ones top index (eigenvalue
`d + 2c = 2d`) comes from `exists_top_index_eq_degree`; the non-top gap from the
converse-Cheeger sweep; and the `Expander` is assembled by the sign-invariant
`expander_of_irreducible`. -/
noncomputable def expander_of_connected_signfree (n : ℕ)
    [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d) (hd : 0 < d)
    (hV2 : 2 ≤ Fintype.card (Fin n)) (hh : 0 < h) (hexp : h ≤ G.edgeExpansion) :
    Expander (Fin n) S (2 * d) (cheegerLam d h) := by
  -- numeric facts about `cheegerLam`
  have hexp_pos : 0 < G.edgeExpansion := lt_of_lt_of_le hh hexp
  have hh2d : h ≤ (2 * d : ℝ) := by
    have hle := edgeExpansion_le_degree hreg
    have : (d : ℝ) ≤ (2 * d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [hexp, hle]
  have hlam_pos : 0 < cheegerLam d h := cheegerLam_pos hd hh hh2d
  have hlam_lt : cheegerLam d h < (2 * d : ℝ) := cheegerLam_lt hd hh
  -- the self-looped graph and its data
  have hreg2 : (addSelfLoopsCount G c).IsRegularWithLoops (d + 2 * c) :=
    isRegularWithLoops_addSelfLoopsCount hreg c
  have hdeg : d + 2 * c = 2 * d := by omega
  -- irreducibility from positive edge expansion (no hirr / no hsign needed)
  have hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible :=
    irreducible_addSelfLoopsCount_of_edgeExpansion_pos G c hexp_pos
  -- top index of the self-looped graph: eigenvalue `d + 2c`. `Expander` is data, so the
  -- index is taken with `.choose` rather than `obtain`.
  set i₀ : Fin n := (exists_top_index_eq_degree hreg2).choose with hi₀def
  have hval : (addSelfLoopsCount G c).eigenvalues i₀ = ((d + 2 * c : ℕ) : ℝ) :=
    (exists_top_index_eq_degree hreg2).choose_spec.1
  -- the Perron top eigenvector (the `±`-shaped all-ones), to feed the converse-Cheeger sweep
  set cc : ℝ := (exists_eigenvectorBasis_top_eq_smul_allOnes hreg2 hirr i₀ hval).choose
    with hccdef
  have hcc :
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = cc • indicatorVec (Finset.univ : Finset (Fin n)) :=
    (exists_eigenvectorBasis_top_eq_smul_allOnes hreg2 hirr i₀ hval).choose_spec
  -- `cc² · n = 1`, hence `cc ≠ 0`.
  have hcc2 : cc ^ 2 * (Fintype.card (Fin n) : ℝ) = 1 := sq_scale_mul_card i₀ cc hcc
  have hccne : cc ≠ 0 := by
    intro h0; rw [h0] at hcc2; simp at hcc2
  -- assemble the sign-free `Expander` at degree `d + 2c` and bound `cheegerLam d h`
  have hgap : ∀ i : Fin n, i ≠ i₀ →
      |(addSelfLoopsCount G c).eigenvalues i| ≤ cheegerLam d h := by
    intro i hi
    exact abs_eigenvalues_addSelfLoopsCount_le hreg (by omega) i
      (addSelfLoopsCount_eigenvalue_le_cheegerLam_of_smul hreg hd2 hd hV2 h hh.le hexp
        i₀ cc hccne hcc i hi)
  -- `((d + 2c : ℕ) : ℝ) = (2 * d : ℝ)`.
  have hdegR : ((d + 2 * c : ℕ) : ℝ) = (2 * d : ℝ) := by
    rw [hdeg]; push_cast; ring
  -- `expander_of_irreducible` produces `Expander (Fin n) S (d + 2c) (cheegerLam d h)`.
  have E : Expander (Fin n) S (d + 2 * c) (cheegerLam d h) :=
    expander_of_irreducible hreg2 hirr (cheegerLam d h) hlam_pos.le i₀
      hval
      (by rw [hdegR]; exact hlam_lt)
      hgap
  -- reconcile degree `d + 2c = 2d`
  rw [hdeg] at E
  exact E

end ConstraintGraph
end
end PCP.Dinur
