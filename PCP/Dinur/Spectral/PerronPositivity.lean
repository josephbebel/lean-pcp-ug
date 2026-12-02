import PCP.Dinur.Spectral.PerronAllOnes
import PCP.Dinur.Spectral.CountedSelfLoop
import PCP.Dinur.Spectral.ExpanderFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Perron positivity: building expanders without the `hsign` condition

In the Cheeger half of Corollary 2.4 of Dinur, *The PCP theorem by gap amplification*, the
constructions `cheegerSpectralOutput_of_connected` and `expander_of_connected` (module
`PCP.Dinur.Cheeger.Median`) take two side conditions on the self-looped graph
`G2 = addSelfLoopsCount G c`:

* `hirr` — irreducibility (connectivity), and
* `hsign` — a *Perron-positivity sign* hypothesis: that the all-ones-aligned top
  eigenbasis vector at every top index has **nonnegative** scale,
  `∀ i₀ c, eigenvectorBasis i₀ = c • 𝟙 → 0 ≤ c`.

## Why `hsign` is not provable as stated

`scale_eq_or_eq_neg_of_eigenvectorBasis_eq_smul` proves the true
Perron content: the scale is `c = ±(√|V|)⁻¹`, i.e. the eigenbasis vector at a top
index of a connected `d`-regular graph is `±(√|V|)⁻¹ • 𝟙`.  Mathlib's sorted
Gram–Schmidt `eigenvectorBasis` leaves the sign of a one-dimensional eigenspace's
basis vector free, and both `+𝟙` and `−𝟙` are sign-definite eigenvectors for the spectral
radius, so Perron–Frobenius positivity does not select the `+` direction of an arbitrary unit
eigenvector.  Hence `hsign`, as a statement about mathlib's *chosen* basis vector, is
undetermined: for some graphs mathlib may select the `−` sign, making `hsign` false.

## The spectral argument is sign-invariant

The only place the `+` sign of the top eigenvector is used is the expander mixing lemma
(`spectral_split` / `expanderMixing_of_spectralGap`); the `lambda2` bound
(`lambda2_le_of_gap`) uses only the gap data, never the eigenvector.  The mixing bound is
invariant under the sign of the top eigenvector: the top index contributes
`λ_{i₀} · a_{i₀} · c_{i₀}` with `a_{i₀} = c·|X|`, `c_{i₀} = c·|Y|`, so the product
carries `c² = 1/n`, independent of the sign of `c`.

## Main results

* `spectral_split_signed` — the mixing split holds for `b i₀ = c • 𝟙` with `c²·n = 1`
  (either sign);
* `expanderMixing_of_spectralGap_signed` — hence `ExpanderMixing` from the `±` shape;
* `SignedSpectralGapWitness` and `Expander.ofSignedSpectralGapWitness` — spectral-gap data
  with a top eigenvector of either sign, and the `Expander` it builds;
* `perp_cutTestVec_of_smul_allOnes` — the sign-free orthogonality used by the converse
  Cheeger argument;
* `expanderMixing_of_irreducible` / `lambda2_le_of_irreducible` — both `Expander`
  ingredients from connectivity alone (`hirr`), with no `hsign`, using
  `exists_top_index_eigenvectorBasis_eq_smul_allOnes`;
* `expander_of_irreducible` — an `Expander` from connectivity alone.

The note at the end of the file explains how these results relate to the `hsign` parameter
of `cheegerSpectralOutput_of_connected` and `expander_of_connected`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The sign-free spectral split

The analogue of `spectral_split`, with the all-ones top eigenvector hypothesis replaced by
the *sign-agnostic* `b i₀ = c • 𝟙` together with `c² · n = 1` (equivalently
`|c| = (√n)⁻¹`, which `abs_scale_eq_of_eigenvectorBasis_eq_smul` proves).  The
top-index contribution `λ_{i₀} a_{i₀} c_{i₀} = d c² |X||Y| = d|X||Y|/n` is the same
for either sign of `c`. -/
theorem spectral_split_signed (G : ConstraintGraph V S) (d : ℕ) (lam : ℝ)
    (hlam : 0 ≤ lam) (i₀ : V) (c : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (hc : c ^ 2 * (Fintype.card V : ℝ) = 1)
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (X Y : Finset V) :
    |⟪indicatorVec X,
        (WithLp.equiv 2 (V → ℝ)).symm (G.adjCountMatrix *ᵥ
          (WithLp.equiv 2 (V → ℝ)) (indicatorVec Y))⟫ -
        (d : ℝ) * X.card * Y.card / (Fintype.card V)| ≤
      lam * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by
  classical
  set hA := G.isHermitian_adjCountMatrix
  set b := hA.eigenvectorBasis with hb
  set n := Fintype.card V with hn
  set a : V → ℝ := fun i => ⟪indicatorVec X, (b i : EuclideanSpace ℝ V)⟫ with ha
  set cf : V → ℝ := fun i => ⟪(b i : EuclideanSpace ℝ V), indicatorVec Y⟫ with hcf
  rw [bilinForm_eq_eigen_sum]
  -- The all-ones-index coordinates: ⟪𝟙_X, b i₀⟫ = c·|X|, ⟪b i₀, 𝟙_Y⟫ = c·|Y|.
  have ha0 : a i₀ = c * (X.card : ℝ) := by
    simp only [ha, hi₀, inner_smul_right, inner_indicatorVec]
    rw [Finset.inter_univ]
  have hc0 : cf i₀ = c * (Y.card : ℝ) := by
    simp only [hcf, hi₀, inner_smul_left, inner_indicatorVec]
    rw [Finset.univ_inter, RCLike.conj_to_real]
  -- Split the eigen-sum into the top index and the rest.
  have hsplit : (∑ i, G.eigenvalues i * a i * cf i) =
      G.eigenvalues i₀ * a i₀ * cf i₀ +
      ∑ i ∈ Finset.univ.erase i₀, G.eigenvalues i * a i * cf i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  rw [hsplit]
  -- The top index gives exactly the main term d|X||Y|/n (sign-free: uses c²·n = 1).
  have hmain : G.eigenvalues i₀ * a i₀ * cf i₀ =
      (d : ℝ) * X.card * Y.card / n := by
    rw [hev₀, ha0, hc0]
    -- n ≠ 0: otherwise c²·n = 0 ≠ 1.
    have hnne : (n : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc; exact one_ne_zero hc.symm
    -- d·(c|X|)·(c|Y|) = d·c²·|X||Y| = d·|X||Y|/n since c²·n = 1.
    have hc' : c ^ 2 = 1 / (n : ℝ) := by
      field_simp
      linarith [hc]
    have hrw : (d : ℝ) * (c * X.card) * (c * Y.card)
        = (d : ℝ) * X.card * Y.card * (c ^ 2) := by ring
    rw [hrw, hc']
    field_simp
  rw [hmain, add_sub_cancel_left]
  -- Apply the discrete Cauchy–Schwarz envelope on the erased index set.
  have herr := sum_abs_le_lam_mul_sqrt (Finset.univ.erase i₀) lam hlam
    G.eigenvalues a cf (fun i hi => hgap i (Finset.ne_of_mem_erase hi))
  refine herr.trans ?_
  -- Bessel: Σ_{i≠i₀} a i² ≤ ‖𝟙_X‖², similarly for cf.
  have hbessel_a : (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ ^ 2 := by
    have hfull : (∑ i : V, a i ^ 2) = ‖indicatorVec X‖ ^ 2 := by
      simp only [ha]
      simpa using b.sum_sq_inner_left (indicatorVec X)
    calc (∑ i ∈ Finset.univ.erase i₀, a i ^ 2)
        ≤ ∑ i : V, a i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _; positivity
      _ = ‖indicatorVec X‖ ^ 2 := hfull
  have hbessel_c : (∑ i ∈ Finset.univ.erase i₀, cf i ^ 2) ≤ ‖indicatorVec Y‖ ^ 2 := by
    have hfull : (∑ i : V, cf i ^ 2) = ‖indicatorVec Y‖ ^ 2 := by
      simp only [hcf]
      simpa using b.sum_sq_inner_right (indicatorVec Y)
    calc (∑ i ∈ Finset.univ.erase i₀, cf i ^ 2)
        ≤ ∑ i : V, cf i ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro i _ _; positivity
      _ = ‖indicatorVec Y‖ ^ 2 := hfull
  have hsa : Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) ≤ ‖indicatorVec X‖ := by
    rw [show ‖indicatorVec X‖ = Real.sqrt (‖indicatorVec X‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hbessel_a
  have hsc : Real.sqrt (∑ i ∈ Finset.univ.erase i₀, cf i ^ 2) ≤ ‖indicatorVec Y‖ := by
    rw [show ‖indicatorVec Y‖ = Real.sqrt (‖indicatorVec Y‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hbessel_c
  have hsc_nn : (0 : ℝ) ≤ Real.sqrt (∑ i ∈ Finset.univ.erase i₀, cf i ^ 2) :=
    Real.sqrt_nonneg _
  calc lam * Real.sqrt (∑ i ∈ Finset.univ.erase i₀, a i ^ 2) *
        Real.sqrt (∑ i ∈ Finset.univ.erase i₀, cf i ^ 2)
      ≤ lam * ‖indicatorVec X‖ * ‖indicatorVec Y‖ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsa hlam
        · exact hsc
        · exact hsc_nn
        · exact mul_nonneg hlam (norm_nonneg _)
    _ = lam * (‖indicatorVec X‖ * ‖indicatorVec Y‖) := by ring

/-! ## Sign-free `ExpanderMixing` from the `±` Perron shape -/

/-- **Sign-free expander mixing (bilinear-form / edge-count shape).**  The mixing
bound on the symmetrised edge count `e(X,Y) + e(Y,X)` holds for *either* sign of the
all-ones-aligned top eigenvector `b i₀ = c • 𝟙` (with `c²·n = 1`): the top-index
contribution to the bilinear form is `c²`-weighted, hence sign-independent.  This is the
analogue of `expanderMixing_bilinForm_of_spectralGap`, proved from
`spectral_split_signed`. -/
theorem expanderMixing_bilinForm_of_spectralGap_signed (G : ConstraintGraph V S)
    (d : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (i₀ : V) (c : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (hc : c ^ 2 * (Fintype.card V : ℝ) = 1)
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam)
    (X Y : Finset V) :
    |((G.edgeCountBetween X Y : ℝ) + (G.edgeCountBetween Y X : ℝ)) -
        (d : ℝ) * X.card * Y.card / (Fintype.card V)| ≤
      lam * Real.sqrt (X.card * Y.card) := by
  rw [edgeCount_eq_bilinForm G X Y, sqrt_card_mul X Y]
  exact spectral_split_signed G d lam hlam i₀ c hi₀ hc hev₀ hgap X Y

/-- **Sign-free expander mixing.**  `ExpanderMixing` holds for *either*
sign of the all-ones-aligned top eigenvector `b i₀ = c • 𝟙` (with `c²·n = 1`). -/
theorem expanderMixing_of_spectralGap_signed (G : ConstraintGraph V S) (d : ℕ)
    (lam : ℝ) (hlam : 0 ≤ lam) (i₀ : V) (c : ℝ)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (hc : c ^ 2 * (Fintype.card V : ℝ) = 1)
    (hev₀ : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    ExpanderMixing G d lam where
  mixing X Y :=
    expanderMixing_bilinForm_of_spectralGap_signed G d lam hlam i₀ c hi₀ hc hev₀ hgap X Y

/-- If the eigenbasis vector at `i₀` is `c • 𝟙`, then `c² · |V| = 1` (from
`|c| = (√|V|)⁻¹`, `abs_scale_eq_of_eigenvectorBasis_eq_smul`). -/
theorem sq_scale_mul_card [Nonempty V] {G : ConstraintGraph V S} (i₀ : V) (c : ℝ)
    (hb : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V) =
      c • indicatorVec (Finset.univ : Finset V)) :
    c ^ 2 * (Fintype.card V : ℝ) = 1 := by
  have habs := abs_scale_eq_of_eigenvectorBasis_eq_smul i₀ c hb
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsqrt : (0 : ℝ) < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr hcard
  -- c² = |c|² = ((√n)⁻¹)² = 1/n
  have hsq : c ^ 2 = 1 / (Fintype.card V : ℝ) := by
    have : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [this, habs]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hcard)]
    field_simp
  rw [hsq]; field_simp

/-! ## Signed spectral-gap witnesses

`SpectralGapWitness` (module `PCP.Dinur.Spectral.ExpanderFamily`) records the positive
normalized top eigenvector `(√n)⁻¹ • 𝟙`.  The Perron argument proves only
the sign-invariant shape `c • 𝟙` with `c²·n = 1`, which is all the mixing and
powering arguments need. -/

/-- A sign-free spectral-gap witness: the distinguished top eigenvector is
all-ones-aligned with arbitrary sign/scale `c`, normalized by `c²·|V| = 1`.
This is the shape of top eigenvector that the Perron argument provides. -/
structure SignedSpectralGapWitness {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (D : ℕ) (lam : ℝ) where
  /-- The eigenvalue bound is nonnegative. -/
  lam_nonneg : 0 ≤ lam
  /-- The distinguished top eigenvector index. -/
  i₀ : V
  /-- The scalar aligning the selected eigenbasis vector with all-ones. -/
  topScale : ℝ
  /-- The `i₀`-th eigenvector is all-ones-aligned, with arbitrary sign. -/
  top_eigenvector_signed :
    (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
      = topScale • indicatorVec (Finset.univ : Finset V)
  /-- The scalar is unit-normalized: `topScale²·|V| = 1`. -/
  top_scale_sq : topScale ^ 2 * (Fintype.card V : ℝ) = 1
  /-- The top eigenvalue equals the degree `D`. -/
  top_eigenvalue : G.eigenvalues i₀ = (D : ℝ)
  /-- The gap is strict: `lam < D`. -/
  gap_lt : lam < (D : ℝ)
  /-- Every other eigenvalue is `≤ lam` in absolute value. -/
  gap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam

/-- A signed spectral-gap witness builds an `Expander`.  This is the sign-free
analogue of `Expander.ofSpectralGapWitness`; the mixing field uses
`expanderMixing_of_spectralGap_signed`. -/
def Expander.ofSignedSpectralGapWitness {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {D : ℕ} {lam : ℝ}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam) :
    Expander V S D lam where
  graph := G
  regular := hreg
  lambda2_le :=
    lambda2_le_of_gap G lam W.lam_nonneg W.i₀
      (W.top_eigenvalue ▸ W.gap_lt) W.gap
  mixing :=
    expanderMixing_of_spectralGap_signed G D lam W.lam_nonneg W.i₀ W.topScale
      W.top_eigenvector_signed W.top_scale_sq W.top_eigenvalue W.gap

/-! ## Sign-free perpendicularity for the converse-Cheeger sweep

The converse-Cheeger argument uses the `+`-sign top eigenvector `htop` only in
`perp_cutTestVec_of_top`, to certify that the balanced cut test vector `x_S` is orthogonal
to it.  This is sign-invariant: `⟪c • 𝟙, x_S⟫ = c · ⟪𝟙, x_S⟫ = 0` for *either* sign of `c`.
We record the sign-free form of `perp_cutTestVec_of_top`. -/

/-- **Sign-free cut perpendicularity.**  If the `i₀`-th eigenvector is *any* scalar
multiple `c • 𝟙` of the all-ones vector (either sign), then the balanced cut test
vector `x_S` is orthogonal to it.  This is the form of `perp_cutTestVec_of_top` that does
not require the `+` Perron sign. -/
theorem perp_cutTestVec_of_smul_allOnes (G : ConstraintGraph V S) (i₀ : V) (c : ℝ)
    (hV : 0 < Fintype.card V)
    (hi₀ : (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (cut : Finset V) :
    (⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
        cutTestVec cut⟫) = 0 := by
  rw [hi₀, inner_smul_left, inner_allOnes_cutTestVec cut hV, mul_zero]

/-! ## `Expander` from connectivity alone (no `hsign`)

Both `Expander` ingredients follow from connectivity (`hirr`) without any
sign hypothesis: `lambda2_le_of_gap` never uses the eigenvector, and mixing is
sign-free.  We obtain the `±`-shape top eigenvector from
`exists_top_index_eigenvectorBasis_eq_smul_allOnes` (Perron simplicity under
irreducibility), feed it to the sign-free mixing lemma, and assemble the
`Expander`. -/

/-- **`ExpanderMixing` from connectivity alone.**  Let `G` be a connected
(`adjCountMatrix.IsIrreducible`) `d`-regular graph and `i₀` an index with eigenvalue `d`
such that every other eigenvalue is `≤ lam` in absolute value. Then the expander mixing
lemma `ExpanderMixing G d lam` holds, with no Perron-sign hypothesis (the mixing bound is
sign-invariant). -/
theorem expanderMixing_of_irreducible [Nonempty V] {G : ConstraintGraph V S}
    {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (hirr : G.adjCountMatrix.IsIrreducible) (lam : ℝ) (hlam : 0 ≤ lam) (i₀ : V)
    (hval : G.eigenvalues i₀ = (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    ExpanderMixing G d lam := by
  obtain ⟨c, hc⟩ :=
    exists_eigenvectorBasis_top_eq_smul_allOnes hreg hirr i₀ hval
  exact expanderMixing_of_spectralGap_signed G d lam hlam i₀ c hc
    (sq_scale_mul_card i₀ c hc) hval hgap

/-- **`lambda2 ≤ lam` from a gap at a top index** (no eigenvector and no sign needed):
if `eigenvalues i₀ = d`, `lam < d` and every other eigenvalue is `≤ lam` in absolute
value, then `lambda2 ≤ lam`. This is `lambda2_le_of_gap`. -/
theorem lambda2_le_of_irreducible {G : ConstraintGraph V S} (lam : ℝ)
    (hlam : 0 ≤ lam) (i₀ : V) {d : ℕ} (hval : G.eigenvalues i₀ = (d : ℝ))
    (hgaplt : lam < (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    G.lambda2 ≤ lam :=
  lambda2_le_of_gap G lam hlam i₀ (hval ▸ hgaplt) hgap

/-- **`Expander` from connectivity alone, without `hsign`.**  For a
connected (`hirr`) `d`-regular graph on a nonempty vertex type, given a top index
`i₀` (eigenvalue `d`) with a strict gap `lam < d` and every other eigenvalue
`≤ lam` in absolute value, the graph is an `Expander V S d lam`.

The hypotheses are the data of `SpectralGapWitness` minus its `top_eigenvector`
field, so no sign hypothesis is needed.  `lambda2_le` comes from `lambda2_le_of_gap`
(eigenvector-free) and `mixing` from the sign-free `expanderMixing_of_irreducible`. -/
def expander_of_irreducible [Nonempty V] {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (hirr : G.adjCountMatrix.IsIrreducible)
    (lam : ℝ) (hlam : 0 ≤ lam) (i₀ : V) (hval : G.eigenvalues i₀ = (d : ℝ))
    (hgaplt : lam < (d : ℝ))
    (hgap : ∀ i : V, i ≠ i₀ → |G.eigenvalues i| ≤ lam) :
    Expander V S d lam where
  graph := G
  regular := hreg
  lambda2_le := lambda2_le_of_irreducible lam hlam i₀ hval hgaplt hgap
  mixing := expanderMixing_of_irreducible hreg hirr lam hlam i₀ hval hgap

/-! ## Relation to the `hsign` parameter of `PCP.Dinur.Cheeger.Median`

`expander_of_irreducible` shows that the `hsign` hypothesis is unnecessary for building an
`Expander`: the `+`-sign field `SpectralGapWitness.top_eigenvector` is strictly stronger than
what `Expander` needs, and it is the only reason `cheegerSpectralOutput_of_connected` and
`expander_of_connected` take `hsign`.  The top index can instead be obtained from
`exists_top_index_eq_degree` and the `Expander` built with
`expander_of_irreducible`, with `hval` the top eigenvalue `d + 2c`, `hgaplt` the strict gap
`cheegerLam_lt`, and `hgap` from `abs_eigenvalues_addSelfLoopsCount_le`.  The converse-Cheeger
sweep (`edgeExpansion_sq_le_eigenvalue`) needs the top eigenvector only up to sign, since the
median level-set argument is invariant under negating the reference eigenvector;
`perp_cutTestVec_of_smul_allOnes` above is the sign-free form of its one use of the sign.
The module `PCP.Dinur.Spectral.SignFreeSupply` carries this out
(`edgeExpansion_sq_le_eigenvalue_signfree`, `expander_of_connected_signfree`) and builds the
expander from positive edge expansion alone.
-/

end ConstraintGraph
end
end PCP.Dinur
