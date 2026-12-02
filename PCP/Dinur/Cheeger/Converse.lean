import PCP.Dinur.Spectral.ExpanderFamily

/-!
# The converse Cheeger chain: variational lower bounds for the second eigenvalue

This module proves the variational bounds and a conditional level-set sweep for the converse
Cheeger inequality used in the expander step of Dinur's gap amplification.

For a `d`-regular graph `G` with top (Perron) eigenvector index `i₀`, write
`μ₂ = max_{i ≠ i₀} eigenvalues i` for the **second-largest signed eigenvalue**.
The Courant–Fischer upper half (`ForMathlib.Spectral.quadForm_le_of_perp_top`) gives, for every
test vector `x ⟂ v_{i₀}`, `Rayleigh(x) = ⟪x, A x⟫ / ‖x‖² ≤ μ₂`.

Instantiated at the balanced cut test vector `x_S` (which is `⟂` the
normalized all-ones top eigenvector, `inner_normAllOnes_cutTestVec`), and using
the closed form `Rayleigh(x_S) = d − cutEdgeCount(S)/‖x_S‖²`
(`rayleigh_cutTestVec_eq`), this yields the inequality

  `d − μ₂  ≤  cutEdgeCount(S) / ‖x_S‖²`   for every proper cut `S`.

This is the easy direction of Cheeger: the spectral gap is bounded above by
every cut's Rayleigh deficit. The coarea and Cauchy–Schwarz steps later in the file give
`exists_levelCut_expansion_le`, for a nonzero vector, a strictly monotone
grid starting at zero, and an index map representing its squared coordinates.
The eigenvector sweep then yields the converse quadratic bound, conditional on
that grid data and on admissibility of the selected nonempty level cut. The grid is
constructed in `PCP.Dinur.Cheeger.Grid` and admissibility is handled by the
one-sided/median argument (`PCP.Dinur.Cheeger.OneSided`, `PCP.Dinur.Cheeger.Median`); here both
are explicit hypotheses.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
open ForMathlib

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-- The **second-largest signed eigenvalue** `μ₂(G; i₀) = max_{i ≠ i₀} eigenvalues i`
relative to a distinguished top index `i₀`.  When `i₀` is the only vertex this is
`0`.  (For the Perron top index of a connected `d`-regular graph this is
`λ₂`, the second eigenvalue that the spectral-gap condition controls.) -/
noncomputable def secondSignedEigenvalue (G : ConstraintGraph V S) (i₀ : V) : ℝ :=
  if h : (Finset.univ.erase i₀).Nonempty then
    (Finset.univ.erase i₀).sup' h G.eigenvalues
  else 0

/-- Every non-top eigenvalue is `≤ μ₂`: `eigenvalues i ≤ secondSignedEigenvalue G i₀`
for `i ≠ i₀`.  (The supremum `μ₂` dominates each of its members.) -/
theorem eigenvalues_le_secondSignedEigenvalue (G : ConstraintGraph V S) (i₀ : V)
    (i : V) (hi : i ≠ i₀) :
    G.eigenvalues i ≤ G.secondSignedEigenvalue i₀ := by
  have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  rw [secondSignedEigenvalue]
  have hne : (Finset.univ.erase i₀).Nonempty := ⟨i, hmem⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' G.eigenvalues hmem

/-- **Variational upper bound on the perp-to-top subspace.**  For any test vector
`x` orthogonal to the `i₀`-th eigenvector, the adjacency quadratic form is bounded
by `μ₂ · ‖x‖²`:
`⟪x, A x⟫ ≤ secondSignedEigenvalue G i₀ · ‖x‖²`.

This is the Courant–Fischer upper half (`ForMathlib.Spectral.quadForm_le_of_perp_top`)
instantiated at `c = μ₂`, whose gap hypothesis `eigenvalues i ≤ μ₂` (for `i ≠ i₀`)
is exactly `eigenvalues_le_secondSignedEigenvalue`.  It is the variational
statement that the second eigenvalue dominates the Rayleigh quotient of every
vector perpendicular to the top eigenvector. -/
theorem quadForm_le_secondSignedEigenvalue (G : ConstraintGraph V S) (i₀ : V)
    (x : EuclideanSpace ℝ V)
    (hperp :
      (⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
          x⟫) = 0) :
    (⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫) ≤
      G.secondSignedEigenvalue i₀ * ‖x‖ ^ 2 := by
  apply Spectral.quadForm_le_of_perp_top G.adjCountMatrix
    G.isHermitian_adjCountMatrix (G.secondSignedEigenvalue i₀) i₀ ?_ x hperp
  intro i hi
  exact eigenvalues_le_secondSignedEigenvalue G i₀ i hi

/-- The balanced cut test vector `x_S` is orthogonal to the `i₀`-th eigenvector,
**provided** `i₀` is the all-ones top index (its eigenvector is the normalized
all-ones vector).  This is `inner_normAllOnes_cutTestVec` rewritten along the
hypothesis `htop`. -/
theorem perp_cutTestVec_of_top (G : ConstraintGraph V S) (i₀ : V)
    (hV : 0 < Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (cut : Finset V) :
    (⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V),
        cutTestVec cut⟫) = 0 := by
  rw [htop]
  exact inner_normAllOnes_cutTestVec cut hV

/-- **The adjacency Rayleigh numerator at a cut is `≤ μ₂ · ‖x_S‖²`.**  Combining the
variational bound (`quadForm_le_secondSignedEigenvalue`) with the perpendicularity
of the cut test vector to the all-ones top eigenvector
(`perp_cutTestVec_of_top`):
`⟪x_S, A x_S⟫ ≤ secondSignedEigenvalue G i₀ · ‖x_S‖²`. -/
theorem quadForm_cutTestVec_le_secondSignedEigenvalue (G : ConstraintGraph V S)
    (i₀ : V) (hV : 0 < Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (cut : Finset V) :
    (⟪cutTestVec cut,
        Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫) ≤
      G.secondSignedEigenvalue i₀ * ‖cutTestVec cut‖ ^ 2 :=
  quadForm_le_secondSignedEigenvalue G i₀ (cutTestVec cut)
    (perp_cutTestVec_of_top G i₀ hV htop cut)

/-- **The cut Rayleigh quotient is `≥ d − μ₂` (easy Cheeger direction).**  For a
`d`-regular graph with all-ones top index `i₀` and any **proper** cut `S`
(`0 < ‖x_S‖²`, i.e. `S` neither empty nor everything), the spectral gap is bounded
above by the cut's Rayleigh deficit:

  `d − secondSignedEigenvalue G i₀  ≤  cutEdgeCount(S) / ‖x_S‖²`.

Proof: divide `quadForm_cutTestVec_le_secondSignedEigenvalue`
(`⟪x_S, A x_S⟫ ≤ μ₂‖x_S‖²`) by `‖x_S‖² > 0`, use the closed Rayleigh form
`rayleigh_cutTestVec_eq` (`Rayleigh(x_S) = d − cutEdgeCount(S)/‖x_S‖²`), and
rearrange.  This is the easy half of Cheeger: every cut certifies the gap is at
most its Rayleigh deficit.  The converse (that *some* cut realizes the gap, giving
`d − μ₂ ≥ h²/(2d)`) is the level-set sweep later in this file, completed at an
eigenvector in `edgeExpansion_sq_le_eigenvalue`. -/
theorem gap_le_cutRayleigh {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (i₀ : V) (hV : 0 < Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (cut : Finset V) (hpos : 0 < ‖cutTestVec cut‖ ^ 2) :
    (d : ℝ) - G.secondSignedEigenvalue i₀ ≤
      (G.cutEdgeCount cut : ℝ) / ‖cutTestVec cut‖ ^ 2 := by
  -- Rayleigh(x_S) ≤ μ₂
  have hray_le : (⟪cutTestVec cut,
        Matrix.toEuclideanLin G.adjCountMatrix (cutTestVec cut)⟫) /
        ‖cutTestVec cut‖ ^ 2 ≤ G.secondSignedEigenvalue i₀ := by
    rw [div_le_iff₀ hpos]
    exact quadForm_cutTestVec_le_secondSignedEigenvalue G i₀ hV htop cut
  -- Rayleigh(x_S) = d − cutEdgeCount/‖x_S‖²
  rw [rayleigh_cutTestVec_eq hreg cut hpos] at hray_le
  linarith

/-! ## Reducing the `hcheeger` `∀`-bound to a single scalar `μ₂ ≤ lam`

The hypothesis `hcheeger` of `cheegerSpectralOutput_of_irreducible` is a universally
quantified upper bound on *every* non-top eigenvalue.  Since `μ₂` is by definition
the maximum of those eigenvalues, the entire family of bounds collapses to the
*single* scalar inequality `secondSignedEigenvalue G i₀ ≤ lam`.  This is the
bound the converse Cheeger sweep must deliver; this section handles the `∀ i ≠ i₀`
quantifier. -/

/-- **`μ₂ ≤ lam` ⟹ every non-top eigenvalue `≤ lam`.**  The `secondSignedEigenvalue`
dominates each non-top eigenvalue, so a single scalar bound on `μ₂` propagates to
the whole `∀ i ≠ i₀` family that `SpectralGapWitness.gap` / `hcheeger` needs. -/
theorem eigenvalues_le_of_secondSignedEigenvalue_le (G : ConstraintGraph V S)
    (i₀ : V) (lam : ℝ) (hμ : G.secondSignedEigenvalue i₀ ≤ lam) :
    ∀ i : V, i ≠ i₀ → G.eigenvalues i ≤ lam :=
  fun i hi => le_trans (eigenvalues_le_secondSignedEigenvalue G i₀ i hi) hμ

/-- **The `hcheeger` hypothesis of `cheegerSpectralOutput_of_irreducible`, reduced
to the single scalar inequality `μ₂ ≤ lam` per top index.**  Producing the
signed-Cheeger `∀ i ≠ i₀` upper bound is equivalent (via
`eigenvalues_le_of_secondSignedEigenvalue_le`) to bounding the *second-largest
signed eigenvalue* `secondSignedEigenvalue G i₀` at each candidate top index `i₀`
by `lam`.  This reduces the converse-Cheeger input to a single scalar gap
estimate. -/
theorem hcheeger_of_secondSignedEigenvalue_le (G : ConstraintGraph V S) (lam : ℝ)
    (hμ : ∀ i₀ : V, G.secondSignedEigenvalue i₀ ≤ lam) :
    ∀ i₀ : V, ∀ i : V, i ≠ i₀ → G.eigenvalues i ≤ lam :=
  fun i₀ => eigenvalues_le_of_secondSignedEigenvalue_le G i₀ lam (hμ i₀)

/-- **`CheegerSpectralOutput` from connectivity and the scalar second-eigenvalue
bound.**  A form of `cheegerSpectralOutput_of_irreducible` whose Cheeger input is
reduced from the `∀ i₀, ∀ i ≠ i₀` family to the *single scalar*
`secondSignedEigenvalue (addSelfLoopsCount G c) i₀ ≤ cheegerLam d h` (at every top
index `i₀`).  The `∀`-quantifier is handled by
`hcheeger_of_secondSignedEigenvalue_le`; the remaining input is the
converse-Cheeger scalar gap estimate `μ₂(G') ≤ cheegerLam`. -/
noncomputable def cheegerSpectralOutput_of_irreducible_secondEigenvalue {S : Type*}
    (n : ℕ) [Nonempty (Fin n)] {G : ConstraintGraph (Fin n) S} {d : ℕ} {h : ℝ}
    (hreg : G.IsRegularWithLoops d) {c : ℕ} (hd2 : 2 * c = d)
    (hpos : 0 < cheegerLam d h) (hlt : cheegerLam d h < (2 * d : ℝ))
    (hirr : (addSelfLoopsCount G c).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Fin n) (a : ℝ),
      ((addSelfLoopsCount G c).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Fin n))
        = a • indicatorVec (Finset.univ : Finset (Fin n)) → 0 ≤ a)
    (hμ : ∀ i₀ : Fin n,
      (addSelfLoopsCount G c).secondSignedEigenvalue i₀ ≤ cheegerLam d h) :
    CheegerSpectralOutput n G d h :=
  cheegerSpectralOutput_of_irreducible n hreg hd2 hpos hlt hirr hsign
    (fun i₀ _ i hi =>
      eigenvalues_le_of_secondSignedEigenvalue_le (addSelfLoopsCount G c) i₀
        (cheegerLam d h) (hμ i₀) i hi)

/-! ## The isoperimetric denominator bound and the easy Cheeger bound `d − μ₂ ≤ 2h`

The cut-Rayleigh denominator `‖x_S‖² = |S|(1 − |S|/n)` (the cut variance) is, for
an *admissible* cut (`2|S| ≤ n`), at least `|S|/2`.  This converts the Rayleigh
ratio `cutEdgeCount(S)/‖x_S‖²` into (twice) the **expansion ratio**
`cutEdgeCount(S)/|S|`, so the easy-direction gap bound `d − μ₂ ≤ cutEdgeCount/‖x_S‖²`
upgrades to `d − μ₂ ≤ 2·cutEdgeCount(S)/|S|`.  Minimizing over admissible cuts gives
the easy Cheeger bound `d − μ₂ ≤ 2·h(G)`. -/

/-- For an admissible cut (`2|S| ≤ n`, `S` nonempty), the cut variance satisfies
`‖x_S‖² ≥ |S|/2`.  Proof: `‖x_S‖² = |S|(1 − |S|/n)` (`normSq_cutTestVec`), and
`2|S| ≤ n` gives `|S|/n ≤ 1/2`, so `1 − |S|/n ≥ 1/2`. -/
theorem normSq_cutTestVec_ge_half {V : Type*} [DecidableEq V] [Fintype V]
    (cut : Finset V) (hV : 0 < Fintype.card V)
    (hadm : 2 * cut.card ≤ Fintype.card V) :
    (cut.card : ℝ) / 2 ≤ ‖cutTestVec cut‖ ^ 2 := by
  rw [normSq_cutTestVec cut hV]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hcard : (2 : ℝ) * cut.card ≤ Fintype.card V := by exact_mod_cast hadm
  have hcard0 : (0 : ℝ) ≤ cut.card := by positivity
  -- |S| − |S|²/n − |S|/2 = |S|·( (n − 2|S|) / (2n) ) ≥ 0
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at *
  have hkey : (cut.card : ℝ) ^ 2 / Fintype.card V ≤ (cut.card : ℝ) / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num : (0:ℝ) < 2)]
    nlinarith [hcard, hcard0]
  linarith

/-- **The cut-Rayleigh ratio is `≤ 2·(expansion ratio)` on an admissible cut.**  For
a *proper admissible* nonempty cut (`0 < |S|`, `2|S| ≤ n`),
`cutEdgeCount(S)/‖x_S‖² ≤ 2·cutEdgeCount(S)/|S|`, because `‖x_S‖² ≥ |S|/2 > 0`.
This is the denominator comparison that turns the Rayleigh ratio into the
edge-expansion ratio. -/
theorem cutRayleigh_le_two_expansionRatio {V : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} (cut : Finset V) (hV : 0 < Fintype.card V)
    (hne : cut.Nonempty) (hadm : 2 * cut.card ≤ Fintype.card V) :
    (G.cutEdgeCount cut : ℝ) / ‖cutTestVec cut‖ ^ 2 ≤
      2 * ((G.cutEdgeCount cut : ℝ) / cut.card) := by
  have hcard0 : (0 : ℝ) < cut.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hhalf : (cut.card : ℝ) / 2 ≤ ‖cutTestVec cut‖ ^ 2 :=
    normSq_cutTestVec_ge_half cut hV hadm
  have hnormpos : (0 : ℝ) < ‖cutTestVec cut‖ ^ 2 := by
    have : (0 : ℝ) < (cut.card : ℝ) / 2 := by positivity
    linarith
  have hnum : (0 : ℝ) ≤ (G.cutEdgeCount cut : ℝ) := by positivity
  rw [div_le_iff₀ hnormpos]
  rw [mul_div_assoc']
  rw [div_mul_eq_mul_div, le_div_iff₀ hcard0]
  nlinarith [hhalf, hnum, mul_le_mul_of_nonneg_left hhalf (by positivity : (0:ℝ) ≤ 2 * (G.cutEdgeCount cut : ℝ))]

/-- **Per-cut easy Cheeger bound:** `d − μ₂ ≤ 2·cutEdgeCount(S)/|S|`.  For a proper
admissible cut (`0 < |S|`, `2|S| ≤ n`), the spectral gap is bounded by twice the
cut's edge-expansion ratio.  Chains `gap_le_cutRayleigh` (gap ≤ cut Rayleigh) with
`cutRayleigh_le_two_expansionRatio` (cut Rayleigh ≤ 2·expansion ratio). -/
theorem gap_le_two_expansionRatio {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (i₀ : V) (hV : 0 < Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (cut : Finset V) (hne : cut.Nonempty) (hadm : 2 * cut.card ≤ Fintype.card V) :
    (d : ℝ) - G.secondSignedEigenvalue i₀ ≤
      2 * ((G.cutEdgeCount cut : ℝ) / cut.card) := by
  have hhalf : (cut.card : ℝ) / 2 ≤ ‖cutTestVec cut‖ ^ 2 :=
    normSq_cutTestVec_ge_half cut hV hadm
  have hcard0 : (0 : ℝ) < cut.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hnormpos : (0 : ℝ) < ‖cutTestVec cut‖ ^ 2 := by
    have : (0 : ℝ) < (cut.card : ℝ) / 2 := by positivity
    linarith
  calc
    (d : ℝ) - G.secondSignedEigenvalue i₀
        ≤ (G.cutEdgeCount cut : ℝ) / ‖cutTestVec cut‖ ^ 2 :=
          gap_le_cutRayleigh hreg i₀ hV htop cut hnormpos
    _ ≤ 2 * ((G.cutEdgeCount cut : ℝ) / cut.card) :=
          cutRayleigh_le_two_expansionRatio cut hV hne hadm

/-- **The easy Cheeger inequality `d − μ₂ ≤ 2·h(G)`.**  For a `d`-regular graph with
all-ones top index `i₀` on `≥ 2` vertices, the spectral gap `d − μ₂` is bounded by
twice the edge expansion.  Since `h(G)` is the *minimum* of `cutEdgeCount(S)/|S|`
over admissible cuts, and `gap_le_two_expansionRatio` bounds the gap by twice each
such ratio, the bound holds against the minimum (`Finset.le_inf'`).

This is the *easy* direction of Cheeger (combinatorial expansion lower-bounds the
spectral gap up to a factor 2).  The converse `d − μ₂ ≥ h²/(2d)`
(equivalently `μ₂ ≤ cheegerLam`, the `hcheeger` input) is the quadratic
level-set/co-area sweep below. -/
theorem gap_le_two_edgeExpansion {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) (i₀ : V) (hV2 : 2 ≤ Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V)) :
    (d : ℝ) - G.secondSignedEigenvalue i₀ ≤ 2 * G.edgeExpansion := by
  have hV : 0 < Fintype.card V := by omega
  rw [edgeExpansion]
  -- the admissible-cut family is nonempty (any singleton is admissible when n ≥ 2)
  set cuts : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card V) with hcuts
  have hsingleton : ∃ v : V, ({v} : Finset V) ∈ cuts := by
    obtain ⟨v⟩ := Finset.card_pos.mp hV
    refine ⟨v, ?_⟩
    rw [hcuts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.singleton_nonempty v, ?_⟩
    rw [Finset.card_singleton]; omega
  have hne : cuts.Nonempty := hsingleton.elim fun v hv => ⟨_, hv⟩
  rw [dite_eq_left hne]
  -- Reduce to `(d − μ₂)/2 ≤ inf'`, then bound the inf' below by `le_inf'`.
  rw [show (2 : ℝ) * cuts.inf' hne (fun X => (G.cutEdgeCount X : ℝ) / X.card)
        = cuts.inf' hne (fun X => (G.cutEdgeCount X : ℝ) / X.card) * 2 from by ring]
  rw [← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Finset.le_inf'
  intro X hX
  have hmem := Finset.mem_filter.mp hX
  have hXne : X.Nonempty := hmem.2.1
  have hXadm : 2 * X.card ≤ Fintype.card V := hmem.2.2
  have hgap := gap_le_two_expansionRatio hreg i₀ hV htop X hXne hXadm
  linarith

/-! ## Self-loops preserve edge expansion

Adding self-loops `(i, i)` never changes any cut: a self-loop has both endpoints
equal, so it can never have *exactly one* endpoint in `X`.  Hence
`cutEdgeCount (addSelfLoopsCount G c) X = cutEdgeCount G X` for every cut, and therefore
`edgeExpansion (addSelfLoopsCount G c) = edgeExpansion G`.  This is the bookkeeping that
lets the converse-Cheeger gap bound for the self-looped (degree-doubled) graph be
phrased in terms of the *original* graph's edge expansion `h(G)`. -/

/-- The self-loop pairs contribute nothing to any cut: filtering the self-loop
multiset `⋃ᵢ (i,i)×c` by the cut predicate yields the empty multiset, since a
self-loop `(i,i)` can never have exactly one endpoint in `X`. -/
theorem cutEdgeCount_addSelfLoopsCount {V : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (c : ℕ) (X : Finset V) :
    (addSelfLoopsCount G c).cutEdgeCount X = G.cutEdgeCount X := by
  unfold cutEdgeCount
  rw [underlyingMultiset_addSelfLoopsCount, Multiset.filter_add]
  -- the self-loop part filters to ∅
  have hloop :
      ((Finset.univ : Finset V).val.bind
          (fun i => Multiset.replicate c ((i, i) : V × V))).filter
        (fun p => (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.1 ∉ X ∧ p.2 ∈ X)) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp
    rw [Multiset.mem_bind] at hp
    obtain ⟨i, _, hpi⟩ := hp
    rw [Multiset.mem_replicate] at hpi
    rcases hpi with ⟨_, rfl⟩
    -- p = (i, i): both disjuncts require `i ∈ X ∧ i ∉ X`, impossible
    simp only [not_or, not_and, not_not]
    constructor <;> intro h <;> exact h
  rw [hloop, add_zero]

/-- **Self-loops preserve edge expansion:** `h(addSelfLoopsCount G c) = h(G)`.  Every cut
has the same crossing-edge count (`cutEdgeCount_addSelfLoopsCount`), and the
admissible-cut family depends only on the vertex set, so the minimum ratio is
unchanged. -/
theorem edgeExpansion_addSelfLoopsCount {V : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (c : ℕ) :
    (addSelfLoopsCount G c).edgeExpansion = G.edgeExpansion := by
  unfold edgeExpansion
  simp only [cutEdgeCount_addSelfLoopsCount]

/-! ## The converse-Cheeger input, in its quadratic form

The remaining input of `cheegerSpectralOutput_of_irreducible_secondEigenvalue`
is the scalar bound `μ₂(G') ≤ cheegerLam d h` on the second-largest
signed eigenvalue of the self-looped graph `G'`.  Since
`cheegerLam d h = 2d − h²/(4d)`, this is *algebraically equivalent* to the
**converse Cheeger gap inequality**

  `2d − μ₂(G')  ≥  h² / (4d)`,

i.e. the spectral gap of the `2d`-regular self-looped graph is at least
`h(G')²/(2·2d)` (recall `h(G') = h(G) ≥ h`, `edgeExpansion_addSelfLoopsCount`).  This is
the quadratic isoperimetric / level-set sweep; the equivalence below states it as a single
inequality. -/

/-- **The converse-Cheeger bound as a single equivalence.**  For `0 < d`, the
target eigenvalue bound `μ₂ ≤ cheegerLam d h = 2d − h²/(4d)` is *equivalent* to the
quadratic spectral-gap inequality `h²/(4d) ≤ 2d − μ₂`. -/
theorem secondSignedEigenvalue_le_cheegerLam_iff (d : ℕ) (h μ : ℝ) :
    μ ≤ cheegerLam d h ↔ h ^ 2 / (4 * d) ≤ (2 * d : ℝ) - μ := by
  unfold cheegerLam
  constructor <;> intro hyp <;> linarith

/-! ## The Cheeger sweep: Cauchy–Schwarz core

The converse-Cheeger inequality is proved by the **level-set sweep**: for a
nonnegative test vector `y`, some threshold cut `S_τ = {v : y v > τ}` has small
edge-expansion, certified by a Cauchy–Schwarz inequality over the weighted edge
sums.  This section proves the algebraic Cauchy–Schwarz core of that sweep, the
weighted edge-sum inequality

  `(∑_{i,j} a_{ij}·|y_i² − y_j²|)²  ≤  (∑_{i,j} a_{ij}·(y_i − y_j)²) · (∑_{i,j} a_{ij}·(y_i + y_j)²)`,

which factors `|y_i² − y_j²| = |y_i − y_j|·|y_i + y_j|` and applies Cauchy–Schwarz
to the weights `√a_{ij}|y_i − y_j|` and `√a_{ij}|y_i + y_j|`.  These steps need no
graph structure; they are `Fintype`-sum inequalities, and are
exactly the comparison the threshold sweep invokes. -/

/-- **Pointwise Cauchy–Schwarz factor identity.**  For a nonnegative weight `a` and
reals `s, t`, `(a·|s² − t²|)² = (a·(s − t)²)·(a·(t + s)²)`.  This is the per-edge
factorization `|s² − t²| = |s − t|·|s + t|` (squared), the pointwise input to the
summed Cauchy–Schwarz step. -/
theorem cheeger_cs_pointwise (a s t : ℝ) :
    (a * |s ^ 2 - t ^ 2|) ^ 2 = (a * (s - t) ^ 2) * (a * (t + s) ^ 2) := by
  have h : |s ^ 2 - t ^ 2| ^ 2 = (s ^ 2 - t ^ 2) ^ 2 := sq_abs _
  rw [mul_pow, h]
  ring

/-- **The Cheeger Cauchy–Schwarz step (squared form).**  For any nonnegative weight
family `a : ι × ι → ℝ` and any real function `y : ι → ℝ`,

  `(∑ p, a p · |y p.1² − y p.2²|)²
      ≤ (∑ p, a p · (y p.1 − y p.2)²) · (∑ p, a p · (y p.1 + y p.2)²)`.

Proof: apply `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with
`r p = a p·|y p.1² − y p.2²|`, `f p = a p·(y p.1 − y p.2)²`,
`g p = a p·(y p.2 + y p.1)²`, whose pointwise hypothesis `r² ≤ f·g` is the
*equality* `cheeger_cs_pointwise`.  Nonnegativity of `f, g` needs `0 ≤ a p`. -/
theorem cheeger_cauchy_schwarz {ι : Type*} [Fintype ι] (a : ι × ι → ℝ)
    (ha : ∀ p, 0 ≤ a p) (y : ι → ℝ) :
    (∑ p : ι × ι, a p * |y p.1 ^ 2 - y p.2 ^ 2|) ^ 2 ≤
      (∑ p : ι × ι, a p * (y p.1 - y p.2) ^ 2) *
        (∑ p : ι × ι, a p * (y p.2 + y p.1) ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro p _; exact mul_nonneg (ha p) (sq_nonneg _)
  · intro p _; exact mul_nonneg (ha p) (sq_nonneg _)
  · intro p _
    rw [cheeger_cs_pointwise (a p) (y p.1) (y p.2)]

/-- **Pointwise `(s + t)² ≤ 2(s² + t²)`.**  The elementary bound feeding the
"plus-square" side of the Cheeger Cauchy–Schwarz step. -/
theorem add_sq_le_two_mul_sq_add_sq (s t : ℝ) :
    (s + t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (s - t)]

/-- **The "plus-square" weighted sum is bounded by twice the symmetric square sum.**
`∑ p, a p·(y p.1 + y p.2)² ≤ 2·∑ p, a p·(y p.1² + y p.2²)` for nonnegative weights.
Pointwise `add_sq_le_two_mul_sq_add_sq` times the nonnegative weight, summed. -/
theorem sum_weighted_add_sq_le {ι : Type*} [Fintype ι] (a : ι × ι → ℝ)
    (ha : ∀ p, 0 ≤ a p) (y : ι → ℝ) :
    (∑ p : ι × ι, a p * (y p.1 + y p.2) ^ 2) ≤
      2 * ∑ p : ι × ι, a p * (y p.1 ^ 2 + y p.2 ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have := add_sq_le_two_mul_sq_add_sq (y p.1) (y p.2)
  calc a p * (y p.1 + y p.2) ^ 2
      ≤ a p * (2 * (y p.1 ^ 2 + y p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left this (ha p)
    _ = 2 * (a p * (y p.1 ^ 2 + y p.2 ^ 2)) := by ring

/-! ### The Cheeger sweep, specialised to the adjacency weights

We now instantiate the abstract Cauchy–Schwarz core at the **adjacency weight**
`a (i, j) = adjCount i j`, converting the `∑ p : V × V` sums of
`cheeger_cauchy_schwarz` / `sum_weighted_add_sq_le` into the graph double sums
`∑ i, ∑ j`, and identifying the two factor sums with the Dirichlet form
`2(d‖x‖² − ⟪x,Ax⟫)` (`two_degree_sub_quadForm_eq`) and the signless form
`2(⟪x,Ax⟫ + d‖x‖²)` (`two_quadForm_add_degree_eq`).  The product bound becomes an
inequality between the *symmetric-difference* edge sum `∑ adjCount·|x_i²−x_j²|`
and the Dirichlet energy times `4d‖x‖²`, the quantity the threshold sweep
compares the chosen cut's expansion against. -/

/-- The product double sum over `V × V` of an adjacency-weighted symmetric function
`F` equals the iterated `∑ i, ∑ j` double sum. -/
theorem sum_prod_adjWeighted {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (F : V → V → ℝ) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * F p.1 p.2) =
      ∑ i, ∑ j, (G.adjCount i j : ℝ) * F i j := by
  rw [Fintype.sum_prod_type]

/-- **The adjacency Dirichlet sum, as a `∑ p` over `V × V`.**  The Cauchy–Schwarz
"difference" factor `∑ p, adjCount p.1 p.2·(x p.1 − x p.2)²` equals the Dirichlet
energy `2(d‖x‖² − ⟪x, A x⟫)` for a `d`-regular graph. -/
theorem sum_prod_dirichlet {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (x : EuclideanSpace ℝ V) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * (x p.1 - x p.2) ^ 2) =
      2 * ((d : ℝ) * ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫) := by
  rw [sum_prod_adjWeighted G (fun i j => (x i - x j) ^ 2),
    two_degree_sub_quadForm_eq hreg]

/-- **The adjacency signless sum, as a `∑ p` over `V × V`.**  The Cauchy–Schwarz
"sum" factor `∑ p, adjCount p.1 p.2·(x p.2 + x p.1)²` equals the signless energy
`2(⟪x, A x⟫ + d‖x‖²)` for a `d`-regular graph. -/
theorem sum_prod_signless {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (x : EuclideanSpace ℝ V) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * (x p.2 + x p.1) ^ 2) =
      2 * (⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ + (d : ℝ) * ‖x‖ ^ 2) := by
  rw [sum_prod_adjWeighted G (fun i j => (x j + x i) ^ 2), two_quadForm_add_degree_eq hreg]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [add_comm (x j) (x i)]

/-- The signless edge energy is bounded by `4d·‖x‖²`: using `⟪x, A x⟫ ≤ d‖x‖²`
(`quadForm_adjCountMatrix_le_degree`) in `sum_prod_signless`. -/
theorem sum_prod_signless_le {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (x : EuclideanSpace ℝ V) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * (x p.2 + x p.1) ^ 2) ≤
      4 * (d : ℝ) * ‖x‖ ^ 2 := by
  rw [sum_prod_signless hreg]
  have h := quadForm_adjCountMatrix_le_degree hreg x
  nlinarith [h]

/-- **The Cheeger sweep Cauchy–Schwarz bound (adjacency form).**  For a `d`-regular
graph and any `x`, the squared symmetric-difference edge sum is bounded by the
Dirichlet energy times `4d‖x‖²`:

  `(∑ p, adjCount p.1 p.2·|x p.1² − x p.2²|)²
      ≤ 2·(d‖x‖² − ⟪x, A x⟫) · 4d‖x‖²`.

This is the exact inequality the threshold sweep uses: the left side, summed over
threshold cuts, controls the cut sizes; the right side is the Dirichlet energy
(Rayleigh numerator) times the volume, giving `edgeExpansion² ≤ 4d·Rayleigh`. -/
theorem cheeger_cs_adjacency {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (x : EuclideanSpace ℝ V) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * |x p.1 ^ 2 - x p.2 ^ 2|) ^ 2 ≤
      (2 * ((d : ℝ) * ‖x‖ ^ 2 -
          ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫)) *
        (4 * (d : ℝ) * ‖x‖ ^ 2) := by
  have hcs :=
    cheeger_cauchy_schwarz (fun p : V × V => (G.adjCount p.1 p.2 : ℝ))
      (fun p => by positivity) x
  have hdir := sum_prod_dirichlet hreg x
  have hsign := sum_prod_signless_le hreg x
  rw [hdir] at hcs
  -- bound the product's second factor up using the signless bound (both factors ≥ 0)
  have hdir_nonneg : (0 : ℝ) ≤
      2 * ((d : ℝ) * ‖x‖ ^ 2 -
        ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫) := by
    rw [← hdir]
    apply Finset.sum_nonneg; intro p _; positivity
  calc (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * |x p.1 ^ 2 - x p.2 ^ 2|) ^ 2
      ≤ (2 * ((d : ℝ) * ‖x‖ ^ 2 -
            ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫)) *
          (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * (x p.2 + x p.1) ^ 2) := hcs
    _ ≤ (2 * ((d : ℝ) * ‖x‖ ^ 2 -
            ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫)) *
          (4 * (d : ℝ) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsign hdir_nonneg

/-! ### The Cheeger sweep CS bound at an eigenvector

Instantiating `cheeger_cs_adjacency` at the `i`-th orthonormal eigenvector
`v_i = eigenvectorBasis i`, the Rayleigh numerator `⟪v_i, A v_i⟫` is exactly
`eigenvalues i` (since `A v_i = (eigenvalues i)·v_i` and `‖v_i‖ = 1`), so the
Dirichlet energy is `2(d − eigenvalues i)` and the squared symmetric-difference
edge sum is bounded by `8d·(d − eigenvalues i)`.  This is the precise quantity the
level-set sweep would turn into the cut inequality `h² ≤ 4d·(d − λ)`. -/

/-- The adjacency Rayleigh form at the `i`-th eigenvector equals `eigenvalues i`:
`⟪v_i, A v_i⟫ = eigenvalues i` (using `A v_i = (eigenvalues i)·v_i` and the
orthonormality `‖v_i‖ = 1`). -/
theorem quadForm_eigenvectorBasis {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (i : V) :
    ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
        Matrix.toEuclideanLin G.adjCountMatrix
          (G.isHermitian_adjCountMatrix.eigenvectorBasis i)⟫ =
      G.eigenvalues i := by
  rw [Spectral.toEuclideanLin_eigenvectorBasis G.adjCountMatrix
    G.isHermitian_adjCountMatrix i, inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  have hnorm : ‖(G.isHermitian_adjCountMatrix.eigenvectorBasis i :
      EuclideanSpace ℝ V)‖ = 1 :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.1 i
  rw [hnorm]
  simp [eigenvalues]

/-- The squared norm of the `i`-th eigenvector is `1` (orthonormal eigenbasis). -/
theorem normSq_eigenvectorBasis {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (i : V) :
    ‖(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
  have hnorm : ‖(G.isHermitian_adjCountMatrix.eigenvectorBasis i :
      EuclideanSpace ℝ V)‖ = 1 :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.1 i
  rw [hnorm]; norm_num

/-- **The Cheeger sweep CS bound at the `i`-th eigenvector.**  For a `d`-regular
graph, the squared symmetric-difference edge sum of the `i`-th eigenvector
`v_i = eigenvectorBasis i` is bounded by `8d·(d − eigenvalues i)`:

  `(∑ p, adjCount p.1 p.2·|v_i p.1² − v_i p.2²|)² ≤ 8d·(d − eigenvalues i)`.

For the `μ₂`-eigenvector this is `8d·(d − μ₂)`, the value the level-set sweep
converts into `h² ≤ 4d·(d − μ₂)` (the converse Cheeger inequality).  Specialises
`cheeger_cs_adjacency` via `quadForm_eigenvectorBasis` and `normSq_eigenvectorBasis`. -/
theorem cheeger_cs_eigenvectorBasis {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d) (i : V) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) *
        |(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) p.1 ^ 2 -
          (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) p.2 ^ 2|)
        ^ 2 ≤
      8 * (d : ℝ) * ((d : ℝ) - G.eigenvalues i) := by
  have hcs := cheeger_cs_adjacency hreg
    (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)
  rw [quadForm_eigenvectorBasis G i, normSq_eigenvectorBasis G i] at hcs
  calc (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) *
          |(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) p.1 ^ 2 -
            (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) p.2 ^ 2|)
          ^ 2
      ≤ (2 * ((d : ℝ) * 1 - G.eigenvalues i)) * (4 * (d : ℝ) * 1) := hcs
    _ = 8 * (d : ℝ) * ((d : ℝ) - G.eigenvalues i) := by ring

/-! ### The threshold-averaging principle (the sweep selection step)

The level-set sweep produces a *family* of threshold cuts `S_τ` and certifies, via
Cauchy–Schwarz, that the **weighted average** of the cut ratios is small.  The final
step is purely an averaging principle: if `∑ k, num k ≤ B·∑ k, den k` with all
`den k ≥ 0` and `∑ den k > 0` (and `num k ≥ 0`), then *some* index `k` realizes
`num k ≤ B·den k`.  This is the abstract selection lemma the sweep invokes to pull a
single good cut out of the averaged bound; it is independent of all graph
structure. -/

/-- **Threshold-averaging selection.**  If `∑ k ∈ s, num k ≤ B·∑ k ∈ s, den k` and
the denominators are nonnegative with positive total, then some `k ∈ s` satisfies
`num k ≤ B·den k`.  (Contrapositive: if every term had `num k > B·den k` then summing
would contradict the averaged bound.) -/
theorem exists_le_of_sum_le_mul_sum {ι : Type*} (s : Finset ι) (num den : ι → ℝ)
    (B : ℝ) (hden : ∀ k ∈ s, 0 ≤ den k) (hpos : 0 < ∑ k ∈ s, den k)
    (hsum : ∑ k ∈ s, num k ≤ B * ∑ k ∈ s, den k) :
    ∃ k ∈ s, num k ≤ B * den k := by
  by_contra hcon
  push Not at hcon
  -- every term strictly exceeds B·den k, so the sum strictly exceeds B·∑ den
  have hstrict : ∀ k ∈ s, B * den k < num k := fun k hk => hcon k hk
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with rfl | h
    · simp at hpos
    · exact h
  have hlt : ∑ k ∈ s, B * den k < ∑ k ∈ s, num k :=
    Finset.sum_lt_sum_of_nonempty hne hstrict
  rw [← Finset.mul_sum] at hlt
  linarith

/-- **Threshold-averaging selection, as a ratio.**  Under the same averaged bound
with *nonnegative numerators*, some `k ∈ s` with `den k > 0` achieves
`num k / den k ≤ B`.  Restricting to the positive-denominator part `s'` keeps the
denominator total (the zero-denominator terms drop out) and only *decreases* the
numerator total (numerators are nonnegative), so the averaged bound persists on `s'`,
where every selected index has a positive denominator. -/
theorem exists_ratio_le_of_sum_le_mul_sum {ι : Type*} (s : Finset ι)
    (num den : ι → ℝ) (B : ℝ) (hnum : ∀ k ∈ s, 0 ≤ num k)
    (hden : ∀ k ∈ s, 0 ≤ den k)
    (hpos : 0 < ∑ k ∈ s, den k)
    (hsum : ∑ k ∈ s, num k ≤ B * ∑ k ∈ s, den k) :
    ∃ k ∈ s, 0 < den k ∧ num k / den k ≤ B := by
  classical
  set s' := s.filter (fun k => 0 < den k) with hs'
  have hden_zero : ∀ k ∈ s, ¬ (0 < den k) → den k = 0 := by
    intro k hk hkn
    exact le_antisymm (le_of_not_gt hkn) (hden k hk)
  have hsplit_den : ∑ k ∈ s, den k = ∑ k ∈ s', den k := by
    rw [hs', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : 0 < den k
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hden_zero k hk h]
  have hpos' : 0 < ∑ k ∈ s', den k := by rw [← hsplit_den]; exact hpos
  have hden' : ∀ k ∈ s', 0 ≤ den k := fun k hk => hden k (Finset.mem_of_mem_filter k hk)
  -- The numerator sum only drops by restricting to s' (numerators nonnegative).
  have hnum_le : ∑ k ∈ s', num k ≤ ∑ k ∈ s, num k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k hk _ => hnum k hk)
  have hbound' : ∑ k ∈ s', num k ≤ B * ∑ k ∈ s', den k := by
    rw [← hsplit_den]; exact le_trans hnum_le hsum
  obtain ⟨k', hk', hk'le⟩ := exists_le_of_sum_le_mul_sum s' num den B hden' hpos' hbound'
  have hdk' : 0 < den k' := (Finset.mem_filter.mp hk').2
  exact ⟨k', Finset.mem_of_mem_filter k' hk', hdk', by rw [div_le_iff₀ hdk']; linarith⟩

/-! ### The per-pair coarea (layer-cake) identity

The level-set sweep rests on the **coarea formula**: for a function `g` taking
values on a strictly-monotone grid `t : ℕ → ℝ`, the difference `|g_i − g_j|` of two
grid values equals the gap-weighted count of thresholds `t_k` that *separate* the
pair, i.e. for which exactly one of `g_i, g_j` exceeds `t_k`.  This is the discrete
layer-cake / coarea identity, proved by telescoping
(`Finset.sum_Ico_sub`).  Summed over all edges, it converts the
symmetric-difference edge sum `∑ adjCount·|g_i − g_j|` into a gap-weighted sum of
*cut sizes*, connecting the Cauchy–Schwarz core to threshold cuts. -/

/-- **Per-pair coarea (telescoping).**  For a strictly monotone grid `t : ℕ → ℝ` and
two grid indices `kᵢ, kⱼ ≤ m`, the difference `|t kᵢ − t kⱼ|` equals the
gap-weighted count of separating thresholds:

  `∑_{k < m} [exactly one of t kᵢ, t kⱼ exceeds t k]·(t (k+1) − t k) = |t kᵢ − t kⱼ|`.

The crossing indicator `(t kᵢ > t k) ≠ (t kⱼ > t k)` selects exactly the thresholds
between the two values, and the gap sum telescopes (`Finset.sum_Ico_sub`).  This is
the discrete coarea atom of the Cheeger level-set sweep. -/
theorem coarea_pair (t : ℕ → ℝ) (hmono : StrictMono t) (m ki kj : ℕ)
    (hi : ki ≤ m) (hj : kj ≤ m) :
    (∑ k ∈ Finset.range m,
        (if (t ki > t k) ≠ (t kj > t k) then (t (k + 1) - t k) else 0)) =
      |t ki - t kj| := by
  rcases le_total kj ki with hle | hle
  · -- t kj ≤ t ki, so |t ki − t kj| = t ki − t kj
    rw [abs_of_nonneg (by have := hmono.monotone hle; linarith)]
    rw [← Finset.sum_Ico_sub t hle, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, gt_iff_lt,
      hmono.lt_iff_lt, ne_eq, eq_iff_iff]
    omega
  · -- t ki ≤ t kj, so |t ki − t kj| = t kj − t ki
    rw [abs_of_nonpos (by have := hmono.monotone hle; linarith)]
    rw [neg_sub, ← Finset.sum_Ico_sub t hle, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, gt_iff_lt,
      hmono.lt_iff_lt, ne_eq, eq_iff_iff]
    omega

/-- **The summed coarea (Fubini swap).**  Let `g : V → ℝ` take values on a strictly
monotone grid `t : ℕ → ℝ` via an index map `idx : V → ℕ` (`g v = t (idx v)`,
`idx v ≤ m`).  Then the adjacency-weighted symmetric-difference edge sum equals the
gap-weighted sum, over thresholds `t_k`, of the adjacency-weighted **crossing
counts** at `t_k`:

  `∑ p, a p·|g p.1 − g p.2|
      = ∑_{k < m} (t (k+1) − t k)·(∑ p, a p·[crossing of pair p at t_k])`.

Apply `coarea_pair` per pair, then swap the order of the (finite) double sum.  This
is the exact identity that turns the Cauchy–Schwarz edge sum into a sum over
threshold cuts. -/
theorem coarea_sum {ι : Type*} [Fintype ι] (a : ι × ι → ℝ) (g : ι → ℝ)
    (t : ℕ → ℝ) (hmono : StrictMono t) (m : ℕ) (idx : ι → ℕ)
    (hidx : ∀ v, g v = t (idx v)) (hle : ∀ v, idx v ≤ m) :
    (∑ p : ι × ι, a p * |g p.1 - g p.2|) =
      ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        (∑ p : ι × ι, a p *
          (if (g p.1 > t k) ≠ (g p.2 > t k) then (1 : ℝ) else 0)) := by
  -- expand each |g_i − g_j| by the per-pair coarea
  have hpair : ∀ p : ι × ι, a p * |g p.1 - g p.2| =
      ∑ k ∈ Finset.range m, a p *
        (if (g p.1 > t k) ≠ (g p.2 > t k) then (t (k + 1) - t k) else 0) := by
    intro p
    rw [hidx p.1, hidx p.2, ← coarea_pair t hmono m (idx p.1) (idx p.2)
      (hle p.1) (hle p.2), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun p _ => hpair p), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  by_cases hc : (g p.1 > t k) ≠ (g p.2 > t k)
  · simp [hc]; ring
  · simp [hc]

/-! ### Level-set cuts: the crossing count is `2·cutEdgeCount`

The threshold cut `levelCut g τ = {v : g v > τ}` is the upper level set.  A pair
`(i, j)` *crosses* `t_k` (the coarea indicator `(g_i > t_k) ≠ (g_j > t_k)`) exactly
when it is a cut edge of `levelCut g t_k`, so the adjacency-weighted crossing count
at `t_k` is `2·cutEdgeCount(levelCut g t_k)` (the ordered double sum double-counts
each unordered cut edge), via `cutSum_eq_two_cutEdgeCount`. -/

/-- The **upper level-set cut** `{v : g v > τ}`. -/
noncomputable def levelCut {V : Type*} [DecidableEq V] [Fintype V]
    (g : V → ℝ) (τ : ℝ) : Finset V :=
  (Finset.univ : Finset V).filter (fun v => g v > τ)

/-- Membership in `levelCut g τ` is `g v > τ`. -/
@[simp]
theorem mem_levelCut {V : Type*} [DecidableEq V] [Fintype V]
    (g : V → ℝ) (τ : ℝ) (v : V) : v ∈ levelCut g τ ↔ g v > τ := by
  simp [levelCut]

/-- The coarea crossing indicator at `t_k` equals the cut-edge indicator of
`levelCut g t_k`: `(g_i > t_k) ≠ (g_j > t_k)` iff exactly one of `i, j` is in the
level set. -/
theorem crossing_eq_cut {V : Type*} [DecidableEq V] [Fintype V]
    (g : V → ℝ) (τ : ℝ) (i j : V) :
    (if (g i > τ) ≠ (g j > τ) then (1 : ℝ) else 0) =
      (if (i ∈ levelCut g τ ∧ j ∉ levelCut g τ) ∨
          (i ∉ levelCut g τ ∧ j ∈ levelCut g τ) then (1 : ℝ) else 0) := by
  simp only [mem_levelCut]
  by_cases hi : g i > τ <;> by_cases hj : g j > τ <;> simp [hi, hj]

/-- **The adjacency-weighted crossing count is `2·cutEdgeCount(levelCut g τ)`.**  The
ordered double sum of `adjCount·[crossing at τ]` over `V × V` equals twice the
crossing-edge count of the level-set cut (each unordered cut edge contributes via
both orderings). -/
theorem crossing_sum_eq_two_cutEdgeCount {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (g : V → ℝ) (τ : ℝ) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) *
        (if (g p.1 > τ) ≠ (g p.2 > τ) then (1 : ℝ) else 0)) =
      2 * (G.cutEdgeCount (levelCut g τ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  rw [show (∑ i, ∑ j, (G.adjCount i j : ℝ) *
        (if (g i > τ) ≠ (g j > τ) then (1 : ℝ) else 0))
      = ∑ i, ∑ j, (G.adjCount i j : ℝ) *
        (if (i ∈ levelCut g τ ∧ j ∉ levelCut g τ) ∨
            (i ∉ levelCut g τ ∧ j ∈ levelCut g τ) then (1 : ℝ) else 0) from ?_]
  · exact cutSum_eq_two_cutEdgeCount G (levelCut g τ)
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [crossing_eq_cut g τ i j]

/-- **The coarea identity in terms of level-set cuts.**  Combining `coarea_sum`
(with weights `a = adjCount` and `g = y²` on a strictly-monotone grid) with
`crossing_sum_eq_two_cutEdgeCount`, the adjacency-weighted symmetric-difference edge
sum equals twice the gap-weighted sum of the level-set cut sizes:

  `∑ p, adjCount p.1 p.2·|g p.1 − g p.2|
      = 2·∑_{k < m} (t (k+1) − t k)·cutEdgeCount(levelCut g t_k)`.

The left side is the Cauchy–Schwarz edge sum, the right side a gap-weighted sum of
cut sizes. -/
theorem coarea_cutEdgeCount {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (g : V → ℝ) (t : ℕ → ℝ) (hmono : StrictMono t)
    (m : ℕ) (idx : V → ℕ) (hidx : ∀ v, g v = t (idx v)) (hle : ∀ v, idx v ≤ m) :
    (∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * |g p.1 - g p.2|) =
      2 * ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        (G.cutEdgeCount (levelCut g (t k)) : ℝ) := by
  rw [coarea_sum (fun p : V × V => (G.adjCount p.1 p.2 : ℝ)) g t hmono m idx hidx hle]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [crossing_sum_eq_two_cutEdgeCount G g (t k)]
  ring

/-! ### The volume coarea: `∑_v g_v = ∑_k gap_k·|levelCut g t_k|`

The Cheeger ratio's *denominator* (volume) also has a coarea expansion: for a
nonnegative `g` with `t 0 = 0`, the total mass `∑_v g_v` equals the gap-weighted sum
of the level-set cut *sizes* (cardinalities).  This is the per-vertex layer-cake
`g_v = ∑_k gap_k·[g_v > t_k]`, summed over `v` and swapped.  Together with
`coarea_cutEdgeCount` (the numerator), it gives the threshold-averaged Cheeger ratio
that the selection principle minimises. -/

/-- **Per-vertex volume layer-cake.**  For `t 0 = 0`, a strictly monotone grid, and
`g v = t (idx v)` with `idx v ≤ m`,
`g v = ∑_{k < m} (t (k+1) − t k)·[g v > t k]`.  Telescoping over the layers below
`g v`. -/
theorem volume_pair {V : Type*} (g : V → ℝ) (t : ℕ → ℝ) (hmono : StrictMono t)
    (ht0 : t 0 = 0) (m : ℕ) (idx : V → ℕ) (hidx : ∀ v, g v = t (idx v))
    (hle : ∀ v, idx v ≤ m) (v : V) :
    g v = ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        (if g v > t k then (1 : ℝ) else 0) := by
  -- per-layer, the volume indicator `[g v > t k]` matches the coarea crossing
  -- indicator `(g v > t k) ≠ (0 > t k)`, since `0 > t k` is always false (k ≥ 0).
  have hlayer : ∀ k ∈ Finset.range m,
      (t (k + 1) - t k) * (if g v > t k then (1 : ℝ) else 0)
        = (if (t (idx v) > t k) ≠ (t 0 > t k) then (t (k + 1) - t k) else 0) := by
    intro k _
    have hfalse : ¬ (t 0 > t k) := by
      have := hmono.monotone (Nat.zero_le k); rw [ht0] at this ⊢; linarith
    rw [hidx v]
    by_cases hc : t (idx v) > t k
    · rw [ite_eq_left hc]
      rw [ite_eq_left (by simp only [ne_eq, eq_iff_iff]; tauto)]
      ring
    · rw [ite_eq_right hc]
      rw [ite_eq_right (by simp only [ne_eq, eq_iff_iff]; tauto)]
      ring
  rw [Finset.sum_congr rfl hlayer]
  have hpair := coarea_pair t hmono m (idx v) 0 (hle v) (Nat.zero_le m)
  rw [hpair, abs_of_nonneg, hidx v, ht0]
  · ring
  · have := hmono.monotone (Nat.zero_le (idx v)); rw [ht0] at this; linarith

/-- **The volume coarea.**  `∑_v g v = ∑_{k < m} (t (k+1) − t k)·|levelCut g t_k|`
(the level-set cardinalities).  Sum `volume_pair` over `v` and swap. -/
theorem volume_coarea {V : Type*} [DecidableEq V] [Fintype V] (g : V → ℝ)
    (t : ℕ → ℝ) (hmono : StrictMono t) (ht0 : t 0 = 0) (m : ℕ) (idx : V → ℕ)
    (hidx : ∀ v, g v = t (idx v)) (hle : ∀ v, idx v ≤ m) :
    (∑ v, g v) = ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        ((levelCut g (t k)).card : ℝ) := by
  rw [Finset.sum_congr rfl
    (fun v _ => volume_pair g t hmono ht0 m idx hidx hle v), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.mul_sum]
  congr 1
  rw [levelCut, Finset.card_filter]
  push_cast
  rfl

/-! ### The Cheeger sweep, assembled: a threshold cut with small expansion

Given a strictly-monotone nonnegative grid `t` (with
`t 0 = 0`) on which `g = y²` lives (via an index map `idx`), the
numerator coarea (`coarea_cutEdgeCount`) and volume coarea (`volume_coarea`)
re-express the Cauchy–Schwarz bound `cheeger_cs_adjacency` as an *averaged* cut
inequality `∑_k gap_k·cutEdgeCount(S_k) ≤ B·∑_k gap_k·|S_k|`, where the level-set
cuts `S_k = levelCut g t_k` have the same gap weights on both sides.  The
threshold-averaging selection (`exists_ratio_le_of_sum_le_mul_sum`) then extracts a
single threshold cut `S_k` with `cutEdgeCount(S_k)/|S_k| ≤ B`.

The grid `t` and index map `idx` (the sorted distinct values of `y²`) are *data* of the
sweep, taken as hypotheses here. They are constructed for a concrete `y` in
`PCP.Dinur.Cheeger.Grid`. -/

/-- The gap weights of a strictly-monotone grid are nonnegative. -/
theorem grid_gap_nonneg (t : ℕ → ℝ) (hmono : StrictMono t) (k : ℕ) :
    0 ≤ t (k + 1) - t k := by
  have := hmono (Nat.lt_succ_self k); linarith

/-- **The assembled Cheeger sweep (averaged form).**  For a `d`-regular graph and a
test vector `y`, set `g = y²` (`g v = (y v)²`) on a strictly-monotone nonnegative
grid `t` (`t 0 = 0`, `g v = t (idx v)`, `idx v ≤ m`).  Then the gap-weighted sum of
the level-set cut sizes satisfies

  `(2·∑_k gap_k·cutEdgeCount(S_k))² ≤ DirichletEnergy(y) · 4d‖y‖²`,

where `S_k = levelCut g t_k`.  This is `cheeger_cs_adjacency` re-expressed through the
numerator coarea; it is the averaged cut inequality used by the selection principle. -/
theorem cheeger_sweep_averaged {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (y : EuclideanSpace ℝ V) (t : ℕ → ℝ) (hmono : StrictMono t) (m : ℕ)
    (idx : V → ℕ) (hidx : ∀ v, (y v) ^ 2 = t (idx v)) (hle : ∀ v, idx v ≤ m) :
    (2 * ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        (G.cutEdgeCount (levelCut (fun v => (y v) ^ 2) (t k)) : ℝ)) ^ 2 ≤
      (2 * ((d : ℝ) * ‖y‖ ^ 2 -
          ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫)) *
        (4 * (d : ℝ) * ‖y‖ ^ 2) := by
  have hcs := cheeger_cs_adjacency hreg y
  -- the CS left side is `(∑ p, adjCount·|y_p1² − y_p2²|)²`; rewrite the inner edge sum
  -- as the gap-weighted cut sum via the numerator coarea.
  have hco := coarea_cutEdgeCount G (fun v => (y v) ^ 2) t hmono m idx hidx hle
  -- align the |·| arguments: `|y p.1² − y p.2²| = |g p.1 − g p.2|` with `g = y²`.
  rw [hco] at hcs
  exact hcs

/-- The squared Euclidean norm is the sum of coordinate squares:
`‖y‖² = ∑ v, (y v)²`. -/
theorem normSq_eq_sum_sq {V : Type*} [Fintype V] (y : EuclideanSpace ℝ V) :
    ‖y‖ ^ 2 = ∑ v, (y v) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  apply Finset.sum_congr rfl; intro v _
  rw [Real.norm_eq_abs, sq_abs]

/-- **The level-set volume equals `‖y‖²`.**  For `g = y²` on the grid, the
gap-weighted sum of level-set cardinalities (`volume_coarea`) equals `∑ v, (y v)²`,
which is `‖y‖²` (`normSq_eq_sum_sq`).  The Cheeger ratio's denominator. -/
theorem levelSet_volume_eq_normSq {V : Type*} [DecidableEq V] [Fintype V]
    (y : EuclideanSpace ℝ V) (t : ℕ → ℝ) (hmono : StrictMono t) (ht0 : t 0 = 0)
    (m : ℕ) (idx : V → ℕ) (hidx : ∀ v, (y v) ^ 2 = t (idx v)) (hle : ∀ v, idx v ≤ m) :
    (∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        ((levelCut (fun v => (y v) ^ 2) (t k)).card : ℝ)) = ‖y‖ ^ 2 := by
  rw [normSq_eq_sum_sq]
  exact (volume_coarea (fun v => (y v) ^ 2) t hmono ht0 m idx hidx hle).symm

/-- **`N² ≤ B²·Vol²` (with `N, Vol, B ≥ 0`) gives `N ≤ B·Vol`.**  Elementary square
root monotonicity step of the sweep: the averaged numerator is bounded by `B` times
the volume. -/
theorem le_of_sq_le_sq_mul {N Vol B : ℝ} (hVol : 0 ≤ Vol)
    (hB : 0 ≤ B) (h : N ^ 2 ≤ (B * Vol) ^ 2) : N ≤ B * Vol := by
  have hBV : 0 ≤ B * Vol := mul_nonneg hB hVol
  nlinarith [h, hBV, sq_nonneg (N - B * Vol)]

/-- **The Cheeger sweep: a level-set cut realizing the Rayleigh bound.**

For a `d`-regular graph and a test vector `y` with `‖y‖² > 0`, suppose `g = y²`
lives on a strictly-monotone nonnegative grid `t` (`t 0 = 0`, `g v = t (idx v)`,
`idx v ≤ m`).  Let `B ≥ 0` with `B² · ‖y‖² = d·DirichletEnergy(y)` (the Cheeger
constant `B = √(d·Dir/‖y‖²)`).  Then some level-set cut `S = levelCut g t_k` is
*proper* (`0 < |S|`) with edge-expansion ratio at most `B`:

  `cutEdgeCount(S) / |S| ≤ B`.

This is the full converse-Cheeger sweep, assembled from `cheeger_sweep_averaged`
(the Cauchy–Schwarz averaged bound), `levelSet_volume_eq_normSq` (the volume = ‖y‖²
identity), `le_of_sq_le_sq_mul` (the √ step), and
`exists_ratio_le_of_sum_le_mul_sum` (threshold selection).  For the `μ₂`-eigenvector,
`Dir = 2(d − μ₂)` and the resulting cut gives `h ≤ B = √(2d(d − μ₂))`, hence
`h² ≤ 2d(d − μ₂)` — the converse Cheeger inequality. -/
theorem exists_levelCut_expansion_le {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {d : ℕ} (hreg : G.IsRegularWithLoops d)
    (y : EuclideanSpace ℝ V) (hy : 0 < ‖y‖ ^ 2)
    (t : ℕ → ℝ) (hmono : StrictMono t) (ht0 : t 0 = 0) (m : ℕ) (idx : V → ℕ)
    (hidx : ∀ v, (y v) ^ 2 = t (idx v)) (hle : ∀ v, idx v ≤ m)
    (B : ℝ) (hB : 0 ≤ B)
    (hBsq : B ^ 2 * ‖y‖ ^ 2 =
      (d : ℝ) * (2 * ((d : ℝ) * ‖y‖ ^ 2 -
        ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫))) :
    ∃ k ∈ Finset.range m, 0 < (levelCut (fun v => (y v) ^ 2) (t k)).card ∧
      (G.cutEdgeCount (levelCut (fun v => (y v) ^ 2) (t k)) : ℝ) /
        ((levelCut (fun v => (y v) ^ 2) (t k)).card : ℝ) ≤ B := by
  set g : V → ℝ := fun v => (y v) ^ 2 with hg
  set Dir : ℝ := 2 * ((d : ℝ) * ‖y‖ ^ 2 -
    ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫) with hDir
  -- The averaged Cauchy–Schwarz bound.
  have havg := cheeger_sweep_averaged hreg y t hmono m idx hidx hle
  rw [← hDir] at havg
  -- Numerator `N` and volume identity.
  set N : ℝ := ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
    (G.cutEdgeCount (levelCut g (t k)) : ℝ) with hN
  have hVol : (∑ k ∈ Finset.range m, (t (k + 1) - t k) *
      ((levelCut g (t k)).card : ℝ)) = ‖y‖ ^ 2 :=
    levelSet_volume_eq_normSq y t hmono ht0 m idx hidx hle
  -- `(2N)² ≤ Dir·4d‖y‖²` ⟹ `N² ≤ (B·‖y‖²)²` (using `B²‖y‖² = d·Dir`).
  have hsq : N ^ 2 ≤ (B * ‖y‖ ^ 2) ^ 2 := by
    have h4 : (2 * N) ^ 2 ≤ Dir * (4 * (d : ℝ) * ‖y‖ ^ 2) := havg
    -- (B·‖y‖²)² = B²·‖y‖²·‖y‖² = d·Dir·‖y‖², and (2N)² = 4N²
    nlinarith [h4, hBsq, hy]
  have hNle : N ≤ B * ‖y‖ ^ 2 :=
    le_of_sq_le_sq_mul (le_of_lt hy) hB hsq
  -- `∑ num ≤ B·∑ den` with `num k = gap·cut`, `den k = gap·|S_k|`.
  have hdensum : (∑ k ∈ Finset.range m, (t (k + 1) - t k) *
      ((levelCut g (t k)).card : ℝ)) = ‖y‖ ^ 2 := hVol
  have hsumbound : (∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        (G.cutEdgeCount (levelCut g (t k)) : ℝ)) ≤
      B * ∑ k ∈ Finset.range m, (t (k + 1) - t k) *
        ((levelCut g (t k)).card : ℝ) := by
    rw [hdensum, ← hN]
    exact hNle
  obtain ⟨k, hk, hdenpos, hratio⟩ :=
    exists_ratio_le_of_sum_le_mul_sum (Finset.range m)
      (fun k => (t (k + 1) - t k) * (G.cutEdgeCount (levelCut g (t k)) : ℝ))
      (fun k => (t (k + 1) - t k) * ((levelCut g (t k)).card : ℝ)) B
      (fun k _ => mul_nonneg (grid_gap_nonneg t hmono k) (by positivity))
      (fun k _ => mul_nonneg (grid_gap_nonneg t hmono k) (by positivity))
      (by rw [hdensum]; exact hy)
      hsumbound
  -- `den k = gap·|S_k| > 0` forces `gap > 0` and `|S_k| > 0`.
  have hgap : 0 < t (k + 1) - t k := by
    by_contra hc
    push Not at hc
    have : (t (k + 1) - t k) * ((levelCut g (t k)).card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith [hdenpos]
  have hcard : 0 < ((levelCut g (t k)).card : ℝ) := by
    rcases lt_or_ge 0 ((levelCut g (t k)).card : ℝ) with h | h
    · exact h
    · exfalso
      have hcard0 : ((levelCut g (t k)).card : ℝ) = 0 := le_antisymm h (by positivity)
      rw [hcard0, mul_zero] at hdenpos
      exact lt_irrefl 0 hdenpos
  refine ⟨k, hk, by exact_mod_cast hcard, ?_⟩
  -- from `(gap·cut)/(gap·|S_k|) ≤ B` cancel the gap to get `cut/|S_k| ≤ B`.
  rw [div_le_iff₀ hcard]
  rw [div_le_iff₀ hdenpos] at hratio
  nlinarith [hratio, hgap, hcard, hB]

/-! ### From the chosen cut to the edge expansion `h(G)`

The level-set cut from `exists_levelCut_expansion_le` may have `2|S| > n` (more than
half the vertices); since `h(G)` is the minimum over *admissible* cuts (`2|S| ≤ n`),
we pass to the complement `Sᶜ`, which has the *same* crossing-edge count
(`cutEdgeCount_compl`) and is admissible.  This gives a cut realizing the
edge-expansion bound `h(G) ≤ B` from the sweep. -/

/-- The complement cut has the same crossing-edge count: `cutEdgeCount Xᶜ =
cutEdgeCount X` (the cut predicate is invariant under complementing `X`). -/
theorem cutEdgeCount_compl {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (X : Finset V) :
    G.cutEdgeCount Xᶜ = G.cutEdgeCount X := by
  unfold cutEdgeCount
  congr 1
  apply Multiset.filter_congr
  intro p _
  simp only [Finset.mem_compl]
  tauto

/-- The final scalar conversion: for `0 < d`, `h² ≤ 4d·(2d − μ)` is exactly the
converse Cheeger bound `μ ≤ cheegerLam (2d) h`.  (Algebraic restatement of
`secondSignedEigenvalue_le_cheegerLam_iff` at degree `2d`.) -/
theorem secondEigenvalue_le_cheegerLam_of_sq {d : ℕ} {h μ : ℝ} (hd : 0 < d)
    (hsq : h ^ 2 ≤ 4 * (d : ℝ) * ((2 * d : ℝ) - μ)) :
    μ ≤ cheegerLam (2 * d) h := by
  rw [secondSignedEigenvalue_le_cheegerLam_iff (2 * d) h μ]
  push_cast
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hsq, hd']

/-- The converse Cheeger scalar at the **self-loop degree convention**: for `0 < d`,
the sweep output `h² ≤ 4d·(2d − μ)` (degree `2d`) gives `μ ≤ cheegerLam d h`
(`= 2d − h²/(4d)`), the exact `hμ` target of
`cheegerSpectralOutput_of_irreducible_secondEigenvalue`.  (Note `cheegerLam d h`
already encodes the doubled degree `2d`.) -/
theorem secondEigenvalue_le_cheegerLam_of_sq' {d : ℕ} {h μ : ℝ} (hd : 0 < d)
    (hsq : h ^ 2 ≤ 4 * (d : ℝ) * ((2 * d : ℝ) - μ)) :
    μ ≤ cheegerLam d h := by
  rw [secondSignedEigenvalue_le_cheegerLam_iff d h μ]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hsq, hd']

/-- **An admissible proper cut bounds the edge expansion.**  If `S` is nonempty and
admissible (`2|S| ≤ n`) with edge-expansion ratio `cutEdgeCount(S)/|S| ≤ B`, then
`h(G) ≤ B` (the edge expansion is the minimum over admissible cuts, so it is `≤` any
admissible cut's ratio). -/
theorem edgeExpansion_le_of_admissible_cut {V S : Type*} [DecidableEq V] [Fintype V]
    (G : ConstraintGraph V S) (cut : Finset V) (hne : cut.Nonempty)
    (hadm : 2 * cut.card ≤ Fintype.card V) (B : ℝ)
    (hratio : (G.cutEdgeCount cut : ℝ) / cut.card ≤ B) :
    G.edgeExpansion ≤ B := by
  rw [edgeExpansion]
  have hmem : cut ∈ (Finset.univ : Finset (Finset V)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadm⟩
  have hcuts_ne : ((Finset.univ : Finset (Finset V)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card V)).Nonempty := ⟨cut, hmem⟩
  rw [dite_eq_left hcuts_ne]
  exact le_trans (Finset.inf'_le _ hmem) hratio

/-! ### The conditional eigenvector sweep

Assembling the full sweep at an eigenvector `v_i` of a `D`-regular graph: with the
grid data for `g = v_i²` and the side-condition that *some* sweep level-set cut is
admissible and nonempty, the edge expansion is bounded by `√(2D(D − λ_i))`, hence
`h² ≤ 2D(D − λ_i)`.  This is the converse Cheeger bound at the eigenvector,
conditional on two combinatorial inputs: the grid (sorting `v_i²`'s values)
and the admissibility of the chosen level-set cut (the one-sided / median
reduction). -/

/-- **The eigenvector sweep ⟹ `h² ≤ 2D(D − λ_i)`**, conditional on the grid and
admissible sweep cuts.

For a `D`-regular graph (`0 < D`) and the `i`-th eigenvector `y = v_i`, with `g = y²`
living on a strictly-monotone nonnegative grid `t` (`t 0 = 0`, `g v = t (idx v)`,
`idx v ≤ m`), suppose every nonempty level cut `levelCut g (t k)`, `k < m`, is
admissible (`hadm`).  Then `h(G)² ≤ 2D·(D − eigenvalues i)`.

The analytic content (Cauchy–Schwarz, coarea, averaging) is in the sweep above;
the grid hypotheses (`t`, `hmono`, `ht0`, `idx`, `hidx`, `hle`) and `hadm` are the
combinatorial inputs (grid construction and the one-sided admissibility reduction). -/
theorem edgeExpansion_sq_le_of_sweep {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {D : ℕ} (hreg : G.IsRegularWithLoops D) (hD : 0 < D)
    (i : V) (hgap : G.eigenvalues i ≤ (D : ℝ))
    (t : ℕ → ℝ) (hmono : StrictMono t) (ht0 : t 0 = 0) (m : ℕ) (idx : V → ℕ)
    (hidx : ∀ v, ((G.isHermitian_adjCountMatrix.eigenvectorBasis i :
        EuclideanSpace ℝ V) v) ^ 2 = t (idx v))
    (hle : ∀ v, idx v ≤ m)
    (hadm : ∀ k ∈ Finset.range m,
      0 < (levelCut (fun v => ((G.isHermitian_adjCountMatrix.eigenvectorBasis i :
            EuclideanSpace ℝ V) v) ^ 2) (t k)).card →
        2 * (levelCut (fun v => ((G.isHermitian_adjCountMatrix.eigenvectorBasis i :
            EuclideanSpace ℝ V) v) ^ 2) (t k)).card ≤ Fintype.card V) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by
  set y : EuclideanSpace ℝ V := G.isHermitian_adjCountMatrix.eigenvectorBasis i
    with hy_def
  have hynorm : ‖y‖ ^ 2 = 1 := normSq_eigenvectorBasis G i
  have hyray : ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫ = G.eigenvalues i :=
    quadForm_eigenvectorBasis G i
  -- The Dirichlet energy `Dir = 2(D − λ_i) ≥ 0`.
  set Dir : ℝ := 2 * ((D : ℝ) * ‖y‖ ^ 2 -
    ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫) with hDir
  have hDir_val : Dir = 2 * ((D : ℝ) - G.eigenvalues i) := by
    rw [hDir, hynorm, hyray]; ring
  have hDir_nonneg : 0 ≤ Dir := by rw [hDir_val]; nlinarith [hgap]
  -- The Cheeger constant `B = √(D·Dir)`, with `B² · ‖y‖² = D·Dir`.
  set B : ℝ := Real.sqrt ((D : ℝ) * Dir) with hB_def
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hBsq : B ^ 2 * ‖y‖ ^ 2 = (D : ℝ) * Dir := by
    rw [hB_def, Real.sq_sqrt (by positivity), hynorm, mul_one]
  have hypos : 0 < ‖y‖ ^ 2 := by rw [hynorm]; norm_num
  -- the level-set sweep `exists_levelCut_expansion_le` gives a level cut `S_k` with `cut/|S_k| ≤ B`
  obtain ⟨k, hk, hcardpos, hratio⟩ :=
    exists_levelCut_expansion_le hreg y hypos t hmono ht0 m idx hidx hle B hB_nonneg
      (by rw [hBsq])
  -- The chosen level-set cut is admissible (hypothesis) and nonempty.
  have hadm_k := hadm k hk hcardpos
  have hne_k : (levelCut (fun v => (y v) ^ 2) (t k)).Nonempty :=
    Finset.card_pos.mp hcardpos
  -- `h(G) ≤ B`.
  have hexp_le : G.edgeExpansion ≤ B :=
    edgeExpansion_le_of_admissible_cut G _ hne_k hadm_k B hratio
  -- `h² ≤ B² = D·Dir = 2D(D − λ_i)`.
  have hexp_nonneg : 0 ≤ G.edgeExpansion := edgeExpansion_nonneg G
  have hBsq' : B ^ 2 = (D : ℝ) * Dir := by
    rw [hB_def, Real.sq_sqrt (by positivity)]
  calc G.edgeExpansion ^ 2 ≤ B ^ 2 := by nlinarith [hexp_le, hexp_nonneg, hB_nonneg]
    _ = (D : ℝ) * Dir := hBsq'
    _ = 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by rw [hDir_val]; ring

/-- **The general-vector sweep: `h² ≤ 2D·gap` from a Rayleigh bound.**

For a `D`-regular graph (`0 < D`) and *any* test vector `y` with `‖y‖² > 0`, with
`g = y²` living on a strictly-monotone nonnegative grid `t` (`t 0 = 0`), suppose
* every nonempty level cut of `y²` is admissible (`hadm`), and
* the (half) Dirichlet energy is bounded by `gap·‖y‖²`:
  `D‖y‖² − ⟪y, A y⟫ ≤ gap·‖y‖²`  (`hray`).

Then `h(G)² ≤ 2D·gap`.

This is the step the one-sided/median reduction applies: for the truncated vector
`y = (v_i − τ)₊`, the truncation Rayleigh bound `hray` with `gap = D − λ_i` yields
`h² ≤ 2D(D − λ_i)`, the converse Cheeger inequality, *without* requiring `y` to be
an eigenvector. -/
theorem edgeExpansion_sq_le_of_general_sweep {V S : Type*} [DecidableEq V] [Fintype V]
    {G : ConstraintGraph V S} {D : ℕ} (hreg : G.IsRegularWithLoops D) (hD : 0 < D)
    (y : EuclideanSpace ℝ V) (hy : 0 < ‖y‖ ^ 2) (gap : ℝ) (hgap : 0 ≤ gap)
    (t : ℕ → ℝ) (hmono : StrictMono t) (ht0 : t 0 = 0) (m : ℕ) (idx : V → ℕ)
    (hidx : ∀ v, (y v) ^ 2 = t (idx v)) (hle : ∀ v, idx v ≤ m)
    (hadm : ∀ k ∈ Finset.range m,
      0 < (levelCut (fun v => (y v) ^ 2) (t k)).card →
        2 * (levelCut (fun v => (y v) ^ 2) (t k)).card ≤ Fintype.card V)
    (hray : (D : ℝ) * ‖y‖ ^ 2 -
        ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫ ≤ gap * ‖y‖ ^ 2) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * gap := by
  have _ : 0 ≤ gap := hgap
  -- The (half) Dirichlet energy `Dir/2 = D‖y‖² − ⟪y,Ay⟫ ≥ 0`.
  set Dir : ℝ := 2 * ((D : ℝ) * ‖y‖ ^ 2 -
    ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫) with hDir
  have hDir_nonneg : 0 ≤ Dir := by
    rw [hDir]
    have hle' := quadForm_adjCountMatrix_le_degree hreg y
    nlinarith [hle']
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  -- The Cheeger constant `B = √(D·Dir/‖y‖²)`, with `B² · ‖y‖² = D·Dir`.
  set B : ℝ := Real.sqrt ((D : ℝ) * Dir / ‖y‖ ^ 2) with hB_def
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq' : B ^ 2 = (D : ℝ) * Dir / ‖y‖ ^ 2 := by
    rw [hB_def, Real.sq_sqrt (by positivity)]
  have hBsq : B ^ 2 * ‖y‖ ^ 2 = (D : ℝ) * Dir := by
    rw [hBsq', div_mul_cancel₀]; exact ne_of_gt hy
  -- the level-set sweep `exists_levelCut_expansion_le` (general `y`) gives a level cut `S_k` with `cut/|S_k| ≤ B`
  obtain ⟨k, hk, hcardpos, hratio⟩ :=
    exists_levelCut_expansion_le hreg y hy t hmono ht0 m idx hidx hle B hB_nonneg hBsq
  -- The chosen level-set cut is admissible (hypothesis) and nonempty.
  have hadm_k := hadm k hk hcardpos
  have hne_k : (levelCut (fun v => (y v) ^ 2) (t k)).Nonempty :=
    Finset.card_pos.mp hcardpos
  -- `h(G) ≤ B`.
  have hexp_le : G.edgeExpansion ≤ B :=
    edgeExpansion_le_of_admissible_cut G _ hne_k hadm_k B hratio
  -- `h² ≤ B² = D·Dir/‖y‖² ≤ D·2·gap·‖y‖²/‖y‖² = 2D·gap`.
  have hexp_nonneg : 0 ≤ G.edgeExpansion := edgeExpansion_nonneg G
  have hexp_sq : G.edgeExpansion ^ 2 ≤ B ^ 2 := by
    nlinarith [hexp_le, hexp_nonneg, hB_nonneg]
  -- `Dir = 2(D‖y‖²−⟪⟫) ≤ 2·gap·‖y‖²` from `hray`.
  have hDir_le : Dir ≤ 2 * gap * ‖y‖ ^ 2 := by rw [hDir]; nlinarith [hray]
  -- `B² = D·Dir/‖y‖² ≤ D·2·gap·‖y‖²/‖y‖² = 2D·gap`.
  have hBfinal : B ^ 2 ≤ 2 * (D : ℝ) * gap := by
    rw [hBsq']
    rw [div_le_iff₀ hy]
    nlinarith [hDir_le, hDpos]
  linarith [hexp_sq, hBfinal]

end ConstraintGraph
end
end PCP.Dinur
