import Expanders.ZigZag.Construction
import Expanders.ZigZag.Dinur.Supply
import PCP.Dinur.Cheeger.Median
import PCP.Dinur.Spectral.SignFreeSupply

/-!
# Dinur's spectral expander supply from the RVW construction

The size-padded Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the zig-zag graph product, and
new constant-degree expanders") edge-expander family
`Expanders.ZigZag.supplyGraph` is upgraded to an `ExpanderGraphSupply Unit` by
`expander_of_connected_signfree`, using the converse Cheeger inequality and self-loops.
Positive edge expansion implies irreducibility of the self-looped graph through
`irreducible_addSelfLoopsCount_of_edgeExpansion_pos`; the sign-invariant
Perron argument requires no choice of sign for a top eigenvector.

`RVWSpectralResidual D` records the inputs for an arbitrary base graph:
its spectral bound `Hlambda2` and connectivity `Hirr` of every family member.
For an `RVWBaseGraph`, `isIrreducible_Gfam` supplies `Hirr` from base
connectivity and self-loops. The affine-plane instantiation supplies
these inputs and yields the spectral existence theorems (Corollary 2.4 of Dinur, "The PCP
theorem by gap amplification", J. ACM 2007) without
base-graph hypotheses; constraint relabelling transfers them to any alphabet `S`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {D : ℕ}

/-! ## The self-loop count and degrees of the size-padded family

The size-padded family graph `supplyGraph hD H n` is `uniformDeg D`-regular, with
`uniformDeg D` even (`uniformDeg_even`).  Dinur's self-loop step adds `c` loops to
double the degree; with the `adjCount` self-loop double-count convention,
`addSelfLoopsCount G c` is `(uniformDeg D + 2c)`-regular, and `expander_of_connected`
targets degree `2·uniformDeg D` with `2c = uniformDeg D`.  Since `uniformDeg D` is
even, `c := uniformDeg D / 2` satisfies `2 * c = uniformDeg D`. -/

/-- The Dinur self-loop count for the size-padded family: `uniformDeg D / 2`. -/
def spectralLoopCount (D : ℕ) : ℕ := uniformDeg D / 2

/-- `2 · (uniformDeg D / 2) = uniformDeg D`, since `uniformDeg D` is even. -/
theorem two_mul_spectralLoopCount (D : ℕ) :
    2 * spectralLoopCount D = uniformDeg D := by
  unfold spectralLoopCount
  have := uniformDeg_even D
  omega

/-! ## Base-graph inputs for the spectral supply

The spectral upgrade derives self-loop irreducibility from positive edge
expansion. Its inputs are therefore the same base-graph data used by the
edge-expander supply. -/

/-- Inputs for the RVW spectral supply: a degree-`D` graph on `Fin (D⁴)` with
`lambda2 ≤ 1/5`, and connectivity of each `Gfam` member.

Per-member connectivity follows from a connected base graph with self-loops via
`isIrreducible_Gfam`. It is a field here so that other base graphs can be used;
no Perron-sign hypothesis or separate self-loop connectivity input is needed. -/
structure RVWSpectralResidual (D : ℕ) where
  /-- The RVW base graph (degree `D`, on `Fin (D⁴)`). -/
  Hgraph : RotationGraph (Fin ((D * D) * (D * D))) D
  /-- The base graph's spectral bound. -/
  Hlambda2 : lambda2 Hgraph ≤ 1 / 5
  /-- Per-member connectivity of the RVW family (for an `RVWBaseGraph` it follows from
  `isIrreducible_Gfam`). -/
  Hirr : ∀ t, (toConstraintGraph (Gfam Hgraph t)).adjCountMatrix.IsIrreducible

/-- **An `RVWSpectralResidual` from an `RVWBaseGraph`** (`D ≥ 2`).  The base graph comes
with its spectral bound (`lambda2_le`), connectivity (`isIrreducible`), and
self-loops (`hasSelfLoops`); the per-member family connectivity `Hirr` follows from
`isIrreducible_Gfam` (a connected base with self-loops makes every `Gfam` member connected).

So an explicit `RVWBaseGraph` (e.g. the affine-plane base graph) yields an
`RVWSpectralResidual` with no further hypotheses. -/
noncomputable def rvwSpectralResidual_of_rvwBaseGraph {D : ℕ} (hD : 2 ≤ D)
    (B : RVWBaseGraph D) : RVWSpectralResidual D where
  Hgraph := B.graph
  Hlambda2 := B.lambda2_le
  Hirr t := isIrreducible_Gfam (by omega) B.graph B.isIrreducible B.hasSelfLoops t

namespace RVWSpectralResidual

variable (R : RVWSpectralResidual D) (hD : 2 ≤ D)

/-- The uniform spectral second-eigenvalue bound: `cheegerLam (uniformDeg D) (uniformExp D)`. -/
noncomputable def specLam (D : ℕ) : ℝ := cheegerLam (uniformDeg D) (uniformExp D)

/-- The uniform spectral degree: `2 · uniformDeg D` (the self-loop-doubled degree). -/
def specDeg (D : ℕ) : ℕ := 2 * uniformDeg D

theorem specDeg_pos (hD : 2 ≤ D) : 0 < specDeg D := by
  unfold specDeg; have := uniformDeg_pos hD; omega

/-- `uniformExp D = (D²)·(3/5) ≤ 2·uniformDeg D`.  `uniformExp` is `< D²` while
`2·uniformDeg D = 2·D⁴·(2D²) ≥ D²` for `D ≥ 2`, so the bound is generous; we prove it
via `(D²)·(3/5) ≤ D² ≤ uniformDeg D ≤ 2·uniformDeg D`. -/
theorem uniformExp_le_two_uniformDeg (hD : 2 ≤ D) :
    uniformExp D ≤ (2 * uniformDeg D : ℝ) := by
  unfold uniformExp uniformDeg
  -- Nat chain: `D² ≤ uniformDeg D ≤ 2·uniformDeg D`, then cast and dominate the (3/5) factor.
  have hle : (D * D : ℕ) ≤ 2 * (((D * D) * (D * D)) * (2 * (D * D))) := by
    calc (D * D : ℕ) ≤ (D * D) * ((D * D) * (2 * (D * D))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = ((D * D) * (D * D)) * (2 * (D * D)) := by ring
      _ ≤ 2 * (((D * D) * (D * D)) * (2 * (D * D))) := by omega
  have hleR : ((D * D : ℕ) : ℝ) ≤ ((2 * (((D * D) * (D * D)) * (2 * (D * D))) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hnn : (0 : ℝ) ≤ ((D * D : ℕ) : ℝ) := by positivity
  push_cast at hleR ⊢
  nlinarith [hleR, hnn]

theorem specLam_pos (hD : 2 ≤ D) : 0 < specLam D := by
  unfold specLam
  exact cheegerLam_pos (uniformDeg_pos hD) (uniformExp_pos hD)
    (uniformExp_le_two_uniformDeg hD)

theorem specLam_lt (hD : 2 ≤ D) : specLam D < (specDeg D : ℝ) := by
  unfold specLam specDeg
  have := cheegerLam_lt (uniformDeg_pos hD) (uniformExp_pos hD)
  have hcast : ((2 * uniformDeg D : ℕ) : ℝ) = (2 * uniformDeg D : ℝ) := by push_cast; ring
  rw [hcast]; exact this

/-- **The spectral `Expander` at vertex count `n ≥ 2`, from converse Cheeger.**  Feeds the
size-padded edge-expander family graph `supplyGraph hD Hgraph n`
(`uniformDeg D`-regular, edge expansion `≥ uniformExp D > 0`) through
`expander_of_connected_signfree`, with the self-loop count
`spectralLoopCount D = uniformDeg D / 2` (so `2c = uniformDeg D`).  Irreducibility is
derived from the positive edge expansion, and no Perron sign hypothesis is needed.

The result is a spectral `Expander (Fin n) Unit (2·uniformDeg D)
(cheegerLam (uniformDeg D) (uniformExp D))`. -/
noncomputable def expanderAt (n : ℕ) (hn : 2 ≤ n) :
    Expander (Fin n) Unit (specDeg D) (specLam D) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (supplyGraph hD R.Hgraph n).IsRegularWithLoops (uniformDeg D) :=
    supplyGraph_regular hD R.Hgraph n
  have hd2 : 2 * spectralLoopCount D = uniformDeg D := two_mul_spectralLoopCount D
  have hd : 0 < uniformDeg D := uniformDeg_pos hD
  have hV2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hh : 0 < uniformExp D := uniformExp_pos hD
  have hexp : uniformExp D ≤ (supplyGraph hD R.Hgraph n).edgeExpansion :=
    supplyGraph_expansion_ge hD R.Hgraph R.Hlambda2 R.Hirr n hn
  have E := expander_of_connected_signfree (S := Unit) n hreg hd2 hd hV2 hh hexp
  -- `specDeg D` and `specLam D` unfold to `2 * uniformDeg D` and `cheegerLam …`
  exact E

/-- **The signed spectral-gap witness at vertex count `n ≥ 2`.**  This is the
same sign-free Cheeger/self-loop construction as `expanderAt`, but it preserves
the top-index and all-ones-aligned eigenvector data that graph powering needs,
instead of erasing it into the `Expander` fields. -/
noncomputable def signedWitnessAt (n : ℕ) (hn : 2 ≤ n) :
    SignedSpectralGapWitness
      (addSelfLoopsCount (supplyGraph hD R.Hgraph n) (spectralLoopCount D))
      (specDeg D) (specLam D) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (supplyGraph hD R.Hgraph n).IsRegularWithLoops (uniformDeg D) :=
    supplyGraph_regular hD R.Hgraph n
  have hd2 : 2 * spectralLoopCount D = uniformDeg D := two_mul_spectralLoopCount D
  have hd : 0 < uniformDeg D := uniformDeg_pos hD
  have hV2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hh : 0 < uniformExp D := uniformExp_pos hD
  have hexp : uniformExp D ≤ (supplyGraph hD R.Hgraph n).edgeExpansion :=
    supplyGraph_expansion_ge hD R.Hgraph R.Hlambda2 R.Hirr n hn
  exact signedSpectralGapWitness_of_connected_signfree (S := Unit) n hreg hd2 hd hV2 hh hexp

/-- **The spectral expander supply from an `RVWSpectralResidual`.**  Assembles
the per-`n` `expanderAt` into a Dinur `ExpanderGraphSupply Unit` at the uniform spectral
degree `specDeg D = 2·uniformDeg D` and eigenvalue bound `specLam D = cheegerLam …`.

The spectral content lives inside `expanderAt` (the converse-Cheeger output);
the numeric `0 < lam < d` is `specLam_pos` / `specLam_lt`. -/
noncomputable def toSpectralSupply : ExpanderGraphSupply Unit where
  d := specDeg D
  lam := specLam D
  d_pos := specDeg_pos hD
  lam_pos := specLam_pos hD
  lam_lt_d := specLam_lt hD
  expander := fun n hn => R.expanderAt hD n hn

end RVWSpectralResidual

/-! ## Assembly into the Dinur namespace -/

/-- **The spectral expander supply from base-graph data.**  Given `RVWSpectralResidual D`
(the RVW base graph, spectral gap, and per-member connectivity — no Perron sign and no
self-loop irreducibility hypothesis), there is an `ExpanderGraphSupply Unit`. -/
noncomputable def spectralSupplyOfResidual (R : RVWSpectralResidual D) (hD : 2 ≤ D) :
    ExpanderGraphSupply Unit :=
  R.toSpectralSupply hD

/-! ## Relabelling the constraint alphabet `Unit ⟶ S` (spectral data preserved)

The relabelling `relabelConstraints` (`Expanders.ZigZag.Dinur.Supply`) keeps
`underlyingMultiset` (hence `adjCount`, `adjCountMatrix`, `eigenvalues`, `lambda2`,
`edgeCountBetween`) unchanged; only the constraint labels are replaced by `∅`.  So a
*spectral* expander on `Unit` relabels to one on any alphabet `S`, preserving the spectral
fields (`lambda2_le`, `mixing`), not just regularity / edge expansion. -/

section Relabel

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*}

omit [Fintype V] in
/-- `relabelConstraints` preserves the adjacency matrix (it preserves `adjCount`). -/
@[simp] theorem adjCountMatrix_relabelConstraints (G : ConstraintGraph V Unit) :
    (relabelConstraints (S := S) G).adjCountMatrix = G.adjCountMatrix := by
  ext i j
  simp only [adjCountMatrix, Matrix.of_apply]
  rw [adjCount_relabelConstraints]

/-- **Generic eigenvalue congruence under matrix equality.**  If two constraint graphs
have the *same* adjacency matrix, their `eigenvalues` agree.  Proved by generalizing the
`IsHermitian` proofs and substituting the matrix equality. -/
theorem eigenvalues_congr_of_adjCountMatrix_eq {S₁ S₂ : Type*} {W : Type*} [Fintype W]
    [DecidableEq W] (G₁ : ConstraintGraph W S₁) (G₂ : ConstraintGraph W S₂)
    (h : G₁.adjCountMatrix = G₂.adjCountMatrix) : G₁.eigenvalues = G₂.eigenvalues := by
  -- `eigenvalues` of a Hermitian matrix is determined by the matrix value alone (the
  -- Hermitian proof is irrelevant); a general congruence over an abstract matrix `M`
  -- with the equality `h` transported in.
  have key : ∀ (M₁ M₂ : Matrix W W ℝ) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian),
      M₁ = M₂ → hM₁.eigenvalues = hM₂.eigenvalues := by
    rintro M₁ M₂ hM₁ hM₂ rfl
    -- `IsHermitian` is a `Prop`: the two witnesses are equal by proof irrelevance.
    rw [proof_irrel hM₁ hM₂]
  exact key _ _ G₁.isHermitian_adjCountMatrix G₂.isHermitian_adjCountMatrix h

/-- `relabelConstraints` preserves the eigenvalues. -/
@[simp] theorem eigenvalues_relabelConstraints (G : ConstraintGraph V Unit) :
    (relabelConstraints (S := S) G).eigenvalues = G.eigenvalues :=
  eigenvalues_congr_of_adjCountMatrix_eq _ _ (adjCountMatrix_relabelConstraints G)

/-- **Generic `lambda2` congruence under matrix equality.**  `lambda2` is a function of
`eigenvalues` (and the eigenvalue argmax), all determined by the adjacency matrix; equal
matrices give equal `lambda2`.  Proved by generalizing over the matrix and its `IsHermitian`
proof and substituting the equality. -/
theorem lambda2_congr_of_adjCountMatrix_eq {S₁ S₂ : Type*} {W : Type*} [Fintype W]
    [DecidableEq W] (G₁ : ConstraintGraph W S₁) (G₂ : ConstraintGraph W S₂)
    (h : G₁.adjCountMatrix = G₂.adjCountMatrix) : G₁.lambda2 = G₂.lambda2 := by
  -- `lambda2 G` is a function of `G.eigenvalues`, which itself is a function of the matrix.
  -- Generalize the matrix + Hermitian proof and substitute equality.
  have key : ∀ (M₁ M₂ : Matrix W W ℝ) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian),
      M₁ = M₂ →
      (if hne : (Finset.univ : Finset W).Nonempty then
        if h2 : (Finset.univ.erase
            (((Finset.univ : Finset W).exists_max_image hM₁.eigenvalues hne).choose)).Nonempty then
          (Finset.univ.erase
              (((Finset.univ : Finset W).exists_max_image hM₁.eigenvalues hne).choose)).sup'
            h2 (fun i => |hM₁.eigenvalues i|)
        else 0 else 0)
      = (if hne : (Finset.univ : Finset W).Nonempty then
        if h2 : (Finset.univ.erase
            (((Finset.univ : Finset W).exists_max_image hM₂.eigenvalues hne).choose)).Nonempty then
          (Finset.univ.erase
              (((Finset.univ : Finset W).exists_max_image hM₂.eigenvalues hne).choose)).sup'
            h2 (fun i => |hM₂.eigenvalues i|)
        else 0 else 0) := by
    rintro M₁ M₂ hM₁ hM₂ rfl
    -- the entire `if`-expression is a function of the Hermitian witness, equated by
    -- proof irrelevance.
    rw [proof_irrel hM₁ hM₂]
  exact key _ _ G₁.isHermitian_adjCountMatrix G₂.isHermitian_adjCountMatrix h

/-- `relabelConstraints` preserves Dinur's `lambda2`. -/
@[simp] theorem lambda2_relabelConstraints (G : ConstraintGraph V Unit) :
    (relabelConstraints (S := S) G).lambda2 = G.lambda2 :=
  lambda2_congr_of_adjCountMatrix_eq _ _ (adjCountMatrix_relabelConstraints G)

omit [Fintype V] in
/-- `relabelConstraints` preserves the directed edge count `edgeCountBetween`. -/
@[simp] theorem edgeCountBetween_relabelConstraints (G : ConstraintGraph V Unit)
    (X Y : Finset V) :
    (relabelConstraints (S := S) G).edgeCountBetween X Y = G.edgeCountBetween X Y := by
  unfold ConstraintGraph.edgeCountBetween
  rw [underlyingMultiset_relabelConstraints]

/-- The `ExpanderMixing` property transfers along `relabelConstraints` (the symmetrised
edge count and `Fintype.card V` are preserved). -/
theorem expanderMixing_relabelConstraints {G : ConstraintGraph V Unit} {d : ℕ} {lam : ℝ}
    (h : ExpanderMixing G d lam) : ExpanderMixing (relabelConstraints (S := S) G) d lam where
  mixing X Y := by
    simp only [edgeCountBetween_relabelConstraints]
    exact h.mixing X Y

/-- **Relabel a spectral `Expander`** from alphabet `Unit` to any `S`: the constraint
labels become `∅`, all spectral data (`lambda2`, `mixing`) and regularity are preserved. -/
def expanderRelabel {d : ℕ} {lam : ℝ} (E : Expander V Unit d lam) :
    Expander V S d lam where
  graph := relabelConstraints E.graph
  regular := isRegularWithLoops_relabelConstraints E.regular
  lambda2_le := by rw [lambda2_relabelConstraints]; exact E.lambda2_le
  mixing := expanderMixing_relabelConstraints E.mixing

/-- **Relabel an `ExpanderGraphSupply`** from `Unit` to any alphabet `S` — the spectral
analog of `edgeExpanderSupplyRelabel`.  Same degree / eigenvalue bound; only the
constraint labels change. -/
def expanderGraphSupplyRelabel (E : ExpanderGraphSupply Unit) : ExpanderGraphSupply S where
  d := E.d
  lam := E.lam
  d_pos := E.d_pos
  lam_pos := E.lam_pos
  lam_lt_d := E.lam_lt_d
  expander := fun n hn => expanderRelabel (E.expander n hn)

end Relabel

end Expanders.ZigZag

namespace Expanders.ZigZag
section
open PCP.Dinur.ConstraintGraph

/-- **Dinur Corollary 2.4 (spectral supply), from the RVW spectral construction.**

Given an `RVWSpectralResidual D` (the base graph, its spectral bound
`Hlambda2`, and per-member connectivity `Hirr`) with `D ≥ 2`, there is a spectral
`ExpanderGraphSupply S` for any alphabet `S`, via `expanderGraphSupplyRelabel`.

The spectral upgrade is `expander_of_connected_signfree` (the converse Cheeger inequality +
self-loop step), with no Perron sign and no self-loop connectivity hypothesis: the sign is
handled by `expander_of_irreducible`, the connectivity by
`irreducible_addSelfLoopsCount_of_edgeExpansion_pos` from positive edge expansion. -/
noncomputable def _root_.PCP.Dinur.ConstraintGraph.expanderGraphSupply_of_rvwSpectralResidual {D : ℕ}
    (R : ZigZag.RVWSpectralResidual D) (hD : 2 ≤ D) (S : Type*) :
    ExpanderGraphSupply S :=
  ZigZag.expanderGraphSupplyRelabel (ZigZag.spectralSupplyOfResidual R hD)

/-- **Dinur Corollary 2.4 (spectral family), from the RVW spectral construction.**
The constant-degree spectral expander *family* over any alphabet `S`, from an
`RVWSpectralResidual` with `D ≥ 2`, with no Perron-sign or further connectivity hypothesis. -/
noncomputable def _root_.PCP.Dinur.ConstraintGraph.expanderFamily_of_rvwSpectralResidual {D : ℕ}
    (R : ZigZag.RVWSpectralResidual D) (hD : 2 ≤ D) (S : Type*) :
    ExpanderFamily.{_, 0} S :=
  (expanderGraphSupply_of_rvwSpectralResidual R hD S).toFamily

end
end Expanders.ZigZag

/-! ## The unconditional spectral expander family from the affine plane

Composing the affine-plane `RVWBaseGraph` (over a large field, cloud `λ₂ ≤ 1/50`, so the
squared iterate `sq (apc C 6)` has `λ₂ ≤ 1/5`; connected with self-loops) with the spectral
upgrade above gives an **unconditional** spectral `ExpanderFamily`: no `RVWSpectralResidual`
hypothesis, no Perron sign, no connectivity hypothesis. -/

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

/-- **An `RVWSpectralResidual` from a large finite field** (`2500 ≤ |F|`), via the
affine-plane base graph.  The affine-plane cloud has `λ₂ ≤ 1/√|F| ≤ 1/50`, is irreducible
and non-bipartite, so `rvwBaseConcrete` builds an `RVWBaseGraph (Dvalc |F|)`, which
`rvwSpectralResidual_of_rvwBaseGraph` turns into an `RVWSpectralResidual`. -/
noncomputable def rvwSpectralResidual_of_field (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hcard : 2500 ≤ Fintype.card F) :
    RVWSpectralResidual (Dvalc (Fintype.card F)) := by
  haveI : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  have hqpos : 0 < Fintype.card F := by omega
  -- spectral bound of the affine cloud: `lambda2 ≤ 1/√|F| ≤ 1/50`.
  have hlam : lambda2 (affineCloud F) ≤ 1 / 50 := by
    have hre : lambda2 (affineCloud F) = lambda2 (affinePlane (F := F)) :=
      lambda2_reindex (apCloudEquiv F) (affinePlane (F := F))
    have h1 : lambda2 (affinePlane (F := F)) ≤ 1 / Real.sqrt (Fintype.card F) :=
      lambda2_affinePlane_le (F := F) hqpos
    have h50 : (50 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      have : Real.sqrt 2500 ≤ Real.sqrt (Fintype.card F) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hcard)
      rwa [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have h2 : 1 / Real.sqrt (Fintype.card F) ≤ 1 / 50 :=
      one_div_le_one_div_of_le (by norm_num) h50
    rw [hre]; linarith
  have hirr : (toConstraintGraph (affineCloud F)).adjCountMatrix.IsIrreducible :=
    isIrreducible_reindex (apCloudEquiv F) (affinePlane (F := F)) affinePlane_isIrreducible
  have hsqcp : SqConnPreserved (affineCloud F) :=
    sqConnPreserved_reindex (apCloudEquiv F) (affinePlane (F := F)) affinePlane_sqConnPreserved
  -- `2 ≤ Dvalc |F|`.
  have hD : 2 ≤ Dvalc (Fintype.card F) := by
    have hqq : 2 ≤ Fintype.card F * Fintype.card F :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hqpos)
    exact le_trans hqq (Nat.le_mul_of_pos_left _ (by positivity))
  exact rvwSpectralResidual_of_rvwBaseGraph hD
    (rvwBaseConcrete hqpos (affineCloud F) hlam (by norm_num) (le_refl _) hsqcp hirr)

end Expanders.ZigZag

namespace Expanders.ZigZag
section
open PCP.Dinur.ConstraintGraph

/-- **The unconditional Dinur spectral expander supply** (field `ZMod 2503`).

There is a spectral `ExpanderGraphSupply S` for any alphabet `S`, with no hypothesis: the
affine-plane base graph over `ZMod 2503` (size `2503 ≥ 2500`) supplies the spectral bound,
its connectivity and non-bipartiteness are `affinePlane_isIrreducible` /
`affinePlane_sqConnPreserved`, and the spectral upgrade `edge-expander ⟶ Expander` needs
no Perron-sign and no self-loop connectivity hypothesis. -/
noncomputable def _root_.PCP.Dinur.ConstraintGraph.spectralExpanderGraphSupply (S : Type*) : ExpanderGraphSupply S :=
  expanderGraphSupply_of_rvwSpectralResidual
    (ZigZag.rvwSpectralResidual_of_field (ZMod 2503)
      (by have : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503; omega))
    (by
      have hc : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503
      have hqpos : 0 < Fintype.card (ZMod 2503) := by omega
      have hqq : 2 ≤ Fintype.card (ZMod 2503) * Fintype.card (ZMod 2503) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hqpos)
      exact le_trans hqq (Nat.le_mul_of_pos_left _ (by positivity)))
    S

/-- **The unconditional Dinur spectral expander family** (field `ZMod 2503`): a
constant-degree spectral `ExpanderFamily S` for any alphabet `S`, with no hypothesis. -/
noncomputable def _root_.PCP.Dinur.ConstraintGraph.spectralExpanderFamily (S : Type*) : ExpanderFamily.{_, 0} S :=
  (spectralExpanderGraphSupply S).toFamily

/-- **Unconditional existence of the Dinur spectral expander family** over any alphabet `S`. -/
theorem _root_.PCP.Dinur.ConstraintGraph.nonempty_spectralExpanderFamily (S : Type*) :
    Nonempty (ExpanderFamily.{_, 0} S) :=
  ⟨spectralExpanderFamily S⟩

/-- **Dinur Corollary 2.4 (spectral supply)**, unconditionally, via the RVW spectral
construction. -/
theorem _root_.PCP.Dinur.ConstraintGraph.exists_expanderGraphSupply (S : Type*) : Nonempty (ExpanderGraphSupply S) :=
  ⟨spectralExpanderGraphSupply S⟩

/-- **Dinur Corollary 2.4**, family form — a constant-degree spectral expander family
exists, unconditionally. -/
theorem _root_.PCP.Dinur.ConstraintGraph.exists_expanderFamily (S : Type*) : Nonempty (ExpanderFamily.{_, 0} S) :=
  nonempty_spectralExpanderFamily S

end
end Expanders.ZigZag
