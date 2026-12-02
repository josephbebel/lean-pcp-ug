import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section18.SigmaReconstruction
import Codes.Hadamard.Basic
import Codes.ReedMuller.Distance
import PCP.MRTwoQuery.Section18
import PCP.MRTwoQuery.TreePath
import Mathlib.LinearAlgebra.Lagrange

/-!
# The satisfaction half of the §18 σ-reconstruction

The tree-SAT consistency argument for the σ-reconstruction field
`SigmaReconstructionDatum.reconstruct_sat` of the §18 composition of Moshkovitz–Raz, "Two
Query PCP with Sub-Constant Error" (Definition 7.5(1) and Proposition 18.4(a):
`sat_{G_out}(a_out, σ_{a_out,j,ι}) = true`).

## Main results

* `ReconstructSatDatum`: the data for one outer-left vertex (the reader's `Sat`, the
  codeword-evaluation table `leafEvalOf`, the Def-7.5 equivalence `sat_iff`, and the
  reconstruction map with its value table `reconstruct_consistent'`), stated with
  `TreeConsistent` from `PCP.MRTwoQuery.TreePath`.
* `ReconstructSatDatum.reconstruct_sat`: the reconstructed σ satisfies `Sat`, as
  `sat_of_treeConsistent ∘ reconstruct'_treeConsistent`, so the `sat` half reduces to (A) the
  Def-7.5 equivalence and (B) the interpolation value table.
* `sigmaReconstructionDatum_ofPerAout`: the fields
  `SigmaReconstructionDatum.reconstruct/reconstruct_sat` built from a per-`a_out` family and
  two alignments (`hshape`, `hsat`); `sigmaReconstructionDatum_ofPerAout_viaLaw` derives `hsat`
  from `RMRRTreeReaderData.sat_treeSat_iff`, given the leaf-evaluation alignment `halign`.
* `exists_interpolating_poly`, `interpolate_recovers`: the RM-interpolation step (B′), from
  mathlib's `Lagrange.interpolate` (`eval_interpolate_at_node`, `degree_interpolate_le`): a
  univariate polynomial of degree `< depth` taking prescribed values at distinct ancestor
  points, and its uniqueness.
* `treeConsistent_equiv_congr`: tree-consistency is invariant under a bijection of values.
* `reconstructSatDatum_diagonal`: a diagonal example in which (B) holds by construction and
  (A) is a hypothesis.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



open RegularTreeShape

/-! ## `ReconstructSatDatum` (the alignment data) -/

/-- **The σ-reconstruction alignment datum.**

Bundles, for one outer-left vertex `a_out`:
* `S`: the regular tree shape `treeShape … a_out` (the §17 outer tree);
* `Sat`: the abstract reader's `sat a_out · : Decoded → Prop`
  (`ComposableConstraintGraph.sat`);
* `leafEvalOf`: the Def-7.5 codeword-evaluation geometry: each decoded `σ`
  determines, per leaf ξ and depth h, the value `leafEval σ ξ h = Q_ξ(P_{a,ξ}(h))`;
* `sat_iff` (**A**, Def 7.5(1)): the reader's abstract `Sat`
  is tree-consistency of `leafEvalOf`;
* `reconstruct'` (**B**, proof of Proposition 18.4): the RM-interpolation σ map from a node
  assignment;
* `reconstruct_consistent'` (**B**): its value table: the
  reconstructed σ re-reads the node assignment along ancestors. -/
structure ReconstructSatDatum (F Decoded : Type*) where
  S : RegularTreeShape
  Sat : Decoded → Prop
  leafEvalOf : Decoded → S.Leaf → Fin S.depth → F
  sat_iff : ∀ σ : Decoded, Sat σ ↔ TreeConsistent S (leafEvalOf σ)
  reconstruct' : (S.Node → F) → Decoded
  reconstruct_consistent' :
    ∀ (na : S.Node → F) (ξ : S.Leaf) (h : Fin S.depth),
      leafEvalOf (reconstruct' na) ξ h = na (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)

namespace ReconstructSatDatum

variable {F Decoded : Type*}

/-- **(A)** From tree-consistency to the abstract sat (Def 7.5(1), `⟸` of the iff). -/
theorem sat_of_treeConsistent (datum : ReconstructSatDatum F Decoded)
    {σ : Decoded} (hc : TreeConsistent datum.S (datum.leafEvalOf σ)) :
    datum.Sat σ :=
  (datum.sat_iff σ).mpr hc

/-- **(B)** The reconstructed σ is tree-consistent, witnessed by `na` itself
(the reconstruction re-reads `na` along ancestor paths). -/
theorem reconstruct'_treeConsistent (datum : ReconstructSatDatum F Decoded)
    (na : datum.S.Node → F) :
    TreeConsistent datum.S (datum.leafEvalOf (datum.reconstruct' na)) :=
  ⟨na, datum.reconstruct_consistent' na⟩

/-- **The structural decomposition** (Prop 18.4(a)):
`sat_{G_out}(a_out, σ_{a_out,j,ι}) = true`.  Proved by composition
`reconstruct_sat = sat_of_treeConsistent ∘ reconstruct'_treeConsistent`: the
reconstructed σ satisfies the abstract sat.  The `sat` half is exactly (A)+(B). -/
theorem reconstruct_sat (datum : ReconstructSatDatum F Decoded)
    (na : datum.S.Node → F) :
    datum.Sat (datum.reconstruct' na) :=
  datum.sat_of_treeConsistent (datum.reconstruct'_treeConsistent na)

end ReconstructSatDatum

/-! ## The abstract `SigmaReconstructionDatum` from the per-`a_out` family -/

variable {input : Section18CompositionInput} {geom : Section18Geometry input}
variable {tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
  geom.composedDomain.Point}
variable {K V : Type} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]

/-- **The σ-reconstruction datum from a per-`a_out` family.**  Given a per-`a_out`
`ReconstructSatDatum` family
(with `F = V →ₗ[K] K = 𝔽` and `Decoded = outer.SigmaA.Decoded`) together with the two
definitional alignments
* `hshape`: the datum's tree shape is `treeShape … a_out`;
* `hsat`: the datum's abstract `Sat` is the outer reader's `.sat a_out`;
this builds the full abstract `SigmaReconstructionDatum input geom tupleD K V`.

The types `F = V →ₗ[K] K = 𝔽` and `S.Node → F = OuterTreeNodeAssignment` match exactly:
the `na`-cast goes through `hshape ▸ ·`, and `reconstruct_sat` rewrites by `hsat`. -/
def sigmaReconstructionDatum_ofPerAout
    (perAout : (a_out : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      ReconstructSatDatum (V →ₗ[K] K)
        (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)
    (hshape : ∀ a_out, (perAout a_out).S =
      input.outerTree.treeShape (geom.outerTuple input tupleD) a_out)
    (hsat : ∀ a_out (σ : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).SigmaA.Decoded),
      (perAout a_out).Sat σ ↔
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a_out σ) :
    SigmaReconstructionDatum input geom tupleD K V where
  reconstruct := fun a_out na =>
    (perAout a_out).reconstruct' (by rw [hshape a_out]; exact na)
  reconstruct_sat := fun a_out na => by
    rw [← hsat a_out]
    exact (perAout a_out).reconstruct_sat _

/-! ## The `sat` alignment from the Def-7.5(1) reader law

`RMRRTreeReaderData.sat_treeSat_iff` and `RMRRTreeReaderData.leafEvalOf` state the Def-7.5(1)
satisfaction law for the reader, so the alignment `hsat` of
`sigmaReconstructionDatum_ofPerAout` follows from the reader law and the datum's own `sat_iff`.
What remains is the leaf-evaluation alignment `halign`: the two codeword-evaluation tables
have the same tree-consistency. -/

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- **The alignment `hsat` from the reader law.**  Given the per-`a_out` family and the
leaf-eval alignment `halign` (the datum's tree-consistency of its own `leafEvalOf` agrees with
the reader's tree-consistency of `leafEvalOf`), the bare-`sat` alignment follows by the
three-link rewrite `(perAout).sat_iff` → `halign` → `← reader.sat_treeSat_iff`. -/
theorem hsat_of_satTreeSatIff
    (perAout : (a_out : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      ReconstructSatDatum (V →ₗ[K] K)
        (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)
    (halign : ∀ a_out (σ : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).SigmaA.Decoded),
      TreeConsistent (perAout a_out).S ((perAout a_out).leafEvalOf σ) ↔
        TreeConsistent (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out)
          (input.outerTree.leafEvalOf (geom.outerTuple input tupleD) a_out σ)) :
    ∀ a_out (σ : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).SigmaA.Decoded),
      (perAout a_out).Sat σ ↔
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a_out σ := by
  intro a_out σ
  rw [(perAout a_out).sat_iff σ, halign a_out σ,
    ← input.outerTree.sat_treeSat_iff (geom.outerTuple input tupleD) a_out σ]

/-- **The σ-reconstruction datum via the reader law**: `sigmaReconstructionDatum_ofPerAout`
with `hsat` supplied by `hsat_of_satTreeSatIff`, so the `SigmaReconstructionDatum` is built
from the per-`a_out` family, `hshape`, and the leaf-evaluation alignment `halign`. -/
def sigmaReconstructionDatum_ofPerAout_viaLaw
    (perAout : (a_out : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      ReconstructSatDatum (V →ₗ[K] K)
        (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)
    (hshape : ∀ a_out, (perAout a_out).S =
      input.outerTree.treeShape (geom.outerTuple input tupleD) a_out)
    (halign : ∀ a_out (σ : (input.outer.instanceOf
        (geom.outerTuple input tupleD)).SigmaA.Decoded),
      TreeConsistent (perAout a_out).S ((perAout a_out).leafEvalOf σ) ↔
        TreeConsistent (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out)
          (input.outerTree.leafEvalOf (geom.outerTuple input tupleD) a_out σ)) :
    SigmaReconstructionDatum input geom tupleD K V :=
  sigmaReconstructionDatum_ofPerAout perAout hshape (hsat_of_satTreeSatIff perAout halign)

/-! ## RM-interpolation existence (B′)

Along each root-to-leaf path the `depth` ancestor points are distinct, so there is a
univariate polynomial of degree `≤ depth - 1` taking the prescribed node values at them.  This
is what a reconstruction map `reconstruct'` uses. -/

omit [Fintype K] [DecidableEq K] in
open Polynomial in
/-- **(B′) Univariate interpolation** (mathlib `Lagrange`): given `depth` distinct ancestor
points `pt : Fin depth → K` and a value table `val : Fin depth → K`, there is a polynomial `P`
of degree `< depth` (hence `≤ depth - 1 ≤ depth_out ≤ d'`) with `P(pt h) = val h` for every
depth `h`. -/
theorem exists_interpolating_poly {depth : ℕ}
    (pt : Fin depth → K) (hpt : Function.Injective pt) (val : Fin depth → K) :
    ∃ P : Polynomial K,
      P.degree < (depth : ℕ) ∧
      ∀ h : Fin depth, P.eval (pt h) = val h := by
  classical
  refine ⟨Lagrange.interpolate (Finset.univ : Finset (Fin depth)) pt val, ?_, ?_⟩
  · have hinj : Set.InjOn pt (Finset.univ : Finset (Fin depth)) :=
      fun a _ b _ hab => hpt hab
    have hdeg := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin depth)))
      (v := pt) (r := val) hinj
    simpa using hdeg
  · intro h
    have hinj : Set.InjOn pt (Finset.univ : Finset (Fin depth)) :=
      fun a _ b _ hab => hpt hab
    have := Lagrange.eval_interpolate_at_node (s := (Finset.univ : Finset (Fin depth)))
      (v := pt) (r := val) hinj (Finset.mem_univ h)
    simpa using this

omit [Fintype K] [DecidableEq K] in
/-- The degree bound stated as `≤ depth - 1` (the form compared with `depth_out ≤ d'_1` in
the proof of Proposition 18.4). -/
theorem exists_interpolating_poly_degree_le {depth : ℕ}
    (pt : Fin depth → K) (hpt : Function.Injective pt) (val : Fin depth → K) :
    ∃ P : Polynomial K,
      P.degree ≤ ((depth - 1 : ℕ) : WithBot ℕ) ∧
      ∀ h : Fin depth, P.eval (pt h) = val h := by
  classical
  refine ⟨Lagrange.interpolate (Finset.univ : Finset (Fin depth)) pt val, ?_, ?_⟩
  · have hinj : Set.InjOn pt (Finset.univ : Finset (Fin depth)) :=
      fun a _ b _ hab => hpt hab
    have hdeg := Lagrange.degree_interpolate_le (s := (Finset.univ : Finset (Fin depth)))
      (v := pt) (r := val) hinj
    simpa using hdeg
  · intro h
    have hinj : Set.InjOn pt (Finset.univ : Finset (Fin depth)) :=
      fun a _ b _ hab => hpt hab
    have := Lagrange.eval_interpolate_at_node (s := (Finset.univ : Finset (Fin depth)))
      (v := pt) (r := val) hinj (Finset.mem_univ h)
    simpa using this

omit [Fintype K] [DecidableEq K] in
open Polynomial in
/-- **(B′) Interpolation recovers the polynomial**, for every depth (generalizing the depth-1
`interp_recovers` of `PCP.MRTwoQuery.Section18.HonestGeometry`): interpolating a polynomial `P`
of degree `< depth` through its own values at `depth` distinct ancestor points `pt` returns
`P`.  This is the round-trip half of a σ-reconstruction value table such as
`reconstruct_consistent'` or the hypothesis `htbl` of `reconstructSatDatum_diagonal`. -/
theorem interpolate_recovers {depth : ℕ}
    (pt : Fin depth → K) (hpt : Function.Injective pt)
    (P : Polynomial K) (hdeg : P.degree < (depth : ℕ)) :
    Lagrange.interpolate (Finset.univ : Finset (Fin depth)) pt
        (fun h => P.eval (pt h)) = P := by
  classical
  have hinj : Set.InjOn pt (Finset.univ : Finset (Fin depth)) :=
    fun a _ b _ hab => hpt hab
  have hcard : (Finset.univ : Finset (Fin depth)).card = depth := by simp
  refine (Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin depth)))
    (v := pt) (f := P) hinj ?_).symm
  rw [hcard]; exact_mod_cast hdeg

/-- **Tree-consistency transfers across a value bijection.**  Post-composing a leaf-eval
table with an equivalence `e : F ≃ G` preserves and reflects tree-consistency (the witness
node assignment transports by `e`/`e.symm`).  Used to relate the σ-reconstruction datum's
`F`-valued leaf-eval table to the outer reader's `Value`-valued one. -/
theorem treeConsistent_equiv_congr {F G : Type*} (S : RegularTreeShape) (e : F ≃ G)
    (g : S.Leaf → Fin S.depth → F) :
    TreeConsistent S (fun ξ h => e (g ξ h)) ↔ TreeConsistent S g := by
  constructor
  · rintro ⟨nv, hnv⟩
    refine ⟨fun node => e.symm (nv node), fun ξ h => ?_⟩
    show g ξ h = e.symm (nv (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
    have h1 : e (g ξ h) = nv (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩) := hnv ξ h
    rw [← h1, Equiv.symm_apply_apply]
  · rintro ⟨nv, hnv⟩
    refine ⟨fun node => e (nv node), fun ξ h => ?_⟩
    show e (g ξ h) = e (nv (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
    have h1 : g ξ h = nv (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩) := hnv ξ h
    rw [h1]

/-! ## Diagonal example with an explicit satisfaction law

The `sat` half reduces to producing a per-`a_out` `ReconstructSatDatum`, whose two
alignments are:

* **(A)** `sat_iff`, the Def-7.5(1) equivalence: the reader's `.sat` is tree-consistency.  The
  diagonal example assumes it.  `RMRRTreeReaderData.sat_treeSat_iff` states it for the reader,
  and `hsat_of_satTreeSatIff` derives the alignment given `halign`.

* **(B)** `reconstruct_consistent'`, the interpolation value table; its existence half is
  `exists_interpolating_poly` above.

The example below is a `ReconstructSatDatum` over a given shape, `Sat` and value table, in
which:
* `reconstruct'`/`reconstruct_consistent'` (B) are defined from a decoding map that re-reads a
  node assignment, as when the value table evaluates a node assignment at the node (the §15
  RM ◇ Had domain);
* `sat_iff` (A) is a hypothesis. -/

/-- A `ReconstructSatDatum` whose `leafEvalOf σ` is read off a value table
`tbl σ : Node → F` along ancestors (`leafEvalOf σ ξ h = tbl σ (nodeAt ξ h)`), with
reconstruction `reconstruct' := decode`.  The consistency `reconstruct_consistent'` follows
from the round trip `htbl : tbl (decode na) = na`. -/
def reconstructSatDatum_diagonal {F Decoded : Type*}
    (S : RegularTreeShape)
    (Sat : Decoded → Prop)
    (tbl : Decoded → S.Node → F)
    (decode : (S.Node → F) → Decoded)
    (htbl : ∀ na, tbl (decode na) = na)
    (hsat_iff : ∀ σ : Decoded,
      Sat σ ↔ TreeConsistent S (fun ξ h => tbl σ (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩))) :
    ReconstructSatDatum F Decoded where
  S := S
  Sat := Sat
  leafEvalOf := fun σ ξ h => tbl σ (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)
  sat_iff := hsat_iff
  reconstruct' := decode
  reconstruct_consistent' := fun na ξ h => by rw [htbl na]

/-- In the diagonal model, `reconstruct_sat` holds from the `tbl`-roundtrip `htbl` and the
supplied iff: the reconstructed σ's value table is `na`, so `na` witnesses
tree-consistency, and the iff converts it to `Sat`. -/
theorem reconstructSatDatum_diagonal_reconstruct_sat {F Decoded : Type*}
    (S : RegularTreeShape)
    (Sat : Decoded → Prop)
    (tbl : Decoded → S.Node → F)
    (decode : (S.Node → F) → Decoded)
    (htbl : ∀ na, tbl (decode na) = na)
    (hsat_iff : ∀ σ : Decoded,
      Sat σ ↔ TreeConsistent S (fun ξ h => tbl σ (S.nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)))
    (na : S.Node → F) :
    Sat (decode na) :=
  (reconstructSatDatum_diagonal (F := F) S Sat tbl decode htbl hsat_iff).reconstruct_sat na

end


end
end PCP.MRTwoQuery
