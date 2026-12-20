import PCP.MRLowDegree.Section7.Frame.LinearChartCandidate

/-!
# The dual-basis chart `L'` in the proof of Lemma 7.3

Part of the formalization of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, §7.3 (proof of Lemma 7.3). A represented hyperplane is placed in the
ambient space by `indexOfFrameBase frame base`; we call such a placed hyperplane an
*install* (as in the fields `firstInstall`/`secondInstall` of `Lemma73Carrier.CliqueFrame`).

The chart `largeCliqueFullChartLinearEquiv`
(`PCP.MRLowDegree.Section7.Frame.LinearChartCandidate`) reads inner coordinates as
standard ambient projections `LinearMap.proj (coordEquiv (Sum.inl r))`. That readout
agrees with the dual-basis readout `innerReadoutEquiv` only on the points of the first
family's hyperplanes; along a transverse line of a second-family hyperplane it is not
constant, so it does not give the along-line degree bound of the field
`second_alongLine_degree`.

This module builds a chart whose inner coordinates are the dual basis of the shared
`K`-basis `y₁,…,y_{k-1}` (the first frame columns):

* `frameDualBasis v hv w hw`: the ambient `F`-basis `Fin.snoc v w` (the `n+1`
  frame columns `v` followed by the transverse vector `w ∉ span v`), as a
  `Module.Basis (Fin (n + 1 + 1)) F (Fin (n + 1 + 1) → F)`.
* `frameDualChart v hv w hw colEquiv`: the linear equivalence
  `(LargeCliqueCoord² → F) ≃ₗ[F] (Fin (n+2) → F)` whose inverse reads the
  `v`-coordinate at the inner axis `Sum.inl r` (relabelled by `colEquiv`)
  and the `w`-coordinate at the outer transverse axis `Sum.inr ()`.

The lemmas `frameDualChart_symm_apply_inl/inr` compute these two coordinates, and the
remaining lemmas evaluate the chart on install points:

* a `v`-combination `∑ xᵢ vᵢ` has inner coordinates `xᵢ` and outer coordinate `0`
  (`frameDualBasis_repr_linearCombo_*`);
* the transverse vector `w` has inner coordinates `0` and outer coordinate `1`.

These give the four hypotheses `htransConst`/`htransSlope`/`hbaseConst`/`hbaseSlope` of
`hQline_indexOfFrameBase_linearChart_of_linearReadouts` when the second install's
`Fin.last n` column is `w = y_k` and the first install's base is a multiple of `w`.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ}

/-! ## The ambient dual basis `(v, w)` -/

/-- The transverse vector `w` is not in the span of the frame columns `v`, hence the
`n + 2` vectors `Fin.snoc v w` are `F`-linearly independent. -/
theorem frameDualBasis_linearIndependent
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) :
    LinearIndependent F (Fin.snoc v w) :=
  hv.finSnoc hw

/-- The ambient `F`-basis `(v₀,…,vₙ, w)` of `Fin (n+2) → F`: the `n + 1` frame
columns followed by the transverse vector. -/
def frameDualBasis
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) :
    Module.Basis (Fin (n + 1 + 1)) F (Fin (n + 1 + 1) → F) :=
  basisOfLinearIndependentOfCardEqFinrank
    (frameDualBasis_linearIndependent v hv w hw)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

@[simp]
theorem frameDualBasis_castSucc
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) (i : Fin (n + 1)) :
    frameDualBasis v hv w hw (Fin.castSucc i) = v i := by
  rw [frameDualBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_castSucc]

@[simp]
theorem frameDualBasis_last
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) :
    frameDualBasis v hv w hw (Fin.last (n + 1)) = w := by
  rw [frameDualBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_last]

/-- The basis coordinate of a `v`-combination at a `castSucc i` axis is the
combination coefficient. -/
theorem frameDualBasis_repr_linearCombo_castSucc
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    (frameDualBasis v hv w hw).repr (∑ a, x a • v a) (Fin.castSucc i) = x i := by
  classical
  have hsum : (∑ a, x a • v a) =
      ∑ a, x a • frameDualBasis v hv w hw (Fin.castSucc a) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [frameDualBasis_castSucc]
  rw [hsum, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    have hne : ¬ (Fin.castSucc a = Fin.castSucc i) :=
      fun h => hai (Fin.castSucc_injective _ h)
    simp [hne, Ne.symm hne, Ne.symm hai]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

/-- The basis coordinate of a `v`-combination at the outer `last` axis is `0`. -/
theorem frameDualBasis_repr_linearCombo_last
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (x : Fin (n + 1) → F) :
    (frameDualBasis v hv w hw).repr (∑ a, x a • v a) (Fin.last (n + 1)) = 0 := by
  classical
  have hsum : (∑ a, x a • v a) =
      ∑ a, x a • frameDualBasis v hv w hw (Fin.castSucc a) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [frameDualBasis_castSucc]
  rw [hsum, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have hne : ¬ (Fin.castSucc a = Fin.last (n + 1)) := (Fin.castSucc_lt_last a).ne
  simp [hne, Ne.symm hne]

/-- The basis coordinate of the transverse vector `w` at a `castSucc i` axis is `0`. -/
@[simp]
theorem frameDualBasis_repr_w_castSucc
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) (i : Fin (n + 1)) :
    (frameDualBasis v hv w hw).repr w (Fin.castSucc i) = 0 := by
  rw [show (frameDualBasis v hv w hw).repr w (Fin.castSucc i) =
      (frameDualBasis v hv w hw).repr (frameDualBasis v hv w hw (Fin.last (n + 1)))
        (Fin.castSucc i) from by rw [frameDualBasis_last],
    Module.Basis.repr_self, Finsupp.single_eq_of_ne]
  exact fun h => (Fin.castSucc_lt_last i).ne h

/-- The basis coordinate of the transverse vector `w` at the outer `last` axis is `1`. -/
@[simp]
theorem frameDualBasis_repr_w_last
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v)) :
    (frameDualBasis v hv w hw).repr w (Fin.last (n + 1)) = 1 := by
  rw [show (frameDualBasis v hv w hw).repr w (Fin.last (n + 1)) =
      (frameDualBasis v hv w hw).repr (frameDualBasis v hv w hw (Fin.last (n + 1)))
        (Fin.last (n + 1)) from by rw [frameDualBasis_last],
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-! ## The chart equivalence `L'` -/

/-- The relabelling `LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1)`
sending the inner abstract axis `Sum.inl r` to `castSucc (colEquiv r)` and the
outer transverse axis `Sum.inr ()` to `Fin.last (n + 1)`. -/
def frameDualAxisEquiv (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1)) :
    LargeCliqueCoord (LargeCliqueCoord (Fin n)) ≃ Fin (n + 1 + 1) :=
  (Equiv.sumCongr colEquiv (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

@[simp]
theorem frameDualAxisEquiv_inl (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (r : LargeCliqueCoord (Fin n)) :
    frameDualAxisEquiv (n := n) colEquiv (Sum.inl r) = Fin.castSucc (colEquiv r) := by
  simp only [frameDualAxisEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left]
  rfl

@[simp]
theorem frameDualAxisEquiv_inr (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1)) (u : Unit) :
    frameDualAxisEquiv (n := n) colEquiv (Sum.inr u) = Fin.last (n + 1) := by
  cases u
  simp only [frameDualAxisEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]
  ext
  simp only [Fin.natAdd, Fin.last]
  omega

/-- **The dual-basis chart `L'`** (proof of Lemma 7.3). Its inverse reads the
inner coordinate `Sum.inl r` as the `v_{colEquiv r}`-coefficient (the dual
basis of the shared `y₁,…,y_{k-1}`) and the outer transverse coordinate
`Sum.inr ()` as the `w`-coefficient. The inner coordinates are constant along every line
in direction `w`, so a second-family install whose transverse column is `w = y_k` reads as
a line in the outer coordinate only. -/
def frameDualChart
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1)) :
    (LargeCliqueCoord (LargeCliqueCoord (Fin n)) → F) ≃ₗ[F] (Fin (n + 1 + 1) → F) :=
  ((frameDualBasis v hv w hw).equivFun.trans
    (LinearEquiv.funCongrLeft F F (frameDualAxisEquiv (n := n) colEquiv))).symm

theorem frameDualChart_symm_apply
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (p : Fin (n + 1 + 1) → F) (cc : LargeCliqueCoord (LargeCliqueCoord (Fin n))) :
    (frameDualChart v hv w hw colEquiv).symm p cc =
      (frameDualBasis v hv w hw).repr p (frameDualAxisEquiv (n := n) colEquiv cc) := by
  simp only [frameDualChart, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Module.Basis.equivFun_apply, LinearEquiv.funCongrLeft_apply]
  rfl

@[simp]
theorem frameDualChart_symm_apply_inl
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (p : Fin (n + 1 + 1) → F) (r : LargeCliqueCoord (Fin n)) :
    (frameDualChart v hv w hw colEquiv).symm p (Sum.inl r) =
      (frameDualBasis v hv w hw).repr p (Fin.castSucc (colEquiv r)) := by
  rw [frameDualChart_symm_apply, frameDualAxisEquiv_inl]

@[simp]
theorem frameDualChart_symm_apply_inr
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (p : Fin (n + 1 + 1) → F) (u : Unit) :
    (frameDualChart v hv w hw colEquiv).symm p (Sum.inr u) =
      (frameDualBasis v hv w hw).repr p (Fin.last (n + 1)) := by
  rw [frameDualChart_symm_apply, frameDualAxisEquiv_inr]

/-- `repr` of an affine point `(c • w) + ∑ xᵢ vᵢ` at the outer `last` axis is `c`. -/
theorem frameDualBasis_repr_affine_last
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (c : F) (x : Fin (n + 1) → F) :
    (frameDualBasis v hv w hw).repr (c • w + ∑ a, x a • v a) (Fin.last (n + 1)) = c := by
  rw [map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
    frameDualBasis_repr_w_last, frameDualBasis_repr_linearCombo_last, smul_eq_mul, mul_one,
    add_zero]

/-- `repr` of an affine point `(c • w) + ∑ xᵢ vᵢ` at an inner `castSucc i` axis is `xᵢ`. -/
theorem frameDualBasis_repr_affine_castSucc
    (v : Fin (n + 1) → (Fin (n + 1 + 1) → F)) (hv : LinearIndependent F v)
    (w : Fin (n + 1 + 1) → F) (hw : w ∉ Submodule.span F (Set.range v))
    (c : F) (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    (frameDualBasis v hv w hw).repr (c • w + ∑ a, x a • v a) (Fin.castSucc i) = x i := by
  rw [map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
    frameDualBasis_repr_w_castSucc, frameDualBasis_repr_linearCombo_castSucc, smul_zero,
    zero_add]

end

/-! ## Chart coordinates of install points -/

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K]

open scoped BigOperators
open PCP.MRLowDegree.ComponentLargeClique PCP.MRLowDegree.ReedMuller

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- The install point of `indexOfFrameBase frame base` equals
`base + ∑ i, x i • (embedded frame column i)`. -/
theorem point_indexOfFrameBase_eq_base_add_smulSum
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (base : ManifoldAmbient F (n + 1 + 1)) (x : Fin (n + 1) → F) :
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
        (indexOfFrameBase (K := K) (F := F) (n := n) frame base)).point x =
      base + ∑ i, x i • embeddedSubfieldVector (K := K) (F := F) (frame.1 i) := by
  funext j
  rw [point_indexOfFrameBase_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg (base j + ·) ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, embeddedSubfieldVector, mul_comm]

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- **Chart coordinates of a first-family install point** (proof of Lemma 7.3).

If the install's frame columns are `v` (the dual-basis columns) and its base is the
multiple `c • w`, then the dual-basis chart reads its point as the abstract
chart point with inner coordinates `x ∘ colEquiv⁻¹` (relabelled `x`) and outer
coordinate `c`. -/
theorem frameDualChart_symm_point_indexOfFrameBase
    (frame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (w : Fin (n + 1 + 1) → F)
    (hw : w ∉ Submodule.span F
      (Set.range (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i))))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (c : F) (x : Fin (n + 1) → F) :
    (frameDualChart (fun i => embeddedSubfieldVector (K := K) (F := F) (frame.1 i))
        frame.2 w hw colEquiv).symm
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := n + 1)
          (indexOfFrameBase (K := K) (F := F) (n := n) frame (c • w))).point x) =
      largeCliquePoint (fun r => x (colEquiv r)) c := by
  funext cc
  rw [point_indexOfFrameBase_eq_base_add_smulSum]
  rcases cc with r | u
  · rw [frameDualChart_symm_apply_inl, frameDualBasis_repr_affine_castSucc]
    rfl
  · cases u
    rw [frameDualChart_symm_apply_inr, frameDualBasis_repr_affine_last]
    rfl

/-! ### The four line hypotheses for a second-family install

The second install `s'` (direction `dSecond = span(y₂,…,y_k)`) is placed in the
shared basis so that:

* its `Fin.last n` line column is `w = y_k` (`hcolLast`);
* every other column lies in the inner span (zero `w`-coordinate, `hcolInner`);
* its base lies in the inner span (zero `w`-coordinate, `hbase`).

Under these hypotheses the dual-basis chart reads the `Fin.last n` line of `s'` as a line
in the transverse coordinate only: the four hypotheses of
`hQline_indexOfFrameBase_linearChart_of_linearReadouts` hold. -/

variable (chartFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- **`htransSlope`/`hbaseSlope`.** If the second install's `Fin.last n`
column is the transverse basis vector `w`, the dual-basis chart gives it outer
coordinate `1` and every inner coordinate `0`. -/
theorem frameDualChart_symm_lineColumn
    (w : Fin (n + 1 + 1) → F)
    (hw : w ∉ Submodule.span F
      (Set.range (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (secondFrame : PlowDimRepresentedHyperplaneFrame K F (n + 1))
    (hcolLast : frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
      (Pi.single (Fin.last n) (1 : F)) = w) :
    (frameDualChart (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))
          chartFrame.2 w hw colEquiv).symm
        (frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
          (Pi.single (Fin.last n) (1 : F)))
        (transverseCoord (Base := LargeCliqueCoord (Fin n))) = 1 ∧
      ∀ r : LargeCliqueCoord (Fin n),
        (frameDualChart (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))
            chartFrame.2 w hw colEquiv).symm
          (frameCoordinateLinearMap (K := K) (F := F) (n := n) secondFrame
            (Pi.single (Fin.last n) (1 : F))) (Sum.inl r) = 0 := by
  refine ⟨?_, fun r => ?_⟩
  · rw [hcolLast, show transverseCoord (Base := LargeCliqueCoord (Fin n)) = Sum.inr () from rfl,
      frameDualChart_symm_apply_inr, frameDualBasis_repr_w_last]
  · rw [hcolLast, frameDualChart_symm_apply_inl, frameDualBasis_repr_w_castSucc]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] [DecidableEq K] in
/-- **`htransConst`.** If the point `p` lies in the inner span (zero `w`-coordinate),
the dual-basis chart gives it outer coordinate `0`. -/
theorem frameDualChart_symm_outer_eq_zero_of_repr_last_zero
    (w : Fin (n + 1 + 1) → F)
    (hw : w ∉ Submodule.span F
      (Set.range (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))))
    (colEquiv : LargeCliqueCoord (Fin n) ≃ Fin (n + 1))
    (p : Fin (n + 1 + 1) → F)
    (hp : (frameDualBasis (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))
      chartFrame.2 w hw).repr p (Fin.last (n + 1)) = 0) :
    (frameDualChart (fun i => embeddedSubfieldVector (K := K) (F := F) (chartFrame.1 i))
        chartFrame.2 w hw colEquiv).symm p
        (transverseCoord (Base := LargeCliqueCoord (Fin n))) = 0 := by
  rw [show transverseCoord (Base := LargeCliqueCoord (Fin n)) = Sum.inr () from rfl,
    frameDualChart_symm_apply_inr, hp]

end

end
end PCP.MRLowDegree
