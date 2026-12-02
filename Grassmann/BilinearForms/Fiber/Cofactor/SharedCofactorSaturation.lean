import Grassmann.BilinearForms.Fiber.Strip.RWindowIncidence

/-! Actual shared cofactors in saturated three-dimensional R windows. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- For equal tensors with a genuinely shared P cofactor, its R row space
is the tensor row space, and its Q columns lie in the two column directions. -/
theorem tensor_sharedCofactor_equal_rows {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b')
    (B : MatrixSpace q r) (C C' : MatrixSpace p r) (Y : TensorSpace p q r)
    (hY : Y = tensorOfU a.val B + tensorOfV b.val C)
    (hY' : Y = tensorOfU a'.val B + tensorOfV b'.val C') :
    Submodule.span F2 (Set.range B.row) =
      Submodule.span F2 (Set.range (tensorFlattenUV p q r Y).row) ∧
    Submodule.span F2 (Set.range B.col) ≤
      Submodule.span F2 ({b.val,b'.val} : Set (Fin q → F2)) := by
  obtain ⟨x,y,hax,ha'x,hay,ha'y⟩ :=
    exists_dualVectors_of_ne a.property a'.property (fun h => haa' (Subtype.ext h))
  obtain ⟨v,_,hbv,hb'v,_,_⟩ :=
    exists_dualVectors_of_ne b.property b'.property (fun h => hbb' (Subtype.ext h))
  have he := congrArg (tensorContractV v) (hY.symm.trans hY')
  rw [tensorContractV_add, tensorContractV_add,
    tensorContractV_tensorOfU_eq_outerProduct, tensorContractV_tensorOfU_eq_outerProduct,
    tensorContractV_tensorOfV, tensorContractV_tensorOfV,
    dotProduct_comm v b.val, dotProduct_comm v b'.val, hbv, hb'v] at he
  have hC : C = outerProduct (a.val+a'.val) (rowReadout v B) := by
    ext i k
    have hk := congrFun (congrFun he i) k
    change a.val i * rowReadout v B k + 1 * C i k =
      a'.val i * rowReadout v B k + 0 * C' i k at hk
    have hc : C i k = a'.val i * rowReadout v B k - a.val i * rowReadout v B k := by
      linear_combination hk
    rw [sub_eq_add_neg, CharTwo.neg_eq] at hc
    change C i k = (a.val i+a'.val i) * rowReadout v B k
    rw [hc]
    ring
  have hm : dotProduct (x+y) a.val = 1 := by
    rw [add_dotProduct, dotProduct_comm x a.val, dotProduct_comm y a.val, hax, hay]
    simp
  have hm' : dotProduct (x+y) (a.val+a'.val) = 0 := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_comm x a.val, dotProduct_comm y a.val,
      dotProduct_comm x a'.val, dotProduct_comm y a'.val, hax, hay, ha'x, ha'y]
    simp only [add_zero, zero_add]
    exact f2_add_self 1
  have hrecover : tensorContractU (x+y) Y = B := by
    rw [hY, hC, tensorContractU_add, tensorContractU_tensorOfU,
      tensorContractU_tensorOfV_eq_outerProduct, rowReadout_outerProduct, hm, hm']
    ext j k
    change 1 * B j k + b.val j * (0 * rowReadout v B k) = B j k
    simp
  let ER := Submodule.span F2 (Set.range (tensorFlattenUV p q r Y).row)
  let EB := Submodule.span F2 (Set.range B.row)
  have hread : rowReadout v B ∈ EB := by
    have hvec : rowReadout v B = ∑ j : Fin q, v j • B.row j := by
      ext k
      simp [rowReadout_apply]
    rw [hvec]
    exact EB.sum_mem (fun j _ => EB.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
  have hBR : EB ≤ ER := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [← hrecover]
    have hvec : (tensorContractU (x+y) Y).row j =
        ∑ i : Fin p, (x i+y i) • (tensorFlattenUV p q r Y).row (finProdFinEquiv (i,j)) := by
      ext k
      simp [tensorContractU, tensorFlattenUV_apply]
    rw [hvec]
    exact ER.sum_mem (fun i _ => ER.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
  have hRB : ER ≤ EB := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ij,rfl⟩
    let i := (finProdFinEquiv.symm ij).1
    let j := (finProdFinEquiv.symm ij).2
    have hvec : (tensorFlattenUV p q r Y).row ij =
        a.val i • B.row j + (b.val j * (a.val i+a'.val i)) • rowReadout v B := by
      rw [hY,hC]
      ext k
      change a.val i * B j k + b.val j * ((a.val i+a'.val i) * rowReadout v B k) =
        a.val i * B j k + (b.val j * (a.val i+a'.val i)) * rowReadout v B k
      ring
    rw [hvec]
    exact EB.add_mem (EB.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)) (EB.smul_mem _ hread)
  refine ⟨le_antisymm hBR hRB, ?_⟩
  have hx := congrArg (tensorContractU x) (hY.symm.trans hY')
  rw [tensorContractU_add, tensorContractU_add,
    tensorContractU_tensorOfU, tensorContractU_tensorOfU,
    tensorContractU_tensorOfV_eq_outerProduct, tensorContractU_tensorOfV_eq_outerProduct,
    dotProduct_comm x a.val, dotProduct_comm x a'.val, hax, ha'x] at hx
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  have hcol : B.col k = rowReadout x C' k • b'.val + rowReadout x C k • b.val := by
    ext j
    have hk := congrFun (congrFun hx j) k
    change 1 * B j k + b.val j * rowReadout x C k =
      0 * B j k + b'.val j * rowReadout x C' k at hk
    have hc : B j k = b'.val j * rowReadout x C' k - b.val j * rowReadout x C k := by
      linear_combination hk
    rw [sub_eq_add_neg, CharTwo.neg_eq] at hc
    change B j k = rowReadout x C' k * b'.val j + rowReadout x C k * b.val j
    rw [hc]
    ring
  rw [hcol]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- A genuinely shared cofactor in a three-dimensional R-window has rank
five and exactly the R row spaces of its two high-rank inputs. -/
theorem tensor_sharedCofactor_RWindow_saturation {p q r r' : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b')
    (A A' : TensorSpace p q r) (B : MatrixSpace q r) (C C' : MatrixSpace p r)
    (hA : A = tensorOfU a.val B + tensorOfV b.val C)
    (hA' : A' = tensorOfU a'.val B + tensorOfV b'.val C')
    (L : (Fin r → F2) →ₗ[F2] (Fin r' → F2))
    (hker : Module.finrank F2 (LinearMap.ker L) = 3)
    (hwindow : ∀ i j, L (A i j + A' i j) = 0)
    (hRA : 5 ≤ (tensorFlattenUV p q r A).rank)
    (hRA' : 5 ≤ (tensorFlattenUV p q r A').rank)
    (hQA : 5 ≤ (tensorFlattenV p q r A).rank) :
    B.rank = 5 ∧
      Submodule.span F2 (Set.range B.row) =
        Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) ∧
      Submodule.span F2 (Set.range B.row) =
        Submodule.span F2 (Set.range (tensorFlattenUV p q r A').row) := by
  have hs := tensor_distinctStrip_RWindow_saturation a a' b b' haa' hbb' A A'
    ⟨B,C,hA⟩ ⟨B,C',hA'⟩ L hker hwindow hRA
  have hwindow' (i j) : L (A' i j + A i j) = 0 := by rw [add_comm]; exact hwindow i j
  have hs' := tensor_distinctStrip_RWindow_saturation a' a b' b haa'.symm hbb'.symm A' A
    ⟨B,C',hA'⟩ ⟨B,C,hA⟩ L hker hwindow' hRA'
  let Y : TensorSpace p q r' := fun i j => L (A i j)
  let Bb : MatrixSpace q r' := fun j => L (B j)
  let Cb : MatrixSpace p r' := fun i => L (C i)
  let Cb' : MatrixSpace p r' := fun i => L (C' i)
  have heq : (fun i j => L (A i j)) = (fun i j => L (A' i j)) := by
    ext i j k
    have h := congrFun (hwindow i j) k
    rw [map_add] at h
    exact (f2_add_eq_zero_iff_eq _ _).mp h
  have hmap (u : Fin p → F2) (v : Fin q → F2) (D : MatrixSpace p r) :
      (fun i j => L ((tensorOfU u B + tensorOfV v D) i j)) =
        tensorOfU u Bb + tensorOfV v (fun i => L (D i)) := by
    ext i j k
    change L (u i • B j + v j • D i) k = u i * L (B j) k + v j * L (D i) k
    rw [map_add, map_smul, map_smul]
    rfl
  have hY : Y = tensorOfU a.val Bb + tensorOfV b.val Cb := by
    dsimp only [Y,Cb]
    rw [hA,hmap]
  have hY' : Y = tensorOfU a'.val Bb + tensorOfV b'.val Cb' := by
    dsimp only [Y,Cb']
    rw [heq,hA',hmap]
  have hshared := tensor_sharedCofactor_equal_rows a a' b b' haa' hbb' Bb Cb Cb' Y hY hY'
  let EB := Submodule.span F2 (Set.range B.row)
  let EA := Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)
  let EA' := Submodule.span F2 (Set.range (tensorFlattenUV p q r A').row)
  have hmapA : EA.map L = Submodule.span F2 (Set.range (tensorFlattenUV p q r' Y).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
  have hmapA' : EA'.map L = Submodule.span F2 (Set.range (tensorFlattenUV p q r' Y).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rw [show Y = fun i j => L (A' i j) from heq]
    congr 1
  have hsub (E : Submodule F2 (Fin r → F2)) (hk : LinearMap.ker L ≤ E)
      (hm : E.map L = Submodule.span F2 (Set.range (tensorFlattenUV p q r' Y).row)) : EB ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hb : L (B.row j) ∈ E.map L := by
      rw [hm, ← hshared.1]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hc : B.row j ∈ (E.map L).comap L := hb
    rw [Submodule.comap_map_eq, sup_eq_left.mpr hk] at hc
    exact hc
  have hBA := hsub EA hs.2.1 hmapA
  have hBA' := hsub EA' hs'.2.1 hmapA'
  have hrBb : Bb.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row, hshared.1, ← Matrix.rank_eq_finrank_span_row]
    exact hs.2.2
  have hcolEq : Submodule.span F2 (Set.range Bb.col) =
      Submodule.span F2 ({b.val,b'.val} : Set (Fin q → F2)) := by
    apply Submodule.eq_of_le_of_finrank_le hshared.2
    have hc := finrank_span_finset_le_card (R := F2) ({b.val,b'.val} : Finset (Fin q → F2))
    simp only [Finset.coe_insert, Finset.coe_singleton] at hc
    rw [← Matrix.rank_eq_finrank_span_cols, hrBb]
    exact hc.trans Finset.card_le_two
  let QB := Submodule.span F2 (Set.range B.col)
  have hcolLift : Submodule.span F2 (Set.range Bb.col) ≤ QB := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k',rfl⟩
    have hvec : Bb.col k' = ∑ k : Fin r, L (Pi.single k 1) k' • B.col k := by
      ext j
      change L (B j) k' = _
      rw [pi_eq_sum_univ' (B j), map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hvec]
    exact QB.sum_mem (fun k _ => QB.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩))
  have hb : b.val ∈ QB := hcolLift (by rw [hcolEq]; exact Submodule.subset_span (by simp))
  have hQ : Submodule.span F2 (Set.range (tensorFlattenV p q r A).col) ≤ QB := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ik,rfl⟩
    let i := (finProdFinEquiv.symm ik).1
    let k := (finProdFinEquiv.symm ik).2
    have hvec : (tensorFlattenV p q r A).col ik = a.val i • B.col k + C i k • b.val := by
      rw [hA]
      ext j
      change a.val i * B j k + b.val j * C i k = a.val i * B j k + C i k * b.val j
      ring
    rw [hvec]
    exact QB.add_mem (QB.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)) (QB.smul_mem _ hb)
  have hrB : B.rank = 5 := by
    have hup := Submodule.finrank_mono hBA
    have hlo := Submodule.finrank_mono hQ
    change Module.finrank F2 (Submodule.span F2 (Set.range B.row)) ≤
      Module.finrank F2 (Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)) at hup
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hs.1] at hup
    change Module.finrank F2 (Submodule.span F2 (Set.range (tensorFlattenV p q r A).col)) ≤
      Module.finrank F2 (Submodule.span F2 (Set.range B.col)) at hlo
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols] at hlo
    omega
  refine ⟨hrB, Submodule.eq_of_le_of_finrank_eq hBA ?_, Submodule.eq_of_le_of_finrank_eq hBA' ?_⟩
  · change Module.finrank F2 (Submodule.span F2 (Set.range B.row)) =
      Module.finrank F2 (Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row))
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hrB, hs.1]
  · change Module.finrank F2 (Submodule.span F2 (Set.range B.row)) =
      Module.finrank F2 (Submodule.span F2 (Set.range (tensorFlattenUV p q r A').row))
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hrB, hs'.1]

end Grassmann.BilinearForms
