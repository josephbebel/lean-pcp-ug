import Grassmann.BilinearForms.Fiber.Strip.CenteredStripGeometry
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Canonical output factor spaces and the low-R-rank four-slice bound. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

def tensorPModeSpace {p q r : ℕ} (X : TensorSpace p q r) :
    Submodule F2 (Fin p → F2) :=
  Submodule.span F2 (Set.range (tensorFlattenU p q r X).col)

def tensorQModeSpace {p q r : ℕ} (X : TensorSpace p q r) :
    Submodule F2 (Fin q → F2) :=
  Submodule.span F2 (Set.range (tensorFlattenV p q r X).col)

/-- Two P slices cost two dimensions; the other two slices cost their actual
matrix ranks in the P coefficient space. -/
theorem tensorPModeSpace_four_slices_finrank_le {p q r : ℕ}
    (a a' : Fin p → F2) (b b' : Fin q → F2)
    (B B' : MatrixSpace q r) (D D' : MatrixSpace p r) :
    Module.finrank F2 (tensorPModeSpace
      ((tensorOfU a B + tensorOfV b D) + (tensorOfU a' B' + tensorOfV b' D'))) ≤
      2 + D.rank + D'.rank := by
  let U := Submodule.span F2 ({a, a'} : Set (Fin p → F2))
  let V := Submodule.span F2 (Set.range D.col)
  let V' := Submodule.span F2 (Set.range D'.col)
  have hle : tensorPModeSpace
      ((tensorOfU a B + tensorOfV b D) + (tensorOfU a' B' + tensorOfV b' D')) ≤
      (U ⊔ V) ⊔ V' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨jk, rfl⟩
    let j := (finProdFinEquiv.symm jk).1
    let k := (finProdFinEquiv.symm jk).2
    have he : (tensorFlattenU p q r
        ((tensorOfU a B + tensorOfV b D) + (tensorOfU a' B' + tensorOfV b' D'))).col jk =
        (B j k • a + b j • D.col k) + (B' j k • a' + b' j • D'.col k) := by
      funext i
      change (a i * B j k + b j * D i k) + (a' i * B' j k + b' j * D' i k) =
        (B j k * a i + b j * D i k) + (B' j k * a' i + b' j * D' i k)
      ring
    rw [he]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact (show U ≤ (U ⊔ V) ⊔ V' from le_sup_left.trans le_sup_left) (U.smul_mem _ (Submodule.subset_span (by simp)))
      · exact (show V ≤ (U ⊔ V) ⊔ V' from le_sup_right.trans le_sup_left)
          (V.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
    · apply Submodule.add_mem
      · exact (show U ≤ (U ⊔ V) ⊔ V' from le_sup_left.trans le_sup_left) (U.smul_mem _ (Submodule.subset_span (by simp)))
      · exact (show V' ≤ (U ⊔ V) ⊔ V' from le_sup_right) (V'.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
  have hU : Module.finrank F2 U ≤ 2 := by
    have h := finrank_span_finset_le_card (R := F2) ({a,a'} : Finset (Fin p → F2))
    simp only [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have hV : Module.finrank F2 V = D.rank := D.rank_eq_finrank_span_cols.symm
  have hV' : Module.finrank F2 V' = D'.rank := D'.rank_eq_finrank_span_cols.symm
  have h1 := Submodule.finrank_add_le_finrank_add_finrank U V
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (U ⊔ V) V'
  have h3 := Submodule.finrank_mono hle
  omega

/-- Projecting the four slices onto the actual R row space controls both
remaining factor dimensions. The complement and projection are constructed
inside the proof. -/
theorem tensorModeSpaces_finrank_le_eight_of_mem_two_strips {p q r : ℕ}
    (X : TensorSpace p q r) (a a' : Fin p → F2) (b b' : Fin q → F2)
    (hX : X ∈ tensorStrip a b ⊔ tensorStrip a' b')
    (hR : (tensorFlattenUV p q r X).rank ≤ 3) :
    Module.finrank F2 (tensorPModeSpace X) ≤ 8 ∧
      Module.finrank F2 (tensorQModeSpace X) ≤ 8 := by
  obtain ⟨Y, ⟨B, D, hY⟩, Z, ⟨B', D', hZ⟩, hYZ⟩ := Submodule.mem_sup.mp hX
  have hrepr : X = (tensorOfU a B + tensorOfV b D) +
      (tensorOfU a' B' + tensorOfV b' D') := by rw [← hYZ, hY, hZ]
  let W := Submodule.span F2 (Set.range (tensorFlattenUV p q r X).row)
  obtain ⟨W', hWW'⟩ := W.exists_isCompl
  let L := W.projection W' hWW'
  have hL (v : Fin r → F2) : L v ∈ W := by
    rw [← Submodule.range_projection hWW']
    exact ⟨v, rfl⟩
  have hfix (i : Fin p) (j : Fin q) : L (X i j) = X i j := by
    apply Submodule.projection_apply_of_mem_left hWW'
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    funext k
    simp [tensorFlattenUV_apply]
  have hrank {s : ℕ} (M : MatrixSpace s r) :
      (show MatrixSpace s r from fun i => L (M i)).rank ≤ 3 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hle : Submodule.span F2 (Set.range (show MatrixSpace s r from fun i => L (M i)).row) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hL (M i)
    apply (Submodule.finrank_mono hle).trans
    exact (tensorFlattenUV p q r X).rank_eq_finrank_span_row ▸ hR
  have hp : X =
      (tensorOfU a (fun j => L (B j)) + tensorOfV b (fun i => L (D i))) +
      (tensorOfU a' (fun j => L (B' j)) + tensorOfV b' (fun i => L (D' i))) := by
    funext i j k
    have he : X i j = (a i • B j + b j • D i) + (a' i • B' j + b' j • D' i) := by
      rw [hrepr]
      rfl
    have hl := congrArg (fun v : Fin r → F2 => L v k) he
    rw [hfix] at hl
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl
    exact hl
  have hpbound := tensorPModeSpace_four_slices_finrank_le a a' b b'
    (fun j => L (B j)) (fun j => L (B' j)) (fun i => L (D i)) (fun i => L (D' i))
  have hq : (fun j i k => X i j k) =
      (tensorOfU b (fun i => L (D i)) + tensorOfV a (fun j => L (B j))) +
      (tensorOfU b' (fun i => L (D' i)) + tensorOfV a' (fun j => L (B' j))) := by
    rw [hp]
    funext j i k
    change (a i * L (B j) k + b j * L (D i) k) +
        (a' i * L (B' j) k + b' j * L (D' i) k) =
      (b j * L (D i) k + a i * L (B j) k) +
        (b' j * L (D' i) k + a' i * L (B' j) k)
    ring
  have hqbound := tensorPModeSpace_four_slices_finrank_le b b' a a'
    (fun i => L (D i)) (fun i => L (D' i)) (fun j => L (B j)) (fun j => L (B' j))
  rw [← hp] at hpbound
  rw [← hq] at hqbound
  change Module.finrank F2 (tensorQModeSpace X) ≤ _ at hqbound
  have hB := hrank B
  have hB' := hrank B'
  have hD := hrank D
  have hD' := hrank D'
  dsimp only at hB hB' hD hD'
  omega

end Grassmann.BilinearForms
