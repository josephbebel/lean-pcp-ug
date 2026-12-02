import Grassmann.BilinearForms.Fiber.Family.NoncommonFactorSupport
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorGauge

/-! HR3.20: actual common-family membership produces an equalized cofactor. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- The actual common-P output flag is equivalent to equalizing the two
P cofactors by their literal strip gauges. No high-rank premise is needed. -/
theorem tensorCommonPCofactor_iff_exists_shared {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q) (haa' : a ≠ a')
    (A A' X : TensorSpace p q r)
    (hA : A ∈ tensorStrip a.val b.val) (hA' : A' ∈ tensorStrip a'.val b'.val)
    (hX : X = A + A') :
    tensorCommonPCofactor X a.val a'.val b.val b'.val ↔
      ∃ B : MatrixSpace q r, ∃ C C' : MatrixSpace p r,
        A = tensorOfU a.val B + tensorOfV b.val C ∧
        A' = tensorOfU a'.val B + tensorOfV b'.val C' := by
  constructor
  · intro hcommon
    obtain ⟨B0,C0,hA⟩ := hA
    obtain ⟨B1,C1,hA'⟩ := hA'
    obtain ⟨Y,hY,Z,hZ,hYZ⟩ := Submodule.mem_sup.mp hcommon
    obtain ⟨U,hU,V,hV,hUV⟩ := Submodule.mem_sup.mp hY
    obtain ⟨D,hD⟩ := (mem_tensorStrip_row_iff _ _).mp hU
    obtain ⟨E,hE⟩ := (mem_tensorStrip_column_iff _ _).mp hV
    obtain ⟨E',hE'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
    have hthree : X = tensorOfU (a.val+a'.val) D + tensorOfV b.val E + tensorOfV b'.val E' := by
      rw [← hYZ, ← hUV, hD, hE, hE']
    obtain ⟨x,y,hax,ha'x,hay,ha'y⟩ :=
      exists_dualVectors_of_ne a.property a'.property (fun h => haa' (Subtype.ext h))
    let m := x+y
    have hma : dotProduct m a.val = 1 := by
      rw [add_dotProduct, dotProduct_comm x a.val, dotProduct_comm y a.val, hax, hay]
      simp
    have hma' : dotProduct m a'.val = 1 := by
      rw [add_dotProduct, dotProduct_comm x a'.val, dotProduct_comm y a'.val, ha'x, ha'y]
      simp
    have hmu : dotProduct m (a.val+a'.val) = 0 := by
      rw [dotProduct_add, hma, hma']
      exact f2_add_self 1
    have htwo : (2 : F2) = 0 := by
      convert f2_add_self (1 : F2) using 1
      ring
    let z := rowReadout m C0 + rowReadout m E
    let z' := rowReadout m C1 + rowReadout m E'
    have he := congrArg (tensorContractU m) (hX.symm.trans hthree)
    rw [hA,hA'] at he
    simp only [tensorContractU_add, tensorContractU_tensorOfU,
      tensorContractU_tensorOfV_eq_outerProduct, hma, hma', hmu] at he
    have hB : B0 + outerProduct b.val z = B1 + outerProduct b'.val z' := by
      ext j k
      have hk := congrFun (congrFun he j) k
      change (1 * B0 j k + b.val j * rowReadout m C0 k) +
        (1 * B1 j k + b'.val j * rowReadout m C1 k) =
        (0 * D j k + b.val j * rowReadout m E k) + b'.val j * rowReadout m E' k at hk
      change B0 j k + b.val j * (rowReadout m C0 k + rowReadout m E k) =
        B1 j k + b'.val j * (rowReadout m C1 k + rowReadout m E' k)
      linear_combination (norm := (ring_nf; simp [htwo])) hk
    refine ⟨B0 + outerProduct b.val z, C0 + outerProduct a.val z,
      C1 + outerProduct a'.val z', ?_, ?_⟩
    · rw [hA]
      ext i j k
      change a.val i * B0 j k + b.val j * C0 i k =
        a.val i * (B0 j k + b.val j * z k) + b.val j * (C0 i k + a.val i * z k)
      ring_nf
      simp [htwo]
    · rw [hB,hA']
      ext i j k
      change a'.val i * B1 j k + b'.val j * C1 i k =
        a'.val i * (B1 j k + b'.val j * z' k) + b'.val j * (C1 i k + a'.val i * z' k)
      ring_nf
      simp [htwo]
  · rintro ⟨B,C,C',hA,hA'⟩
    have hx : X = tensorOfU (a.val+a'.val) B + tensorOfV b.val C + tensorOfV b'.val C' := by
      rw [hX,hA,hA']
      ext i j k
      change (a.val i * B j k + b.val j * C i k) + (a'.val i * B j k + b'.val j * C' i k) =
        (a.val i+a'.val i) * B j k + b.val j * C i k + b'.val j * C' i k
      ring
    unfold tensorCommonPCofactor
    rw [hx]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left ((mem_tensorStrip_row_iff _ _).mpr ⟨_,rfl⟩)
      · exact Submodule.mem_sup_right ((mem_tensorStrip_column_iff _ _).mpr ⟨_,rfl⟩)
    · exact Submodule.mem_sup_right ((mem_tensorStrip_column_iff _ _).mpr ⟨_,rfl⟩)

end Grassmann.BilinearForms
