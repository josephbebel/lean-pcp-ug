import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorGauge

/-! HR3.20: uniqueness of a P cofactor shared by two distinct column strips. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical

/-- Two actual cofactor gauges cannot change a shared cofactor when their
nonzero column directions are distinct. -/
theorem tensor_sharedPCofactor_unique {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q) (hbb' : b ≠ b')
    (B D : MatrixSpace q r) (C E C' E' : MatrixSpace p r)
    (h : tensorOfU a.val B + tensorOfV b.val C =
      tensorOfU a.val D + tensorOfV b.val E)
    (h' : tensorOfU a'.val B + tensorOfV b'.val C' =
      tensorOfU a'.val D + tensorOfV b'.val E') : B = D := by
  obtain ⟨z, hz, _⟩ := tensorStrip_cofactor_gauge a b B D C E h
  obtain ⟨z', hz', _⟩ := tensorStrip_cofactor_gauge a' b' B D C' E' h'
  have he : outerProduct b.val z = outerProduct b'.val z' :=
    add_left_cancel (hz.1.symm.trans hz'.1)
  obtain ⟨v, _, hb, hb', _, _⟩ :=
    exists_dualVectors_of_ne b.property b'.property (fun h => hbb' (Subtype.ext h))
  have hr := congrArg (rowReadout v) he
  rw [rowReadout_outerProduct, rowReadout_outerProduct,
    dotProduct_comm v b.val, dotProduct_comm v b'.val, hb, hb'] at hr
  have hz0 : z = 0 := by
    funext k
    have hk := congrFun hr k
    change 1 * z k = 0 * z' k at hk
    simp only [one_mul, zero_mul] at hk
    exact hk
  rw [hz.1, hz0]
  ext j k
  simp

end Grassmann.BilinearForms
