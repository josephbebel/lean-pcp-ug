import Grassmann.BilinearForms.Fiber.Strip.CenteredStripGeometry

/-! Exact affine gauge between two representations in one fixed strip. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical

/-- The only ambiguity of both cofactors is their common, unique R gauge. -/
theorem tensorStrip_cofactor_gauge {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q)
    (B B' : MatrixSpace q r) (C C' : MatrixSpace p r)
    (h : tensorOfU a.val B + tensorOfV b.val C =
      tensorOfU a.val B' + tensorOfV b.val C') :
    ∃! z : Fin r → F2,
      B' = B + outerProduct b.val z ∧ C' = C + outerProduct a.val z := by
  obtain ⟨i, hi⟩ := exists_apply_eq_one_of_ne_zero a.property
  obtain ⟨j, hj⟩ := exists_apply_eq_one_of_ne_zero b.property
  have htwo : (2 : F2) = 0 := by
    convert f2_add_self (1 : F2) using 1
    ring
  let z : Fin r → F2 := C i + C' i
  have hB : B' = B + outerProduct b.val z := by
    ext l k
    have he := congrArg (fun A : TensorSpace p q r => A i l k) h
    change a.val i * B l k + b.val l * C i k =
      a.val i * B' l k + b.val l * C' i k at he
    rw [hi, one_mul, one_mul] at he
    change B' l k = B l k + b.val l * (C i k + C' i k)
    linear_combination (norm := (ring_nf; simp [htwo])) -he
  have hC : C' = C + outerProduct a.val z := by
    ext l k
    have he := congrArg (fun A : TensorSpace p q r => A l j k) h
    change a.val l * B j k + b.val j * C l k =
      a.val l * B' j k + b.val j * C' l k at he
    rw [hj, one_mul, one_mul, hB] at he
    change a.val l * B j k + C l k =
      a.val l * (B j k + b.val j * z k) + C' l k at he
    rw [hj, one_mul] at he
    change C' l k = C l k + a.val l * z k
    linear_combination (norm := (ring_nf; simp [htwo])) -he
  refine ⟨z, ⟨hB, hC⟩, ?_⟩
  intro w hw
  funext k
  have he := congrArg (fun M : MatrixSpace q r => M j k) (hw.1.symm.trans hB)
  change B j k + b.val j * w k = B j k + b.val j * z k at he
  rw [hj, one_mul, one_mul] at he
  exact add_left_cancel he

end Grassmann.BilinearForms
