import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorGauge
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorSaturation

/-! Joint incidence of shared P cofactors across guarded partners. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Evaluation at one nonzero pivot injects all row-restricted cofactors of
one actual strip input into the row space. -/
theorem tensorStrip_cofactors_rowSpace_card_le {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r)
    (E : Submodule F2 (Fin r → F2)) :
    (Finset.univ.filter fun B : MatrixSpace q r =>
      (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range B.row) ≤ E).card ≤ 2 ^ Module.finrank F2 E := by
  let T := Finset.univ.filter fun B : MatrixSpace q r =>
    (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
    Submodule.span F2 (Set.range B.row) ≤ E
  obtain ⟨j, hj⟩ := exists_apply_eq_one_of_ne_zero b.property
  let encode (B : T) : E := ⟨B.val j,
    (Finset.mem_filter.mp B.property).2.2 (Submodule.subset_span ⟨j, rfl⟩)⟩
  have hinj : Function.Injective encode := by
    intro B B' he
    obtain ⟨C, hC⟩ := (Finset.mem_filter.mp B.property).2.1
    obtain ⟨C', hC'⟩ := (Finset.mem_filter.mp B'.property).2.1
    obtain ⟨z, hz, _⟩ := tensorStrip_cofactor_gauge a b B.val B'.val C C' (hC.symm.trans hC')
    have hrow : B.val j = B'.val j := congrArg Subtype.val he
    have hz0 : z = 0 := by
      funext k
      have hh := congrFun hrow k
      rw [hz.1] at hh
      change B.val j k = B.val j k + b.val j * z k at hh
      rw [hj, one_mul] at hh
      exact (add_left_cancel (show B.val j k + z k = B.val j k + 0 by simp [hh.symm]))
    apply Subtype.ext
    rw [hz.1, hz0]
    ext i k
    simp
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := F2)] at hc
  exact hc

/-- All literally shared P cofactors of one input across all distinct
high-rank partners and all three-dimensional R-window kernels. -/
def tensorSharedPCofactorsInRWindows {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) :
    Finset (MatrixSpace q r) :=
  Finset.univ.filter fun B =>
    ∃ (a' : NonzeroVector p) (b' : NonzeroVector q) (A' : TensorSpace p q r)
      (C C' : MatrixSpace p r) (L : (Fin r → F2) →ₗ[F2] (Fin r → F2)),
      a ≠ a' ∧ b ≠ b' ∧
      A = tensorOfU a.val B + tensorOfV b.val C ∧
      A' = tensorOfU a'.val B + tensorOfV b'.val C' ∧
      5 ≤ (tensorFlattenUV p q r A').rank ∧
      Module.finrank F2 (LinearMap.ker L) = 3 ∧
      ∀ i j, L (A i j + A' i j) = 0

/-- The cofactor degree is at most32 jointly over every permitted partner
and window. The partner's first factor is not asserted to have bounded degree. -/
theorem tensorSharedPCofactorsInRWindows_card_le {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r)
    (hR : 5 ≤ (tensorFlattenUV p q r A).rank)
    (hQ : 5 ≤ (tensorFlattenV p q r A).rank) :
    (tensorSharedPCofactorsInRWindows a b A).card ≤ 32 := by
  let E := Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)
  let T := tensorSharedPCofactorsInRWindows a b A
  have hrow (B) (hB : B ∈ T) :
      (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range B.row) ≤ E ∧ Module.finrank F2 E = 5 := by
    obtain ⟨a', b', A', C, C', L, haa', hbb', hA, hA', hR', hker, hwindow⟩ :=
      (Finset.mem_filter.mp hB).2
    have hs := tensor_sharedCofactor_RWindow_saturation a a' b b' haa' hbb'
      A A' B C C' hA hA' L hker hwindow hR hR' hQ
    have hinput := tensor_distinctStrip_RWindow_saturation a a' b b' haa' hbb'
      A A' ⟨B, C, hA⟩ ⟨B, C', hA'⟩ L hker hwindow hR
    refine ⟨⟨C, hA⟩, ?_, ?_⟩
    · exact le_of_eq hs.2.1
    · rw [Matrix.rank_eq_finrank_span_row] at hinput
      exact hinput.1
  by_cases hempty : T = ∅
  · change T.card ≤ 32
    simp [hempty]
  obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hdim := (hrow B hB).2.2
  have hsub : T ⊆ Finset.univ.filter (fun B : MatrixSpace q r =>
      (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range B.row) ≤ E) := by
    intro B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrow B hB).1, (hrow B hB).2.1⟩
  have hc := (Finset.card_le_card hsub).trans (tensorStrip_cofactors_rowSpace_card_le a b A E)
  rw [hdim] at hc
  exact hc

end Grassmann.BilinearForms
