import Grassmann.BilinearForms.Fiber.Fourier.OutputFactorRank

/-! Theorem 3.1: repeated-factor transverse rank separation on literal tensors. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The P support of one mixed strip representation is contained in its
singleton P direction plus the P column space of the Q cofactor. -/
theorem tensorStrip_rankP_le_cofactor_rank_add_one {p q r : ℕ}
    (a : NonzeroVector p) (b : Fin q → F2) (B : MatrixSpace q r) (C : MatrixSpace p r) :
    (tensorFlattenU p q r (tensorOfU a.val B + tensorOfV b C)).rank ≤ C.rank + 1 := by
  let U := Submodule.span F2 ({a.val} : Set (Fin p → F2))
  let V := Submodule.span F2 (Set.range C.col)
  have hle : tensorPModeSpace (tensorOfU a.val B + tensorOfV b C) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨jk,rfl⟩
    let j := (finProdFinEquiv.symm jk).1
    let k := (finProdFinEquiv.symm jk).2
    have he : (tensorFlattenU p q r (tensorOfU a.val B + tensorOfV b C)).col jk =
        B j k • a.val + b j • C.col k := by
      ext i
      change a.val i * B j k + b j * C i k = B j k * a.val i + b j * C i k
      ring
    rw [he]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (U.smul_mem _ (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_right (V.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩))
  have hdim := Submodule.finrank_mono hle
  have hsum := Submodule.finrank_add_le_finrank_add_finrank U V
  have hU : Module.finrank F2 U = 1 := finrank_span_singleton a.property
  have hV : Module.finrank F2 V = C.rank := C.rank_eq_finrank_span_cols.symm
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank F2 (tensorPModeSpace _) ≤ _
  omega

/-- Every R row of a Q contraction is a linear combination of actual
output R rows; its matrix rank therefore cannot exceed the output R rank. -/
theorem tensorContractV_rank_le_rankR {p q r : ℕ}
    (v : Fin q → F2) (X : TensorSpace p q r) :
    (tensorContractV v X).rank ≤ (tensorFlattenUV p q r X).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : (tensorContractV v X).row i =
      ∑ j : Fin q, v j • (tensorFlattenUV p q r X).row (finProdFinEquiv (i,j)) := by
    ext k
    simp [tensorContractV, tensorFlattenUV_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))

/-- The repeated-P case of Theorem3.1. The cofactor supported on the
output R space is constructed by a separating Q contraction. -/
theorem tensorStrip_same_left_rankP_le {p q r : ℕ}
    (a : NonzeroVector p) (b b' : NonzeroVector q) (hbb : b ≠ b')
    (A A' : TensorSpace p q r) (hA : A ∈ tensorStrip a.val b.val)
    (hA' : A' ∈ tensorStrip a.val b'.val) :
    (tensorFlattenU p q r A).rank ≤ (tensorFlattenUV p q r (A + A')).rank + 1 := by
  obtain ⟨B,C,hA⟩ := hA
  obtain ⟨B',C',hA'⟩ := hA'
  obtain ⟨v,_,hb,hb',_,_⟩ := exists_dualVectors_of_ne b.property b'.property
    (fun he => hbb (Subtype.ext he))
  let z := rowReadout v B + rowReadout v B'
  let D := tensorContractV v (A + A')
  have hD : D = C + outerProduct a.val z := by
    dsimp only [D]
    rw [hA,hA',tensorContractV_add,tensorContractV_add,tensorContractV_add,
      tensorContractV_tensorOfU_eq_outerProduct,tensorContractV_tensorOfU_eq_outerProduct,
      tensorContractV_tensorOfV,tensorContractV_tensorOfV,
      dotProduct_comm v b.val,dotProduct_comm v b'.val,hb,hb']
    ext i k
    change (a.val i * rowReadout v B k + 1 * C i k) +
        (a.val i * rowReadout v B' k + 0 * C' i k) =
      C i k + a.val i * (rowReadout v B k + rowReadout v B' k)
    ring
  have htwo : (2 : F2) = 0 := by
    convert f2_add_self (1 : F2) using 1
    ring
  have hrepr : A = tensorOfU a.val (B + outerProduct b.val z) + tensorOfV b.val D := by
    rw [hA,hD]
    ext i j k
    change a.val i * B j k + b.val j * C i k =
      a.val i * (B j k + b.val j * z k) + b.val j * (C i k + a.val i * z k)
    ring_nf
    simp [htwo]
  have hdim := tensorStrip_rankP_le_cofactor_rank_add_one a b.val (B + outerProduct b.val z) D
  rw [← hrepr] at hdim
  have hrank := tensorContractV_rank_le_rankR v (A + A')
  exact hdim.trans (Nat.add_le_add_right hrank 1)

/-- The repeated-Q case of Theorem3.1, by exchanging the actual P and Q
coordinates and preserving the entire set of R rows. -/
theorem tensorStrip_same_right_rankQ_le {p q r : ℕ}
    (a a' : NonzeroVector p) (b : NonzeroVector q) (haa : a ≠ a')
    (A A' : TensorSpace p q r) (hA : A ∈ tensorStrip a.val b.val)
    (hA' : A' ∈ tensorStrip a'.val b.val) :
    (tensorFlattenV p q r A).rank ≤ (tensorFlattenUV p q r (A + A')).rank + 1 := by
  let swap (T : TensorSpace p q r) : TensorSpace q p r := fun j i k => T i j k
  have hswap (u : Fin p → F2) (v : Fin q → F2) (T : TensorSpace p q r)
      (hT : T ∈ tensorStrip u v) : swap T ∈ tensorStrip v u := by
    obtain ⟨B,C,hT⟩ := hT
    refine ⟨C,B,?_⟩
    rw [hT]
    ext j i k
    change u i * B j k + v j * C i k = v j * C i k + u i * B j k
    ring
  have h := tensorStrip_same_left_rankP_le b a a' haa (swap A) (swap A')
    (hswap _ _ _ hA) (hswap _ _ _ hA')
  have hrows : Set.range (tensorFlattenUV q p r (swap A + swap A')).row =
      Set.range (tensorFlattenUV p q r (A + A')).row := by
    ext w
    constructor
    · rintro ⟨ji,rfl⟩
      refine ⟨finProdFinEquiv ((finProdFinEquiv.symm ji).2,(finProdFinEquiv.symm ji).1),?_⟩
      ext k
      simp [tensorFlattenUV_apply,swap]
    · rintro ⟨ij,rfl⟩
      refine ⟨finProdFinEquiv ((finProdFinEquiv.symm ij).2,(finProdFinEquiv.symm ij).1),?_⟩
      ext k
      simp [tensorFlattenUV_apply,swap]
  have hrank : (tensorFlattenUV q p r (swap A + swap A')).rank =
      (tensorFlattenUV p q r (A + A')).rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hrows]
  rw [hrank] at h
  exact h

end Grassmann.BilinearForms
