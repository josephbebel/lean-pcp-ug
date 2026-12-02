import Grassmann.BilinearForms.Fiber.Family.NoncommonAggregate
import Grassmann.BilinearForms.Fiber.Fourier.TensorConditionalCosets

/-! HR3.22a: actual affine cofactor packets and their row-space geometry. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Genuine column tensors whose cofactor R rows lie in E. -/
def tensorCofactorColumnSpace {p q r : ℕ} (b : Fin q → F2)
    (E : Submodule F2 (Fin r → F2)) : Submodule F2 (TensorSpace p q r) where
  carrier := {T | ∃ C : MatrixSpace p r, (∀ i, C i ∈ E) ∧ T = tensorOfV b C}
  zero_mem' := ⟨0, fun _ => E.zero_mem, by ext i j k; simp [tensorOfV]⟩
  add_mem' := by
    rintro T T' ⟨C,hC,rfl⟩ ⟨C',hC',rfl⟩
    refine ⟨C+C', fun i => E.add_mem (hC i) (hC' i), ?_⟩
    ext i j k
    change b j * C i k + b j * C' i k = b j * (C i k+C' i k)
    ring
  smul_mem' := by
    rintro c T ⟨C,hC,rfl⟩
    refine ⟨c • C, fun i => E.smul_mem c (hC i), ?_⟩
    ext i j k
    change c * (b j * C i k) = b j * (c * C i k)
    ring

/-- The row-constrained packet direction is contained in the original
complete column frequency space. -/
theorem tensorCofactorColumnSpace_le_column {p q r : ℕ} (b : Fin q → F2)
    (E : Submodule F2 (Fin r → F2)) :
    tensorCofactorColumnSpace (p := p) b E ≤ tensorStrip 0 b := by
  rintro T ⟨C,_,rfl⟩
  exact (mem_tensorStrip_column_iff _ _).mpr ⟨C,rfl⟩

/-- Rank-five cofactor centers belong to distinct affine H packets. -/
theorem tensorCofactorCenters_add_not_mem {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5) (a a' : Fin p → F2) (haa' : a ≠ a')
    (b : Fin q → F2) (E : Submodule F2 (Fin r → F2)) :
    tensorOfU a B + tensorOfU a' B ∉ tensorCofactorColumnSpace b E := by
  rintro ⟨C,_,hC⟩
  have hu : a+a' ≠ 0 := by
    intro h
    apply haa'
    funext i
    exact (f2_add_eq_zero_iff_eq _ _).mp (congrFun h i)
  obtain ⟨i,hi⟩ := exists_apply_eq_one_of_ne_zero hu
  have he : B = outerProduct b (C i) := by
    ext j k
    have h := congrArg (fun T : TensorSpace p q r => T i j k) hC
    change a i * B j k + a' i * B j k = b j * C i k at h
    change (a i+a' i)=1 at hi
    change B j k = b j * C i k
    calc
      B j k = (a i+a' i) * B j k := by rw [hi,one_mul]
      _ = _ := by linear_combination h
  have hr := rank_outerProduct_le_one b (C i)
  rw [← he,hB] at hr
  omega

/-- On high-R-rank inputs, the actual affine column packet is precisely
the row-matched cofactor frequency set. -/
theorem tensorCofactorColumnSpace_mem_iff_rowMatched {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5) (a : NonzeroVector p) (b : NonzeroVector q)
    (A : TensorSpace p q r) (hRA : 5 ≤ (tensorFlattenUV p q r A).rank) :
    A + tensorOfU a.val B ∈ tensorCofactorColumnSpace b.val
      (Submodule.span F2 (Set.range B.row)) ↔
    (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) =
        Submodule.span F2 (Set.range B.row) := by
  let E := Submodule.span F2 (Set.range B.row)
  have htwo : (2 : F2) = 0 := by
    convert f2_add_self (1 : F2) using 1
    ring
  constructor
  · rintro ⟨C,hC,hA⟩
    have hx : A = tensorOfU a.val B + tensorOfV b.val C := by
      ext i j k
      have h := congrArg (fun T : TensorSpace p q r => T i j k) hA
      change A i j k + a.val i * B j k = b.val j * C i k at h
      change A i j k = a.val i * B j k + b.val j * C i k
      linear_combination (norm := (ring_nf; simp [htwo])) h
    refine ⟨⟨C,hx⟩,?_⟩
    have hle : Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) ≤ E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨ij,rfl⟩
      let i := (finProdFinEquiv.symm ij).1
      let j := (finProdFinEquiv.symm ij).2
      have he : (tensorFlattenUV p q r A).row ij = a.val i • B.row j + b.val j • C i := by
        rw [hx]
        rfl
      rw [he]
      exact E.add_mem (E.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)) (E.smul_mem _ (hC i))
    apply Submodule.eq_of_le_of_finrank_le hle
    change Module.finrank F2 (Submodule.span F2 (Set.range B.row)) ≤ _
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row,hB]
    exact hRA
  · rintro ⟨⟨C,hA⟩,hrows⟩
    obtain ⟨j,hj⟩ := exists_apply_eq_one_of_ne_zero b.property
    have hC (i) : C i ∈ E := by
      have hAmem : A i j ∈ E := by
        change A i j ∈ Submodule.span F2 (Set.range B.row)
        rw [← hrows]
        apply Submodule.subset_span
        refine ⟨finProdFinEquiv (i,j), ?_⟩
        funext k
        simp [Matrix.row, tensorFlattenUV_apply]
      have he : C i = A i j - a.val i • B.row j := by
        rw [hA]
        ext k
        change C i k = (a.val i * B j k + b.val j * C i k) - a.val i * B j k
        rw [hj,one_mul]
        ring
      rw [he]
      exact E.sub_mem hAmem (E.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
    refine ⟨C,hC,?_⟩
    rw [hA]
    ext i j k
    change (a.val i * B j k + b.val j * C i k) + a.val i * B j k = b.val j * C i k
    ring_nf
    simp [htwo]

/-- Exact Fourier restriction to a full affine frequency coset. -/
theorem tensorFourierCoeff_frequencyCosetComponent {p q r : ℕ}
    (H : Submodule F2 (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (center A : TensorSpace p q r) :
    tensorFourierCoeff (tensorFrequencyCosetComponent H f center) A =
      if A + center ∈ H then tensorFourierCoeff f A else 0 := by
  have hself (T : TensorSpace p q r) : T+T=0 := by ext i j k; exact f2_add_self _
  have hchar (D : TensorSpace p q r) : tensorFourierCoeff (tensorCharacter D) A = if D=A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  unfold tensorFrequencyCosetComponent
  rw [tensorFourierCoeff_sum]
  simp only [tensorFourierCoeff_const_mul,hchar]
  by_cases hA : A+center ∈ H
  · rw [ite_eq_left hA]
    let h : H := ⟨A+center,hA⟩
    have he : center+h.val=A := by
      change center+(A+center)=A
      rw [add_left_comm, hself,add_zero]
    rw [Finset.sum_eq_single h]
    · rw [he]
      simp
    · intro d _ hdh
      have hn : center+d.val ≠ A := by
        intro hh
        apply hdh
        apply Subtype.ext
        have hd : d.val = A+center := by
          rw [← hh,add_right_comm,hself,zero_add]
        exact hd
      simp [hn]
    · simp
  · rw [ite_eq_right hA]
    apply Finset.sum_eq_zero
    intro d _
    have hn : center+d.val ≠ A := by
      intro hh
      apply hA
      have he : A+center=d.val := by rw [← hh,add_right_comm,hself,zero_add]
      rw [he]
      exact d.property
    simp [hn]

/-- The actual softened affine packet is exactly the row-matched part of
the softened centered strip, including its original signed coefficient. -/
theorem tensorFourierCoeff_cofactorPacket {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5)
    (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorFrequencyCosetComponent
      (tensorCofactorColumnSpace b.val (Submodule.span F2 (Set.range B.row)))
      (softTensorProjection Finset.univ f) (tensorOfU a.val B)) A =
      if (∃ C, A = tensorOfU a.val B + tensorOfV b.val C) ∧
          Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) =
            Submodule.span F2 (Set.range B.row) then
        tensorFourierCoeff (softTensorProjection Finset.univ
          (tensorCenteredStripProjection a b f)) A else 0 := by
  rw [tensorFourierCoeff_frequencyCosetComponent]
  by_cases hc : tensorFourierCoeff (softTensorProjection Finset.univ f) A = 0
  · have hz : tensorFourierCoeff (softTensorProjection Finset.univ
        (tensorCenteredStripProjection a b f)) A = 0 := by
      rw [tensorFourierCoeff_softTensorProjection_univ] at hc ⊢
      rw [tensorFourierCoeff_centeredStrip]
      split_ifs <;> simp [hc]
    simp [hc, hz]
  · have hm : tensorSoftMultiplier A ≠ 0 := by
      rw [tensorFourierCoeff_softTensorProjection_univ] at hc
      exact (mul_ne_zero_iff.mp hc).1
    have hR : 5 ≤ (tensorFlattenUV p q r A).rank := by
      by_contra hn
      apply hm
      exact tensorSoftMultiplier_low A (Or.inr (Or.inr (by omega)))
    have hnU : A ∉ tensorStrip a.val 0 := by
      rintro h
      obtain ⟨D, rfl⟩ := (mem_tensorStrip_row_iff _ _).mp h
      apply hm
      apply tensorSoftMultiplier_low
      left
      rw [tensorFlattenU_tensorOfU]
      exact (rank_outerProduct_le_one _ _).trans (by omega)
    have hnV : A ∉ tensorStrip 0 b.val := by
      rintro h
      obtain ⟨D, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp h
      apply hm
      apply tensorSoftMultiplier_low
      right; left
      rw [tensorFlattenV_tensorOfV]
      exact (rank_outerProduct_le_one _ _).trans (by omega)
    rw [tensorCofactorColumnSpace_mem_iff_rowMatched B hB a b A hR]
    split_ifs with hg
    · have hstrip : A ∈ tensorStrip a.val b.val := by
        obtain ⟨C, hA⟩ := hg.1
        exact ⟨B, C, hA⟩
      rw [tensorFourierCoeff_softTensorProjection_univ,
        tensorFourierCoeff_softTensorProjection_univ,
        tensorFourierCoeff_centeredStrip, tensorStrip_sup_axes]
      simp [hstrip, hnU, hnV]
    · rfl

end Grassmann.BilinearForms
