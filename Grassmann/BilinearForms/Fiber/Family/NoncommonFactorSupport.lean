import Grassmann.BilinearForms.Fiber.Fourier.OutputFactorRank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! HR3.9: noncommon cofactors force factors into the actual output support. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- A common P cofactor is the actual three-slice output frequency space. -/
def tensorCommonPCofactor {p q r : ℕ} (X : TensorSpace p q r)
    (a a' : Fin p → F2) (b b' : Fin q → F2) : Prop :=
  X ∈ (tensorStrip (a + a') 0 ⊔ tensorStrip 0 b) ⊔ tensorStrip 0 b'

/-- A common Q cofactor is the symmetric actual three-slice output space. -/
def tensorCommonQCofactor {p q r : ℕ} (X : TensorSpace p q r)
    (a a' : Fin p → F2) (b b' : Fin q → F2) : Prop :=
  X ∈ (tensorStrip a 0 ⊔ tensorStrip a' 0) ⊔ tensorStrip 0 (b + b')

/-- A literal row expansion through two vectors has matrix rank at most two. -/
theorem matrix_rank_le_two_of_row_expansion {m n : ℕ}
    (M : MatrixSpace m n) (u v : Fin n → F2) (c d : Fin m → F2)
    (h : ∀ i, M i = c i • u + d i • v) : M.rank ≤ 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  let E := Submodule.span F2 ({u,v} : Set (Fin n → F2))
  have hle : Submodule.span F2 (Set.range M.row) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Matrix.row_apply', h]
    exact E.add_mem (E.smul_mem _ (Submodule.subset_span (by simp)))
      (E.smul_mem _ (Submodule.subset_span (by simp)))
  apply (Submodule.finrank_mono hle).trans
  have hc := finrank_span_finset_le_card (R := F2) ({u,v} : Finset (Fin n → F2))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hc
  exact hc.trans Finset.card_le_two

/-- A first factor outside the output P-space either forces a low-Q-rank
input or places the complete output in the actual common-P three-slice space. -/
theorem tensor_factor_mem_or_low_rank_or_commonP {p q r : ℕ}
    (a a' : Fin p → F2) (b b' : Fin q → F2) (A A' X : TensorSpace p q r)
    (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b') (hX : X = A + A') :
    a ∈ tensorPModeSpace X ∨ (tensorFlattenV p q r A).rank ≤ 2 ∨
      tensorCommonPCofactor X a a' b b' := by
  by_cases ha : a ∈ tensorPModeSpace X
  · exact Or.inl ha
  obtain ⟨phi, hphi, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hpa : phi a = 1 := by
    rcases f2_eq_zero_or_one (phi a) with h | h
    · exact False.elim (hphi h)
    · exact h
  obtain ⟨B, D, hA⟩ := hA
  obtain ⟨B', D', hA'⟩ := hA'
  let v : Fin r → F2 := fun k => phi (fun i => D i k)
  let v' : Fin r → F2 := fun k => phi (fun i => D' i k)
  have hlin (j : Fin q) (k : Fin r) :
      B j k + b j * v k + B' j k * phi a' + b' j * v' k = 0 := by
    have hmem : (fun i => X i j k) ∈ tensorPModeSpace X := by
      apply Submodule.subset_span
      refine ⟨finProdFinEquiv (j,k), ?_⟩
      funext i
      change X i (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = X i j k
      rw [Equiv.symm_apply_apply]
    have hz : phi (fun i => X i j k) = 0 := by
      have hm : phi (fun i => X i j k) ∈ (tensorPModeSpace X).map phi :=
        ⟨_, hmem, rfl⟩
      rw [hzero] at hm
      exact hm
    have he : (fun i => X i j k) =
        B j k • a + b j • (fun i => D i k) +
        B' j k • a' + b' j • (fun i => D' i k) := by
      rw [hX, hA, hA']
      funext i
      simp only [Pi.add_apply, tensorOfU, tensorOfV, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hpa] at hz
    change B j k * 1 + b j * v k + B' j k * phi a' + b' j * v' k = 0 at hz
    simp only [mul_one] at hz
    exact hz
  have hB (j : Fin q) (k : Fin r) :
      B j k = b j * v k + B' j k * phi a' + b' j * v' k := by
    apply (f2_add_eq_zero_iff_eq _ _).mp
    have h := hlin j k
    simp only [add_assoc] at h ⊢
    exact h
  rcases f2_eq_zero_or_one (phi a') with hp | hp
  · apply Or.inr ∘ Or.inl
    let U : MatrixSpace p r := D + outerProduct a v
    let V : MatrixSpace p r := outerProduct a v'
    apply matrix_rank_le_two_of_row_expansion _ (matrixVectorEquiv p r U)
      (matrixVectorEquiv p r V) b b'
    intro j
    funext ik
    let i := (finProdFinEquiv.symm ik).1
    let k := (finProdFinEquiv.symm ik).2
    have hb := hB j k
    rw [hp, mul_zero, add_zero] at hb
    rw [hA]
    change a i * B j k + b j * D i k =
      b j * (D i k + a i * v k) + b' j * (a i * v' k)
    rw [hb]
    ring
  · apply Or.inr ∘ Or.inr
    have hx : X = tensorOfU (a+a') B' +
        tensorOfV b (D + outerProduct a v) + tensorOfV b' (D' + outerProduct a v') := by
      rw [hX, hA, hA']
      ext i j k
      have hb := hB j k
      rw [hp, mul_one] at hb
      change (a i * B j k + b j * D i k) + (a' i * B' j k + b' j * D' i k) =
        (a i + a' i) * B' j k + b j * (D i k + a i * v k) +
          b' j * (D' i k + a i * v' k)
      rw [hb]
      ring
    rw [hx]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left ((mem_tensorStrip_row_iff _ _).mpr ⟨B', rfl⟩)
      · exact Submodule.mem_sup_right ((mem_tensorStrip_column_iff _ _).mpr ⟨_, rfl⟩)
    · exact Submodule.mem_sup_right ((mem_tensorStrip_column_iff _ _).mpr ⟨_, rfl⟩)

/-- HR3.9: failure of the actual common-P flag forces both first factors
into the P coefficient space of the complete output. -/
theorem tensor_not_commonP_factors_mem {p q r : ℕ}
    (a a' : Fin p → F2) (b b' : Fin q → F2) (A A' X : TensorSpace p q r)
    (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b') (hX : X = A + A')
    (hhigh : 2 < (tensorFlattenV p q r A).rank)
    (hhigh' : 2 < (tensorFlattenV p q r A').rank)
    (hnot : ¬ tensorCommonPCofactor X a a' b b') :
    a ∈ tensorPModeSpace X ∧ a' ∈ tensorPModeSpace X := by
  have ha := tensor_factor_mem_or_low_rank_or_commonP a a' b b' A A' X hA hA' hX
  have hX' : X = A' + A := hX.trans (add_comm _ _)
  have ha' := tensor_factor_mem_or_low_rank_or_commonP a' a b' b A' A X hA' hA hX'
  have hn' : ¬ tensorCommonPCofactor X a' a b' b := by
    intro hh
    apply hnot
    unfold tensorCommonPCofactor at hh ⊢
    have he : (tensorStrip (r := r) (a' + a) 0 ⊔ tensorStrip 0 b') ⊔ tensorStrip 0 b =
        (tensorStrip (a + a') 0 ⊔ tensorStrip 0 b) ⊔ tensorStrip 0 b' := by
      rw [add_comm a' a]
      ac_rfl
    rw [he] at hh
    exact hh
  constructor
  · rcases ha with ha | hl | hc
    · exact ha
    · exact False.elim (Nat.not_le.mpr hhigh hl)
    · exact False.elim (hnot hc)
  · rcases ha' with ha' | hl | hc
    · exact ha'
    · exact False.elim (Nat.not_le.mpr hhigh' hl)
    · exact False.elim (hn' hc)

/-- HR3.9 on the other cut, obtained by exchanging the actual P and Q tensor
coordinates, not by assuming a factor-space transport. -/
theorem tensor_not_commonQ_factors_mem {p q r : ℕ}
    (a a' : Fin p → F2) (b b' : Fin q → F2) (A A' X : TensorSpace p q r)
    (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b') (hX : X = A + A')
    (hhigh : 2 < (tensorFlattenU p q r A).rank)
    (hhigh' : 2 < (tensorFlattenU p q r A').rank)
    (hnot : ¬ tensorCommonQCofactor X a a' b b') :
    b ∈ tensorQModeSpace X ∧ b' ∈ tensorQModeSpace X := by
  let swap (T : TensorSpace p q r) : TensorSpace q p r := fun j i k => T i j k
  have hs (u : Fin p → F2) (v : Fin q → F2) (T : TensorSpace p q r)
      (hT : T ∈ tensorStrip u v) : swap T ∈ tensorStrip v u := by
    obtain ⟨B,D,rfl⟩ := hT
    refine ⟨D,B,?_⟩
    ext j i k
    change u i * B j k + v j * D i k = v j * D i k + u i * B j k
    ring
  have hswap : swap X = swap A + swap A' := by rw [hX]; rfl
  have hn : ¬ tensorCommonPCofactor (swap X) b b' a a' := by
    intro h
    unfold tensorCommonPCofactor at h
    obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp h
    obtain ⟨U, hU, V, hV, hUV⟩ := Submodule.mem_sup.mp hY
    obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp hU
    obtain ⟨D, hD⟩ := (mem_tensorStrip_column_iff _ _).mp hV
    obtain ⟨D', hD'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
    have hx : X = (tensorOfU a D + tensorOfU a' D') + tensorOfV (b+b') B := by
      ext i j k
      have he := congrFun (congrFun (congrFun hYZ j) i) k
      rw [← hUV, hB, hD, hD'] at he
      change ((b j + b' j) * B i k + a i * D j k) + a' i * D' j k = X i j k at he
      change X i j k = (a i * D j k + a' i * D' j k) + (b j + b' j) * B i k
      linear_combination -he
    apply hnot
    unfold tensorCommonQCofactor
    rw [hx]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left ((mem_tensorStrip_row_iff _ _).mpr ⟨_, rfl⟩)
      · exact Submodule.mem_sup_right ((mem_tensorStrip_row_iff _ _).mpr ⟨_, rfl⟩)
    · exact Submodule.mem_sup_right ((mem_tensorStrip_column_iff _ _).mpr ⟨_, rfl⟩)
  exact tensor_not_commonP_factors_mem b b' a a' (swap A) (swap A') (swap X)
    (hs _ _ _ hA) (hs _ _ _ hA') hswap hhigh hhigh' hn

end Grassmann.BilinearForms
