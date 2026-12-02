import Grassmann.Pseudorandom.Eq29.Fourier.KernelEquiv

/-!
# Equation (29): the source kernel is parametrized by eleven blocks

In Section 7 of Khot–Minzer–Safra (ECCC TR18-006), the zero-sum kernel of the four cleared
Fourier source maps of equation (29) is parametrized by the eleven free blocks displayed in the
paper. This file shows that the coordinate equations of the kernel reconstruct every source
tuple in it from the blocks read by `productOfKSourceFour`, assembles the equivalence
`eq29PaperProductEquivKSourceKernel`, and reindexes finite sums over the kernel by it.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- For a source tuple in the zero-sum kernel, rebuilding the four sources from the eleven
blocks read by `productOfKSourceFour` returns the original tuple. -/
theorem Eq29.PaperFrequency.kSourceFourOfProduct_productOfKSourceFour
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1)
    (hzero : ∀ i,
      dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) source.1 i +
          dualFrequencyAction
              (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.1 i +
        dualFrequencyAction
              (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.1 i +
          dualFrequencyAction
              (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.2 i = 0) :
    Eq29.PaperFrequency.kSourceFourOfProduct
        (Eq29.PaperFrequency.productOfKSourceFour source) =
      source := by
  have eqOfAddEqZero : ∀ a b : V, a + b = 0 → a = b := by
    intro a b h
    have h' := congrArg (fun x => a + x) h
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add, add_zero] at h'
    exact h'.symm
  have hSigma1 := eq29PaperKSourceKernel_sigma1_relations source hzero
  have hY4 : ∀ i, source.2.2.2 (eq29ClearedK4_Y2 i) =
      source.1 (eq29ClearedK1_Y2 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inl (cleanKAYZ_Y2Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_Y2Index, add_self_eq_zero_of_f2, add_comm] using h
  have hY3 : ∀ i, source.2.2.1 (eq29ClearedK3_A2 i) =
      source.1 (eq29ClearedK1_Y2 i) := by
    intro i
    calc
      source.2.2.1 (eq29ClearedK3_A2 i) =
          source.2.2.2 (eq29ClearedK4_Y2 i) := by
        apply eqOfAddEqZero
        have h := hzero (Sum.inl (cleanKAYZ_A2Index i))
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
          cleanKAYZ_A2Index, add_self_eq_zero_of_f2] using h
      _ = source.1 (eq29ClearedK1_Y2 i) := hY4 i
  have hZ4 : ∀ i, source.2.2.2 (eq29ClearedK4_Z3 i) =
      source.2.1 (eq29ClearedK2_Z3 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inl (cleanKAYZ_Z3Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_Z3Index, add_self_eq_zero_of_f2, add_comm] using h
  have hZ3 : ∀ i, source.2.2.1 (eq29ClearedK3_A3 i) =
      source.2.1 (eq29ClearedK2_Z3 i) := by
    intro i
    calc
      source.2.2.1 (eq29ClearedK3_A3 i) =
          source.2.2.2 (eq29ClearedK4_Z3 i) := by
        apply eqOfAddEqZero
        have h := hzero (Sum.inl (cleanKAYZ_A3Index i))
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
          cleanKAYZ_A3Index, add_self_eq_zero_of_f2] using h
      _ = source.2.1 (eq29ClearedK2_Z3 i) := hZ4 i
  have hB4 : ∀ i, source.2.2.2 (eq29ClearedK4_B4 i) =
      source.2.2.1 (eq29ClearedK3_A4 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inl (cleanKAYZ_A4Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_A4Index, add_self_eq_zero_of_f2, add_comm] using h
  have hY54 : ∀ i, source.2.2.2 (eq29ClearedK4_P5 i) =
      source.1 (eq29ClearedK1_Y5 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inl (cleanKAYZ_Y5Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_Y5Index, add_self_eq_zero_of_f2, add_comm] using h
  have hY52 : ∀ i, source.2.1 (eq29ClearedK2_Z5 i) =
      source.1 (eq29ClearedK1_Y5 i) := by
    intro i
    calc
      source.2.1 (eq29ClearedK2_Z5 i) =
          source.2.2.2 (eq29ClearedK4_P5 i) := by
        apply eqOfAddEqZero
        have h := hzero (Sum.inl (cleanKAYZ_Z5Index i))
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
          cleanKAYZ_Z5Index, add_self_eq_zero_of_f2] using h
      _ = source.1 (eq29ClearedK1_Y5 i) := hY54 i
  have hT4 : ∀ i, source.2.2.2 (eq29ClearedK4_T6 i) =
      source.1 (eq29ClearedK1_Y6 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inl (cleanKAYZ_Y6Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_Y6Index, add_self_eq_zero_of_f2, add_comm] using h
  have hS2 : ∀ i, source.2.1 (eq29ClearedK2_Q0 i) =
      source.2.2.1 (eq29ClearedK3_PQ0 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_Q0Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_Q0Index, add_self_eq_zero_of_f2] using h
  have hQ2 : ∀ i, source.2.1 (eq29ClearedK2_Z0 i) =
      source.2.2.2 (eq29ClearedK4_Q0 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_Z0Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_Z0Index, add_self_eq_zero_of_f2] using h
  have hP0 : ∀ i, source.1 (eq29ClearedK1_P0 i) =
      source.2.2.1 (eq29ClearedK3_PQ0 i) +
        source.2.2.2 (eq29ClearedK4_Q0 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_P0Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_P0Index, add_self_eq_zero_of_f2, add_assoc] using h
  have hD3 : ∀ i, source.2.2.1 (eq29ClearedK3_PQ0pp i) =
      source.1 (eq29ClearedK1_P0pp i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_P0ppIndex i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_P0ppIndex, add_self_eq_zero_of_f2, add_comm] using h
  have hD2 : ∀ i, source.2.1 (eq29ClearedK2_Q0pp i) =
      source.1 (eq29ClearedK1_P0pp i) := by
    intro i
    calc
      source.2.1 (eq29ClearedK2_Q0pp i) =
          source.2.2.1 (eq29ClearedK3_PQ0pp i) := by
        apply eqOfAddEqZero
        have h := hzero (Sum.inr (cleanKPQ_Q0ppIndex i))
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
          cleanKPQ_Q0ppIndex, add_self_eq_zero_of_f2] using h
      _ = source.1 (eq29ClearedK1_P0pp i) := hD3 i
  have hX2 : ∀ i, source.2.1 (eq29ClearedK2_Q1 i) =
      source.2.2.1 (eq29ClearedK3_PQ1 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_Q1Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_Q1Index, add_self_eq_zero_of_f2] using h
  have hP1 : ∀ i, source.1 (eq29ClearedK1_P1 i) =
      source.2.2.1 (eq29ClearedK3_PQ1 i) +
        source.2.2.2 (eq29ClearedK4_N1 i) := by
    intro i
    apply eqOfAddEqZero
    have h := hzero (Sum.inr (cleanKPQ_P1Index i))
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKPQAssignmentEquiv,
      cleanKPQ_P1Index, add_self_eq_zero_of_f2, add_assoc] using h
  apply Prod.ext
  · funext k
    rcases k with (((j | j) | j) | j) | ((j | j) | j)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (hP0 j).symm
    · rfl
    · exact (hP1 j).symm
  · apply Prod.ext
    · funext k
      rcases k with ((((j | j) | j) | (j | j)) | (j | j))
      · exact (hSigma1.1 j).symm
      · rfl
      · exact (hY52 j).symm
      · exact (hS2 j).symm
      · exact (hQ2 j).symm
      · exact (hD2 j).symm
      · exact (hX2 j).symm
    · apply Prod.ext
      · funext k
        rcases k with (((j | j) | j) | j) | ((j | j) | j)
        · exact (hSigma1.2.1 j).symm
        · exact (hY3 j).symm
        · exact (hZ3 j).symm
        · rfl
        · rfl
        · exact (hD3 j).symm
        · rfl
      · funext k
        rcases k with ((((((j | j) | j) | j) | j) | j) | (j | j))
        · exact (hSigma1.2.2 j).symm
        · exact (hY4 j).symm
        · exact (hZ4 j).symm
        · exact (hB4 j).symm
        · exact (hY54 j).symm
        · exact (hT4 j).symm
        · rfl
        · rfl

/-- Equation (29) of the paper: the eleven free blocks `PaperFrequency.Product` are in bijection
with the zero-sum kernel `PaperSourceKernel` of the four cleared Fourier source maps. -/
def eq29PaperProductEquivKSourceKernel
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 ≃
      Eq29.PaperSourceKernel V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 where
  toFun freq :=
    ⟨Eq29.PaperFrequency.kSourceFourOfProduct freq,
      Eq29.PaperFrequency.kSourceFourOfProduct_sum_eq_zero B hB freq⟩
  invFun source :=
    Eq29.PaperFrequency.productOfKSourceFour source.1
  left_inv :=
    Eq29.PaperFrequency.productOfKSourceFour_kSourceFourOfProduct
  right_inv := by
    intro source
    apply Subtype.ext
    exact
      Eq29.PaperFrequency.kSourceFourOfProduct_productOfKSourceFour
        source.1 source.2

/-- A finite sum of `weight` over the zero-sum source kernel equals the sum over the eleven
equation-(29) blocks of `weight ∘ kSourceFourOfProduct`. -/
theorem sum_eq29PaperKSourceKernel_eq_sum_product
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (weight :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    (∑ source :
        Eq29.PaperSourceKernel V sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1,
        weight source.1) =
      ∑ freq :
        Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1,
        weight (Eq29.PaperFrequency.kSourceFourOfProduct freq) := by
  classical
  exact (Fintype.sum_equiv
    (eq29PaperProductEquivKSourceKernel B hB sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1)
    (fun freq => weight (Eq29.PaperFrequency.kSourceFourOfProduct freq))
    (fun source => weight source.1)
    (fun _ => rfl)).symm

end Fourier.NormalForm
end Grassmann.Pseudorandom
