import Grassmann.Pseudorandom.Eq29.Fourier.SourceKernel

/-!
# The equation-(29) source kernel and its eleven blocks

This file defines the zero-sum kernel `Eq29.PaperSourceKernel` of the four cleared Fourier
source maps of equation (29) in Section 7 of Khot–Minzer–Safra (ECCC TR18-006), and the map
`Eq29.PaperFrequency.productOfKSourceFour` reading the eleven free blocks of the paper's
equation (29) from a source tuple. It proves that this map is a left inverse of
`kSourceFourOfProduct`, and that on the kernel the four copies of the first `σ` block agree.
The resulting equivalence `eq29PaperProductEquivKSourceKernel` is built in
`Grassmann.Pseudorandom.Eq29.Fourier.KernelInverse`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/-- The zero-sum kernel of the four cleared equation-(29) source maps: the source tuples whose
four dual frequency actions sum to zero at every coordinate. -/
abbrev Eq29.PaperSourceKernel
    (V : Type*) [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  { source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 //
    ∀ i,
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
                psi7a d0Right delta1) source.2.2.2 i = 0 }

/-- The eleven blocks `W1, Y2, Z3, B4, Y5, T6, S0, Q0, D0pp, X1, N1` of the paper's equation
(29), read off the coordinates of a source tuple. -/
def Eq29.PaperFrequency.productOfKSourceFour
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (source :
      Eq29.ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 where
  W1 := fun i => source.1 (eq29ClearedK1_Y1 i)
  Y2 := fun i => source.1 (eq29ClearedK1_Y2 i)
  Z3 := fun i => source.2.1 (eq29ClearedK2_Z3 i)
  B4 := fun i => source.2.2.1 (eq29ClearedK3_A4 i)
  Y5 := fun i => source.1 (eq29ClearedK1_Y5 i)
  T6 := fun i => source.1 (eq29ClearedK1_Y6 i)
  S0 := fun i => source.2.2.1 (eq29ClearedK3_PQ0 i)
  Q0 := fun i => source.2.2.2 (eq29ClearedK4_Q0 i)
  D0pp := fun i => source.1 (eq29ClearedK1_P0pp i)
  X1 := fun i => source.2.2.1 (eq29ClearedK3_PQ1 i)
  N1 := fun i => source.2.2.2 (eq29ClearedK4_N1 i)

/-- `productOfKSourceFour` is a left inverse of `kSourceFourOfProduct`. -/
theorem Eq29.PaperFrequency.productOfKSourceFour_kSourceFourOfProduct
    {V : Type*} [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1) :
    Eq29.PaperFrequency.productOfKSourceFour
        (Eq29.PaperFrequency.kSourceFourOfProduct freq) =
      freq := by
  cases freq
  rfl

/-- On the zero-sum kernel, the `K2`, `K3` and `K4` copies of the first `σ` block
(`Z1`, `A1`, `W1`) agree with its `K1` copy `Y1`. -/
theorem eq29PaperKSourceKernel_sigma1_relations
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
    (∀ i, source.2.1 (eq29ClearedK2_Z1 i) =
      source.1 (eq29ClearedK1_Y1 i)) ∧
    (∀ i, source.2.2.1 (eq29ClearedK3_A1 i) =
      source.1 (eq29ClearedK1_Y1 i)) ∧
    (∀ i, source.2.2.2 (eq29ClearedK4_W1 i) =
      source.1 (eq29ClearedK1_Y1 i)) := by
  have eqOfAddEqZero : ∀ a b : V, a + b = 0 → a = b := by
    intro a b h
    have h' := congrArg (fun x => a + x) h
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add, add_zero] at h'
    exact h'.symm
  have h41 : ∀ i, source.2.2.2 (eq29ClearedK4_W1 i) =
      source.1 (eq29ClearedK1_Y1 i) := by
    intro i
    have h := hzero (Sum.inl (cleanKAYZ_Y1Index i))
    apply eqOfAddEqZero
    simpa [eq29ClearedT1, eq29ClearedT2,
      eq29ClearedT3, eq29ClearedT4,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_Y1Index, add_self_eq_zero_of_f2, add_comm] using h
  constructor
  · intro i
    have h := hzero (Sum.inl (cleanKAYZ_Z1Index i))
    calc
      source.2.1 (eq29ClearedK2_Z1 i) =
          source.2.2.2 (eq29ClearedK4_W1 i) := by
        apply eqOfAddEqZero
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
          cleanKAYZ_Z1Index, add_self_eq_zero_of_f2] using h
      _ = source.1 (eq29ClearedK1_Y1 i) := h41 i
  constructor
  · intro i
    have h := hzero (Sum.inl (cleanKAYZ_A1Index i))
    calc
      source.2.2.1 (eq29ClearedK3_A1 i) =
          source.2.2.2 (eq29ClearedK4_W1 i) := by
        apply eqOfAddEqZero
        simpa [eq29ClearedT1, eq29ClearedT2,
          eq29ClearedT3, eq29ClearedT4,
          cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
          cleanKAYZ_A1Index, add_self_eq_zero_of_f2] using h
      _ = source.1 (eq29ClearedK1_Y1 i) := h41 i
  · exact h41

end Fourier.NormalForm
end Grassmann.Pseudorandom
