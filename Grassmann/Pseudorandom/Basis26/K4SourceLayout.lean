import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap

/-!
# Basis-(26) fourth-row `K₄` source-row layout

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). It is the
combinatorial placement of the eight paper `K₄` slots inside the Term-2 semantic source tail
`W,Z,P,Q,Y,B,T,N` (the paper's own `K₄` order is `W,Y,Z,B,P,T,Q,N`).

`Grassmann.Pseudorandom.Basis26.NormalForm` imports this file, so that the eq.-(26) fourth-row
display `Basis26.NormalForm.fourthRowBasis26K4Display` can be stated as a field of that
structure. The rank bound and readout that depend on `Basis26.NormalForm` are in
`Grassmann.Pseudorandom.Basis26.FourthRow.SourceLayout`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

/-- The offset of a `K4` role inside the Term-2 semantic source tail `W,Z,P,Q,Y,B,T,N`. -/
def termTwoFourthRowK4TailOffset
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ} :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) => i.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
      sigma1 + sigma3 + phi5 + psi7a + i.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) => sigma1 + i.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      sigma1 + sigma3 + phi5 + psi7a + sigma2 + i.val
  | Sum.inl (Sum.inl (Sum.inr i)) => sigma1 + sigma3 + i.val
  | Sum.inl (Sum.inr i) =>
      sigma1 + sigma3 + phi5 + psi7a + sigma2 + sigma4 + i.val
  | Sum.inr (Sum.inl i) => sigma1 + sigma3 + phi5 + i.val
  | Sum.inr (Sum.inr i) =>
      sigma1 + sigma3 + phi5 + psi7a + sigma2 + sigma4 + phi6 + i.val

/-- Every `K4` role offset is below the length of the complete Term-2 semantic tail. -/
theorem termTwoFourthRowK4TailOffset_lt_total
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a delta1) :
    termTwoFourthRowK4TailOffset k <
      (sigma1 + sigma3 + phi5 + psi7a) +
        (sigma2 + sigma4 + phi6 + delta1) := by
  rcases k with (((((j | j) | j) | j) | j) | j) | (j | j) <;>
    simp only [termTwoFourthRowK4TailOffset] <;> omega

/-- The `K4` offsets are pairwise distinct. -/
theorem termTwoFourthRowK4TailOffset_injective
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ} :
    Function.Injective
      (termTwoFourthRowK4TailOffset
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (delta1 := delta1)) := by
  intro a b h
  rcases a with (((((j | j) | j) | j) | j) | j) | (j | j) <;>
    rcases b with (((((k | k) | k) | k) | k) | k) | (k | k) <;>
      simp only [termTwoFourthRowK4TailOffset, Sum.inl.injEq,
        Sum.inr.injEq] at h ⊢ <;> omega

/-- The same role placement as an index of the complete semantic tail. It is written with
constructors so that `Fin.append` reduces without arithmetic case splits. -/
def termTwoFourthRowK4TailIndex
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ} :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 →
      Fin ((sigma1 + sigma3 + phi5 + psi7a) +
        (sigma2 + sigma4 + phi6 + delta1))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) =>
      Fin.castAdd (sigma2 + sigma4 + phi6 + delta1)
        (Fin.castAdd psi7a (Fin.castAdd phi5 (Fin.castAdd sigma3 i)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
      Fin.natAdd (sigma1 + sigma3 + phi5 + psi7a)
        (Fin.castAdd delta1 (Fin.castAdd phi6 (Fin.castAdd sigma4 i)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
      Fin.castAdd (sigma2 + sigma4 + phi6 + delta1)
        (Fin.castAdd psi7a (Fin.castAdd phi5 (Fin.natAdd sigma1 i)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
      Fin.natAdd (sigma1 + sigma3 + phi5 + psi7a)
        (Fin.castAdd delta1 (Fin.castAdd phi6 (Fin.natAdd sigma2 i)))
  | Sum.inl (Sum.inl (Sum.inr i)) =>
      Fin.castAdd (sigma2 + sigma4 + phi6 + delta1)
        (Fin.castAdd psi7a (Fin.natAdd (sigma1 + sigma3) i))
  | Sum.inl (Sum.inr i) =>
      Fin.natAdd (sigma1 + sigma3 + phi5 + psi7a)
        (Fin.castAdd delta1 (Fin.natAdd (sigma2 + sigma4) i))
  | Sum.inr (Sum.inl i) =>
      Fin.castAdd (sigma2 + sigma4 + phi6 + delta1)
        (Fin.natAdd (sigma1 + sigma3 + phi5) i)
  | Sum.inr (Sum.inr i) =>
      Fin.natAdd (sigma1 + sigma3 + phi5 + psi7a)
        (Fin.natAdd (sigma2 + sigma4 + phi6) i)

@[simp] theorem termTwoFourthRowK4TailIndex_val
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a delta1) :
    (termTwoFourthRowK4TailIndex k : ℕ) =
      termTwoFourthRowK4TailOffset k := by
  rcases k with (((((j | j) | j) | j) | j) | j) | (j | j) <;>
    simp [termTwoFourthRowK4TailIndex, termTwoFourthRowK4TailOffset] <;> omega

/-- The source row occupied by a fourth-row `K4` role. -/
def termTwoFourthRowK4SourceRow
    {i sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (hfit :
      (sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1) ≤ i)
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a delta1) : Fin i :=
  ⟨i - ((sigma1 + sigma3 + phi5 + psi7a) +
        (sigma2 + sigma4 + phi6 + delta1)) +
      termTwoFourthRowK4TailOffset k,
    by
      have hk := termTwoFourthRowK4TailOffset_lt_total k
      omega⟩

end Grassmann.Pseudorandom
