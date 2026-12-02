import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.ThirdRow

/-!
# The `K₁`, `K₂`, `K₃` frequencies of equation (29) as live frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The `K_s` are the variable blocks
of the §7 split `(J_s, K_s)` on which `λ_s` is Fourier-expanded, and the *live* coordinates of basis
(26) are the union of their variables. A frequency on the index `Eq29.ClearedK1Index` (resp. `K₂`,
`K₃`) of the equation-(29) coefficients, *cleared* (with the `σ(·)` shifts removed, as the paper
does by basis invariance of Fourier coefficients), is pushed to a frequency on the live coordinates
by the dual of `k1Map` (resp. `k2Map`, `k3Map`). This file proves that each of these three maps is
injective. "Clean" in the names below means the same.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Frequencies on the `K₁` index `Eq29.ClearedK1Index` of the first row in equation (29). -/
abbrev MainTheorem.Eq30.FirstCleanFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V

/-- Frequencies on the `K₂` index `Eq29.ClearedK2Index` of the second row in equation (29). -/
abbrev MainTheorem.Eq30.SecondCleanFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
    data.source.sharedA2.n5 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V

/-- Frequencies on the `K₃` index `Eq29.ClearedK3Index` of the third row in
equation (29). -/
abbrev MainTheorem.Eq30.ThirdCleanFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V

/-- The dual of `Basis26.FirstRow.k1Map`, from `K₁`-frequencies to live frequencies, is
injective. -/
theorem MainTheorem.Eq30.firstCleanFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Function.Injective
      (dualFrequencyAction (Basis26.FirstRow.k1Map data) (V := V)) := by
  unfold Basis26.FirstRow.k1Map
  intro first second heq
  funext source
  have hsource := congrFun heq
    (eq29ClearedK1Target
      (sigma3 := data.source.sharedA2.n3)
      (sigma4 := data.source.sharedA2.n4) source)
  rw [dualFrequencyAction_eq29ClearedK1Map_target,
    dualFrequencyAction_eq29ClearedK1Map_target] at hsource
  exact hsource

/-- The dual of `Basis26.SecondRow.k2Map`, from `K₂`-frequencies to live frequencies, is
injective. -/
theorem MainTheorem.Eq30.secondCleanFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Function.Injective
      (dualFrequencyAction (Basis26.SecondRow.k2Map data) (V := V)) := by
  unfold Basis26.SecondRow.k2Map
  exact dualFrequencyAction_eq29ClearedK2Map_injective
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count

/-- The dual of `Basis26.ThirdRow.k3Map`, from `K₃`-frequencies to live frequencies, is
injective. -/
theorem MainTheorem.Eq30.thirdCleanFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (dualFrequencyAction
        (Basis26.ThirdRow.k3Map data) (V := V)) := by
  intro first second heq
  apply dualFrequencyAction_eq29ClearedK3Map_injective
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
    A hnormal data.hUsup first]
  rw [← data.source.dualFrequencyAction_a4YShear_thirdRow
    A hnormal data.hUsup second]
  exact congrArg
    (dualFrequencyAction
      (data.source.a4YShear A hnormal data.hUsup).toLinearMap)
    heq

end Grassmann.Pseudorandom
