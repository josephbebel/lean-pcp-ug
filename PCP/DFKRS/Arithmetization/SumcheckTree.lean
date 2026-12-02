import PCP.DFKRS.SourcePackaging
import PCP.Sumcheck.Completeness

/-!
# The honest sum-check tree for DFKRS Lemma 5.7

For one condensed equation, the source value in Lemma 5.7 of Dinur–Fischer–Kindler–Raz–Safra
(DFKRS) is

`ψ⋆ = ∑ y : H^d, κ(y) · E(y)`.

This file constructs the honest sum-check tables for this sum: the nested partial-sum tables,
each turned into its low-degree function (`LDF`) on the finite grid by interpolation, and
proves that the root, path and leaf equations of the sum-check vanish on them.  The
interpolation in the stage coordinate is in `PCP.DFKRS.Arithmetization.StageCoordinate`.
-/

namespace PCP.DFKRS
section

noncomputable section

open scoped BigOperators

section HonestTree

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### The paper's condensed source expression -/

/-- The value of one condensed equation on a good assignment.  The variable
`y` remains a complete `d`-tuple in the summation, as in DFKRS §5.7. -/
def condensedEquationValue {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F) : F :=
  ∑ y, κ y * E y

/-- An honest partial-sum chain for the condensed terminal table
`κ(y) · E(y)`: arity-`k` tables whose sums over the next coordinate give the arity-`(k-1)`
table, with the full table at arity `d` (`PCP.Sumcheck.HonestChain`). -/
noncomputable def honestCondensedChain {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F) :
    PCP.Sumcheck.HonestChain (H := H) (K := F) d (fun y => κ y * E y) :=
  Classical.choice (PCP.Sumcheck.exists_honest_chain (H := H) (K := F) d
    (fun y => κ y * E y))

/-- The honest LDF interpolating the arity-`k` table of the sum-check chain on the grid.
Its degree is the finite-grid interpolation bound `k(|H|-1)`. -/
noncomputable def honestPartialLDF {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : PCP.Sumcheck.HonestChain (H := H) (K := F) d
      (fun y => κ y * E y)) (k : ℕ) : LDF F k (k * (H.card - 1)) where
  poly := DHK.ReedMuller.LDE.gridInterpolation H (chain.Fseq k)
  total_degree_le := DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
    (chain.Fseq k)

/-- Each partial LDF evaluates to its defining sum-check table on the grid. -/
theorem honestPartialLDF_eval {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : PCP.Sumcheck.HonestChain (H := H) (K := F) d
      (fun y => κ y * E y)) (k : ℕ) (x : Fin k → H) :
    (honestPartialLDF H κ E chain k).eval
        (DHK.ReedMuller.LDE.GridPoint.val x) = chain.Fseq k x := by
  unfold honestPartialLDF LDF.eval
  exact DHK.ReedMuller.LDE.eval_gridInterpolation H (chain.Fseq k) x

/-! ### Root, path, and leaf equations -/

/-- Root equation residual for a condensed equation whose claimed value is
`target`: the sum of the arity-one table over `H`, minus `target`. -/
def honestRootResidual {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : PCP.Sumcheck.HonestChain (H := H) (K := F) d
      (fun y => κ y * E y)) (target : F) : F :=
  (∑ z : H,
      (honestPartialLDF H κ E chain 1).eval
        (DHK.ReedMuller.LDE.GridPoint.val (Fin.snoc Fin.elim0 z))) - target

/-- Path equation residual from arity `k+1` to arity `k+2`: the arity-`(k+1)` value at `x`
minus the sum over `z ∈ H` of the arity-`(k+2)` value at `(x, z)`. -/
def honestPathResidual {d k : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : PCP.Sumcheck.HonestChain (H := H) (K := F) d
      (fun y => κ y * E y)) (x : Fin (k + 1) → H) : F :=
  (honestPartialLDF H κ E chain (k + 1)).eval
      (DHK.ReedMuller.LDE.GridPoint.val x) -
    ∑ z : H,
      (honestPartialLDF H κ E chain (k + 1 + 1)).eval
        (DHK.ReedMuller.LDE.GridPoint.val (Fin.snoc x z))

/-- Leaf equation residual against the terminal value `κ(x) · E(x)`. -/
def honestLeafResidual {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : PCP.Sumcheck.HonestChain (H := H) (K := F) d
      (fun y => κ y * E y)) (x : Fin d → H) : F :=
  (honestPartialLDF H κ E chain d).eval
      (DHK.ReedMuller.LDE.GridPoint.val x) - κ x * E x

/-- The honest root table equals the full condensed source sum. -/
theorem honestRootResidual_eq_zero {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain := honestCondensedChain H κ E)
    (target : F) (htarget : target = condensedEquationValue H κ E)
    (hd : 0 < d) :
    honestRootResidual H κ E chain target = 0 := by
  unfold honestRootResidual
  simp_rw [honestPartialLDF_eval H κ E chain]
  rw [sub_eq_zero]
  calc
    (∑ z : H, chain.Fseq 1 (Fin.snoc Fin.elim0 z)) =
        chain.Fseq 0 Fin.elim0 := by
      simpa using (chain.step (n := 0) hd Fin.elim0).symm
    _ = target := by
      rw [htarget]
      simpa [condensedEquationValue] using chain.zero_eq_sum

/-- Every honest path equation holds: the residual is zero. -/
theorem honestPathResidual_eq_zero {d k : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain := honestCondensedChain H κ E)
    (hk : k + 1 < d) (x : Fin (k + 1) → H) :
    honestPathResidual H κ E chain x = 0 := by
  unfold honestPathResidual
  simp_rw [honestPartialLDF_eval H κ E chain]
  rw [sub_eq_zero]
  exact chain.step hk x

/-- Every honest leaf equation holds: the arity-`d` table is the terminal value `κ · E`. -/
theorem honestLeafResidual_eq_zero {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain := honestCondensedChain H κ E) (x : Fin d → H) :
    honestLeafResidual H κ E chain x = 0 := by
  unfold honestLeafResidual
  rw [honestPartialLDF_eval H κ E chain, chain.terminal_eq]
  simp

end HonestTree

end

end
end PCP.DFKRS
