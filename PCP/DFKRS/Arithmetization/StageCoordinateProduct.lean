import PCP.DFKRS.Arithmetization.StageCoordinate

/-!
# Product-terminal stage coordinates for DFKRS Lemma 5.7

The stage-coordinate construction of `PCP.DFKRS.Arithmetization.StageCoordinate` interpolates
the condensed table `κ · E` on the grid `H^d`. That does not give the leaf equation of DFKRS
(5.15): there the assignment `E` is already a low-degree function (LDF) on the whole cube
`F^d`, and the condensed coefficient `κ` must first be extended to that cube. This file
carries out the product-terminal construction. The terminal polynomial is `κExt · E`, where
`κExt` (`sumcheckKappaLDF`) is the grid interpolation of `κ`; its partial-sum chain is an
honest sum-check chain for `κExt · E`, and the terminal equation holds at every point of
`F^d`.
-/

namespace PCP.DFKRS
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### The LDF product at the sum-check terminal -/

/-- The finite-grid coefficient function extended to the full field cube. -/
def sumcheckKappaLDF {d : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) : LDF F d (d * (H.card - 1)) where
  poly := DHK.ReedMuller.LDE.gridInterpolation H κ
  total_degree_le := DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H κ

/-- The DFKRS terminal polynomial: the extended coefficient times the active LDF. -/
def sumcheckProductTerminalPolynomial {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r) :
    MvPolynomial (Fin d) F :=
  (sumcheckKappaLDF H κ).poly * E.poly

theorem sumcheckProductTerminalPolynomial_degree_le {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r) :
    (sumcheckProductTerminalPolynomial H κ E).totalDegree ≤
      d * (H.card - 1) + r := by
  unfold sumcheckProductTerminalPolynomial
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (sumcheckKappaLDF H κ).total_degree_le E.total_degree_le)

/-- An honest polynomial sum-check chain for the product terminal. -/
noncomputable def sumcheckProductPolynomialChain {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r) :
    DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E) :=
  Classical.choice
    (DHK.Sumcheck.exists_polynomial_honest_chain H d
      (sumcheckProductTerminalPolynomial H κ E))

/-- The arity-`n` polynomial of the product chain, as an LDF with the common degree bound
`d * (|H| - 1) + r`. -/
def sumcheckProductPartialLDF {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E)) (n : ℕ) :
    LDF F n (d * (H.card - 1) + r) where
  poly := chain.poly n
  total_degree_le :=
    chain.degree_le n (sumcheckProductTerminalPolynomial_degree_le H κ E)

theorem sumcheckProductPartialLDF_root {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E)) (hd : 0 < d) :
    (∑ z : H, (sumcheckProductPartialLDF H κ E chain 1).eval
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))) =
      ∑ y : (Fin d → H), κ y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y) := by
  change (∑ z : H, MvPolynomial.eval
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) (chain.poly 1)) =
    ∑ y : Fin d → H, κ y * E.eval
      (DHK.ReedMuller.LDE.GridPoint.val y)
  calc
    (∑ z : H, MvPolynomial.eval
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) (chain.poly 1))
        = MvPolynomial.eval Fin.elim0 (chain.poly 0) := by
      rw [chain.step (n := 0) hd]
      rw [DHK.Sumcheck.eval_partialSumPolynomial]
      rw [← DHK.Sumcheck.sum_subtype_finset]
    _ = ∑ y : Fin d → H,
        MvPolynomial.eval (fun i : Fin d => (y i : F))
          (sumcheckProductTerminalPolynomial H κ E) := chain.zero_eval
    _ = ∑ y : Fin d → H, κ y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y) := by
      apply Finset.sum_congr rfl
      intro y _hy
      unfold sumcheckProductTerminalPolynomial sumcheckKappaLDF LDF.eval
      rw [MvPolynomial.eval_mul]
      have hpoint :
          (fun i : Fin d => (y i : F)) =
            DHK.ReedMuller.LDE.GridPoint.val y := by
        rfl
      rw [hpoint]
      rw [DHK.ReedMuller.LDE.eval_gridInterpolation H κ]

theorem sumcheckProductPartialLDF_path {d r k : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (hk : k + 1 < d) (x : Fin (k + 1) → F) :
    (sumcheckProductPartialLDF H κ E chain (k + 1)).eval x =
      ∑ z : H, (sumcheckProductPartialLDF H κ E chain (k + 1 + 1)).eval
        (Fin.snoc x (z : F)) := by
  change MvPolynomial.eval x (chain.poly (k + 1)) =
    ∑ z : H, MvPolynomial.eval (Fin.snoc x (z : F))
      (chain.poly (k + 1 + 1))
  rw [chain.step hk]
  rw [DHK.Sumcheck.eval_partialSumPolynomial]
  rw [← DHK.Sumcheck.sum_subtype_finset]

theorem sumcheckProductPartialLDF_leaf {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E)) (x : Fin d → F) :
    (sumcheckProductPartialLDF H κ E chain d).eval x =
      (sumcheckKappaLDF H κ).eval x * E.eval x := by
  change MvPolynomial.eval x (chain.poly d) = _
  rw [chain.terminal_eq]
  unfold sumcheckProductTerminalPolynomial sumcheckKappaLDF LDF.eval
  rw [MvPolynomial.eval_mul]

/-! ### The common coordinate block -/

/-- The `k`-th product-chain partial polynomial in the common suffix block. -/
def sumcheckProductStageTerm {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a) (k : Fin d) :
    LDF F (d + 1) ((d * (H.card - 1) + r) + (d - 1)) :=
  (sumcheckEmbeddedPartialLDF (by omega)
      (sumcheckProductPartialLDF H κ E chain (k.val + 1))).mul
    (sumcheckStageBasisLDF a ha k)

theorem sumcheckProductStageTerm_eval_at_node {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a)
    (j k : Fin d) (x : Fin d → F) :
    (sumcheckProductStageTerm H κ E chain a ha k).eval
        (sumcheckStageNode a j x) =
      (sumcheckProductPartialLDF H κ E chain (k.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i)) *
        (if j = k then 1 else 0) := by
  unfold sumcheckProductStageTerm
  rw [LDF.mul_eval]
  rw [sumcheckEmbeddedPartialLDF_eval_stageNode]
  rw [sumcheckStageBasisLDF_eval_at_stage]

/-- The single stage-coordinate LDF on `F^(d+1)` for the product chain: the sum over `k` of
the arity-`(k+1)` partial polynomial (in the suffix block) times the Lagrange selector of
the stage point `a k` in the first coordinate. At stage `a j` it restricts to the
arity-`(j+1)` partial polynomial (`sumcheckProductStageLDF_eval_at_node`). -/
def sumcheckProductStageLDF {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a) :
    LDF F (d + 1) ((d * (H.card - 1) + r) + (d - 1)) where
  poly := ∑ k : Fin d, (sumcheckProductStageTerm H κ E chain a ha k).poly
  total_degree_le := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k _hk
    exact (sumcheckProductStageTerm H κ E chain a ha k).total_degree_le

theorem sumcheckProductStageLDF_eval_at_node {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a)
    (j : Fin d) (x : Fin d → F) :
    (sumcheckProductStageLDF H κ E chain a ha).eval
        (sumcheckStageNode a j x) =
      (sumcheckProductPartialLDF H κ E chain (j.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i)) := by
  unfold sumcheckProductStageLDF LDF.eval
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · change (sumcheckProductStageTerm H κ E chain a ha j).eval
      (sumcheckStageNode a j x) =
      (sumcheckProductPartialLDF H κ E chain (j.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i))
    simpa using
      (sumcheckProductStageTerm_eval_at_node H κ E chain a ha j j x)
  · intro k _hk hkj
    change (sumcheckProductStageTerm H κ E chain a ha k).eval
      (sumcheckStageNode a j x) = 0
    rw [sumcheckProductStageTerm_eval_at_node H κ E chain a ha j k x]
    have hjk : j ≠ k := fun h => hkj h.symm
    simp [hjk]
  · intro hj
    exact (Finset.mem_univ j) |> (fun hj' => (hj hj').elim)

/-- Pad a prefix with zeroes to the common `F^d` suffix block. -/
def sumcheckZeroTail {d k : ℕ} (_h : k ≤ d) (x : Fin k → F) : Fin d → F :=
  fun i => if hi : i.val < k then x ⟨i.val, hi⟩ else 0

theorem sumcheckProductStageLDF_eval_zeroTail {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a)
    (j : Fin d) (u : Fin (j.val + 1) → F) :
    (sumcheckProductStageLDF H κ E chain a ha).eval
        (sumcheckStageNode a j (sumcheckZeroTail (by omega) u)) =
      (sumcheckProductPartialLDF H κ E chain (j.val + 1)).eval u := by
  rw [sumcheckProductStageLDF_eval_at_node]
  congr 1
  funext i
  unfold sumcheckZeroTail
  split
  · rename_i hi
    apply congrArg u
    apply Fin.ext
    rfl
  · rename_i hi
    exfalso
    apply hi
    simpa using i.isLt

/-- The arity-`n` partial polynomial with `n = d` is the terminal product `κExt · E`. The
equality `n = d` is a hypothesis, so that the varying-arity partial LDF is transported along
it without changing the stage coordinate type. -/
theorem sumcheckProductPartialLDF_terminal_of_eq {d r n : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (h : n = d) (x : Fin n → F) :
    (sumcheckProductPartialLDF H κ E chain n).eval x =
      (sumcheckKappaLDF H κ).eval
          (fun i : Fin d => x (Fin.cast h.symm i)) *
        E.eval (fun i : Fin d => x (Fin.cast h.symm i)) := by
  subst n
  simpa using (show (sumcheckProductPartialLDF H κ E chain d).eval x =
      (sumcheckKappaLDF H κ).eval x * E.eval x from
    by
      exact sumcheckProductPartialLDF_leaf H κ E chain x)

/-- The leaf identity: at the last stage point `a (d - 1)`, the stage LDF evaluates to
`κExt(x) · E(x)` at every `x ∈ F^d`. -/
theorem sumcheckProductStageLDF_eval_leaf {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (E : LDF F d r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a) (hd : 0 < d)
    (x : Fin d → F) :
    (sumcheckProductStageLDF H κ E chain a ha).eval
        (sumcheckStageNode a ⟨d - 1, by omega⟩ x) =
      (sumcheckKappaLDF H κ).eval x * E.eval x := by
  have hnode := sumcheckProductStageLDF_eval_at_node H κ E chain a ha
    (⟨d - 1, by omega⟩ : Fin d) x
  have hsum : d - 1 + 1 = d := by
    exact Nat.sub_add_cancel (by omega : 1 ≤ d)
  have hcast :
      (Fin.castLE (show d - 1 + 1 ≤ d by omega) :
        Fin (d - 1 + 1) → Fin d) =
      Fin.cast hsum := by
    exact Fin.castLE_of_eq hsum
  have hterm := sumcheckProductPartialLDF_terminal_of_eq H κ E chain hsum
    (fun i : Fin (d - 1 + 1) =>
      x (Fin.castLE (show d - 1 + 1 ≤ d by omega) i))
  calc
    (sumcheckProductStageLDF H κ E chain a ha).eval
        (sumcheckStageNode a ⟨d - 1, by omega⟩ x) =
        (sumcheckProductPartialLDF H κ E chain (d - 1 + 1)).eval
          (fun i => x (Fin.castLE (show d - 1 + 1 ≤ d by omega) i)) := by
      exact hnode
    _ = (sumcheckKappaLDF H κ).eval x * E.eval x := by
      simpa [hcast, hsum] using hterm

end
end
