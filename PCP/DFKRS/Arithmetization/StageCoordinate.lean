import PCP.DFKRS.Arithmetization.SumcheckTree
import PCP.DHK.Sumcheck.Polynomials
import Mathlib.LinearAlgebra.Lagrange

/-!
# Stage-coordinate assembly for DFKRS Lemma 5.7

The polynomial sum-check chain has one polynomial in each arity.  The equation system of
Lemma 5.7 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS) needs a single low-degree function
(`LDF`) on a common coordinate block, in which a stage coordinate selects the appropriate
partial-sum polynomial.  This file constructs that function, `sumcheckStageLDF` (the function
`f` of Eq. (5.15)): the partial polynomials are embedded in the suffix
coordinates of `F^(d+1)`, multiplied by Lagrange basis polynomials in the first
coordinate, and summed.

The file also proves the polynomial root, path and leaf identities of the chain and the
evaluation of `f` at the stage nodes (`sumcheckStageLDF_eval_at_node`).
-/

namespace PCP.DFKRS
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [DecidableEq F]

/-! ### Polynomial sum-check data -/

/-- The terminal polynomial interpolating the condensed table `κ · E`. -/
def sumcheckCondensedPolynomial {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F) :
    MvPolynomial (Fin d) F :=
  DHK.ReedMuller.LDE.gridInterpolation H (fun x => κ x * E x)

/-- A polynomial sum-check chain for the condensed terminal table, whose arity-`n` polynomial
is the partial sum of the interpolated table `κ · E` over the last `d - n` coordinates. -/
noncomputable def sumcheckPolynomialChain {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F) :
    DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E) :=
  Classical.choice
    (DHK.Sumcheck.exists_polynomial_honest_chain H d
      (sumcheckCondensedPolynomial H κ E))

/-- The arity-`n` chain polynomial as an LDF with the uniform degree bound `d (|H| - 1)`. -/
def sumcheckPartialLDF {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E)) (n : ℕ) :
    LDF F n (d * (H.card - 1)) where
  poly := chain.poly n
  total_degree_le :=
    chain.degree_le n
      (DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
        (fun x => κ x * E x))

/-- The polynomial root equation is the complete condensed sum. -/
theorem sumcheckPartialLDF_root {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E)) (hd : 0 < d) :
    (∑ z : H, (sumcheckPartialLDF H κ E chain 1).eval
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))) =
      ∑ y : (Fin d → H), κ y * E y := by
  change (∑ z : H, MvPolynomial.eval
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) (chain.poly 1)) =
    ∑ y : (Fin d → H), κ y * E y
  calc
    (∑ z : H, MvPolynomial.eval
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) (chain.poly 1))
        = MvPolynomial.eval Fin.elim0 (chain.poly 0) := by
      rw [chain.step (n := 0) hd]
      rw [DHK.Sumcheck.eval_partialSumPolynomial]
      rw [← DHK.Sumcheck.sum_subtype_finset]
    _ = ∑ y : Fin d → H,
        MvPolynomial.eval (fun i : Fin d => (y i : F))
          (sumcheckCondensedPolynomial H κ E) := chain.zero_eval
    _ = ∑ y : Fin d → H, κ y * E y := by
      apply Finset.sum_congr rfl
      intro y _hy
      exact DHK.ReedMuller.LDE.eval_gridInterpolation H
        (fun x => κ x * E x) y

/-- The polynomial path equation is valid at every field-valued prefix. -/
theorem sumcheckPartialLDF_path {d k : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E))
    (hk : k + 1 < d) (x : Fin (k + 1) → F) :
    (sumcheckPartialLDF H κ E chain (k + 1)).eval x =
      ∑ z : H, (sumcheckPartialLDF H κ E chain (k + 1 + 1)).eval
        (Fin.snoc x (z : F)) := by
  change MvPolynomial.eval x (chain.poly (k + 1)) =
    ∑ z : H, MvPolynomial.eval (Fin.snoc x (z : F))
      (chain.poly (k + 1 + 1))
  rw [chain.step hk]
  rw [DHK.Sumcheck.eval_partialSumPolynomial]
  rw [← DHK.Sumcheck.sum_subtype_finset]

/-- The final polynomial chain value is the terminal condensed table. -/
theorem sumcheckPartialLDF_leaf {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E)) (x : Fin d → H) :
    (sumcheckPartialLDF H κ E chain d).eval
        (fun i => (x i : F)) = κ x * E x := by
  change MvPolynomial.eval (fun i => (x i : F)) (chain.poly d) = _
  rw [chain.terminal_eq]
  exact DHK.ReedMuller.LDE.eval_gridInterpolation H
    (fun x => κ x * E x) x

/-! ### The common coordinate block -/

/-- Place the `k` sum-check variables in coordinates `1,...,k` of `F^(d+1)`. -/
def sumcheckSuffixIndex {d k : ℕ} (h : k ≤ d) (i : Fin k) : Fin (d + 1) :=
  Fin.castLE (by omega) (Fin.natAdd 1 i)

/-- Embed an arity-`k` LDF into `F^(d+1)`, in the coordinates `1, …, k`. -/
def sumcheckEmbeddedPartialLDF {d k r : ℕ} (h : k ≤ d) (g : LDF F k r) :
    LDF F (d + 1) r :=
  (g.comp (fun i => MvPolynomial.X (sumcheckSuffixIndex h i))
    (fun i => by rw [MvPolynomial.totalDegree_X])).ofLE (by simp)

/-- The stage node `(a j, x)` of `F^(d+1)`: the stage coordinate `a j` in the first
coordinate, followed by `x`. -/
def sumcheckStageNode {d : ℕ} (a : Fin d → F) (j : Fin d) (x : Fin d → F) :
    Fin (d + 1) → F :=
  Fin.cons (a j) x

omit [DecidableEq F] in
@[simp]
theorem sumcheckEmbeddedPartialLDF_eval_stageNode {d k r : ℕ}
    (h : k ≤ d) (g : LDF F k r) (a : Fin d → F)
    (j : Fin d) (x : Fin d → F) :
    (sumcheckEmbeddedPartialLDF h g).eval (sumcheckStageNode a j x) =
      g.eval (fun i => x (Fin.castLE h i)) := by
  unfold sumcheckEmbeddedPartialLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  congr 1
  funext i
  have hidx : sumcheckSuffixIndex h i = Fin.succ (Fin.castLE h i) := by
    apply Fin.ext
    simp [sumcheckSuffixIndex, Nat.add_comm]
  rw [hidx]
  simp [sumcheckStageNode]

omit [Field F] [DecidableEq F] in
theorem sumcheckStagesInjOn {d : ℕ} (a : Fin d → F)
    (ha : Function.Injective a) :
    Set.InjOn a (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)) :=
  fun _i _ _j _ hij => ha hij

/-- The Lagrange selector for stage `k`, viewed as a polynomial in `F^(d+1)`. -/
def sumcheckStageBasisPoly {d : ℕ} (a : Fin d → F) (k : Fin d) :
    MvPolynomial (Fin (d + 1)) F :=
  Polynomial.toMvPolynomial 0
    (Lagrange.basis (Finset.univ : Finset (Fin d)) a k)

/-- The stage selector has degree at most `d-1`. -/
def sumcheckStageBasisLDF {d : ℕ} (a : Fin d → F)
    (ha : Function.Injective a) (k : Fin d) :
    LDF F (d + 1) (d - 1) where
  poly := sumcheckStageBasisPoly a k
  total_degree_le := by
    exact (DHK.ReedMuller.LDE.totalDegree_toMvPolynomial_le_natDegree
      (Lagrange.basis (Finset.univ : Finset (Fin d)) a k) 0).trans (by
        rw [Lagrange.natDegree_basis (s := Finset.univ) (v := a)
          (i := k) (sumcheckStagesInjOn a ha) (Finset.mem_univ k)]
        simp)

omit [DecidableEq F] in
/-- Lagrange selectors are Kronecker delta functions at stage nodes. -/
theorem sumcheckStageBasisLDF_eval_at_stage {d : ℕ}
    (a : Fin d → F) (ha : Function.Injective a) (j k : Fin d)
    (x : Fin d → F) :
    (sumcheckStageBasisLDF a ha k).eval (sumcheckStageNode a j x) =
      if j = k then 1 else 0 := by
  unfold sumcheckStageBasisLDF sumcheckStageBasisPoly LDF.eval sumcheckStageNode
  rw [MvPolynomial.eval_toMvPolynomial]
  change Polynomial.eval (a j)
    (Lagrange.basis (Finset.univ : Finset (Fin d)) a k) =
      if j = k then 1 else 0
  by_cases h : j = k
  · subst k
    simpa using
      (Lagrange.eval_basis_self (s := Finset.univ) (v := a)
        (i := j) (sumcheckStagesInjOn a ha) (Finset.mem_univ j))
  · have hne : k ≠ j := fun hkj => h hkj.symm
    have hzero := Lagrange.eval_basis_of_ne (s := Finset.univ) (v := a)
      (i := k) (j := j) hne (Finset.mem_univ j)
    simpa [h] using hzero

/-- The `k`-th stage summand: the embedded arity-`(k+1)` partial polynomial times the Lagrange
selector of the stage node `a k`. -/
def sumcheckStageTerm {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a) (k : Fin d) :
    LDF F (d + 1) (d * (H.card - 1) + (d - 1)) :=
  (sumcheckEmbeddedPartialLDF (by omega)
      (sumcheckPartialLDF H κ E chain (k.val + 1))).mul
    (sumcheckStageBasisLDF a ha k)

theorem sumcheckStageTerm_eval_at_node {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a)
    (j k : Fin d) (x : Fin d → F) :
    (sumcheckStageTerm H κ E chain a ha k).eval
        (sumcheckStageNode a j x) =
      (sumcheckPartialLDF H κ E chain (k.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i)) *
        (if j = k then 1 else 0) := by
  unfold sumcheckStageTerm
  rw [LDF.mul_eval]
  rw [sumcheckEmbeddedPartialLDF_eval_stageNode]
  rw [sumcheckStageBasisLDF_eval_at_stage]

/-- The single stage-coordinate LDF `f` of DFKRS Eq. (5.15): the sum over stages `k` of the
stage summands `sumcheckStageTerm`. -/
def sumcheckStageLDF {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a) :
    LDF F (d + 1) (d * (H.card - 1) + (d - 1)) where
  poly := ∑ k : Fin d, (sumcheckStageTerm H κ E chain a ha k).poly
  total_degree_le := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k _hk
    exact (sumcheckStageTerm H κ E chain a ha k).total_degree_le

/-- At the stage node `(a j, x)`, `f` equals the arity-`(j+1)` partial polynomial evaluated at
the first `j + 1` coordinates of `x`. -/
theorem sumcheckStageLDF_eval_at_node {d : ℕ} (H : Finset F)
    (κ E : (Fin d → H) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckCondensedPolynomial H κ E))
    (a : Fin d → F) (ha : Function.Injective a)
    (j : Fin d) (x : Fin d → F) :
    (sumcheckStageLDF H κ E chain a ha).eval
        (sumcheckStageNode a j x) =
      (sumcheckPartialLDF H κ E chain (j.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i)) := by
  unfold sumcheckStageLDF LDF.eval
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · change (sumcheckStageTerm H κ E chain a ha j).eval
      (sumcheckStageNode a j x) =
      (sumcheckPartialLDF H κ E chain (j.val + 1)).eval
        (fun i => x (Fin.castLE (by omega) i))
    simpa using
      (sumcheckStageTerm_eval_at_node H κ E chain a ha j j x)
  · intro k _hk hkj
    change (sumcheckStageTerm H κ E chain a ha k).eval
      (sumcheckStageNode a j x) = 0
    rw [sumcheckStageTerm_eval_at_node H κ E chain a ha j k x]
    have hjk : j ≠ k := fun h => hkj h.symm
    simp [hjk]
  · intro hj
    exact (Finset.mem_univ j) |> (fun hj' => (hj hj').elim)

end

end
end PCP.DFKRS
