import Grassmann.BilinearForms.Fano.MarkedCut.CycleSelectorIndependence

/-!
# Column completion of mixed crosses in the cyclic Fano case

A mixed cross with row direction `x`, column direction `v` and bit `σ` uses its row function `phi`
on the half `v ⬝ (xᵀ T) = σ`. If `phi` is close to a constant sign `s` there, the column sketch in
direction `v` whose column function is `s` on the half `x ⬝ c = σ` and the old column function
elsewhere (`mixedColumnCompletion`) is close to the mixed cross: their distance is exactly half the
distance from `phi` to `s` on that half.

For three planes `n`, `a`, `b` that do not pass through a common point (`n + a + b ≠ 0`), and mixed
crosses with row directions the three pairwise common points, a common sign `s` exists
(`exists_commonSign_for_fanoCycle_selectedRowBranches`), and
`exists_commonSign_fanoCycle_columnCompletions` bounds the distance from each completed column
sketch to `g` by the distances from the three mixed crosses to `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- The column function equal to the constant `s` on the half `x ⬝ c = σ` and to `psi` elsewhere.
-/
def mixedColumnCompletion {p : ℕ} (x : NonzeroVector p) (sigma : F2)
    (s : Sign) (psi : (Fin p → F2) → Sign) : (Fin p → F2) → Sign :=
  fun c ↦ if dotProduct x.1 c = sigma then s else psi c

/-- The mixed cross and the column sketch with column function `mixedColumnCompletion x σ s psi`
differ only where the mixed cross uses its row function. That half has mass `1/2`, so their Hamming
distance is `1/2` times the distance from `phi` to `s` on the half `v ⬝ z = σ`
(`selectedRowHalfConstantDistance`). -/
theorem hammingDistance_mixedCross_columnCompletion
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin p → F2) → Sign) (s : Sign) :
    hammingDistance
        (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T)
        (fun T ↦ Cross.columnSketch v.1
          (mixedColumnCompletion x sigma s psi) T) =
      (1 / 2 : ℝ) * selectedRowHalfConstantDistance v sigma phi s := by
  unfold hammingDistance
  change Probability.avg (fun T : MatrixSpace p q ↦
      if Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T =
          Cross.columnSketch v.1 (mixedColumnCompletion x sigma s psi) T
        then 0 else 1) =
    (1 / 2 : ℝ) * selectedRowHalfConstantDistance v sigma phi s
  have hpoint : ∀ T : MatrixSpace p q,
      (if Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T =
          Cross.columnSketch v.1 (mixedColumnCompletion x sigma s psi) T
        then (0 : ℝ) else 1) =
      if hbranch : dotProduct v.1 (rowReadout x.1 T) = sigma then
        if phi (rowReadout x.1 T) = s then (0 : ℝ) else 1
      else 0 := by
    intro T
    have hcompat :=
      dotProduct_rowReadout_eq_dotProduct_columnReadout x.1 v.1 T
    by_cases hbranch : dotProduct v.1 (rowReadout x.1 T) = sigma
    · have hcolumn : dotProduct x.1 (columnReadout T v.1) = sigma := by
        rw [← hcompat]
        exact hbranch
      rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
      simp [mixedColumnCompletion, hbranch, hcolumn]
    · have hcolumn : dotProduct x.1 (columnReadout T v.1) ≠ sigma := by
        intro h
        apply hbranch
        rw [hcompat]
        exact h
      rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
      simp [mixedColumnCompletion, hbranch, hcolumn]
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        if Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T =
            Cross.columnSketch v.1 (mixedColumnCompletion x sigma s psi) T
          then 0 else 1) =
        Probability.avg (fun T : MatrixSpace p q ↦
          if hbranch : dotProduct v.1 (rowReadout x.1 T) = sigma then
            if phi (rowReadout x.1 T) = s then 0 else 1
          else 0) := by
      apply congrArg Probability.avg
      funext T
      exact hpoint T
    _ = Probability.avg (fun z : Fin q → F2 ↦
        if hbranch : dotProduct v.1 z = sigma then
          if phi z = s then 0 else 1
        else 0) := by
      exact avg_comp_nonzeroRowReadout x
        (fun z ↦ if hbranch : dotProduct v.1 z = sigma then
          if phi z = s then 0 else 1
        else 0)
    _ = (1 / 2 : ℝ) * selectedRowHalfConstantDistance v sigma phi s := by
      exact avg_extend_dotFiber_eq_half_mul_avg v sigma
        (fun z ↦ if phi z.1 = s then 0 else 1)

/-- The completed column sketch is within `mixedCrossAmbientError + (1/2) · d` of `g`, where `d` is
the distance from the row function to `s` on the half where it is used. -/
theorem hammingDistance_columnCompletion_le_mixedCrossAmbientError_add_half
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin p → F2) → Sign) (s : Sign)
    (g : MatrixSpace p q → Sign) :
    hammingDistance
        (fun T ↦ Cross.columnSketch v.1
          (mixedColumnCompletion x sigma s psi) T) g ≤
      mixedCrossAmbientError x v sigma phi psi g +
        (1 / 2 : ℝ) * selectedRowHalfConstantDistance v sigma phi s := by
  have htriangle := hammingDistance_triangle
    (fun T ↦ Cross.columnSketch v.1
      (mixedColumnCompletion x sigma s psi) T)
    (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T) g
  rw [hammingDistance_symm
    (fun T ↦ Cross.columnSketch v.1
      (mixedColumnCompletion x sigma s psi) T)
    (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T)] at htriangle
  rw [hammingDistance_mixedCross_columnCompletion] at htriangle
  change hammingDistance
      (fun T ↦ Cross.columnSketch v.1
        (mixedColumnCompletion x sigma s psi) T) g ≤
    hammingDistance
        (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T) g +
      (1 / 2 : ℝ) * selectedRowHalfConstantDistance v sigma phi s
  rw [add_comm]
  exact htriangle

/-- If the row function equals `s` on the half `v ⬝ z = σ`, the mixed cross equals, as a function
of matrices, the column sketch with column function `mixedColumnCompletion x σ s psi`. -/
theorem mixedCross_eq_columnCompletion_of_selectedRowHalf_constant
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin p → F2) → Sign) (s : Sign)
    (hconstant : ∀ z : DotFiber v.1 sigma, phi z.1 = s) :
    (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T) =
      fun T ↦ Cross.columnSketch v.1
        (mixedColumnCompletion x sigma s psi) T := by
  funext T
  have hcompat :=
    dotProduct_rowReadout_eq_dotProduct_columnReadout x.1 v.1 T
  by_cases hbranch : dotProduct v.1 (rowReadout x.1 T) = sigma
  · have hcolumn : dotProduct x.1 (columnReadout T v.1) = sigma := by
      rw [← hcompat]
      exact hbranch
    rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
    rw [hconstant ⟨rowReadout x.1 T, hbranch⟩]
    simp [mixedColumnCompletion, hcolumn]
  · have hcolumn : dotProduct x.1 (columnReadout T v.1) ≠ sigma := by
      intro h
      apply hbranch
      rw [hcompat]
      exact h
    rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
    simp [mixedColumnCompletion, hcolumn]

/-- Let `n`, `a`, `b` be three distinct planes with `n + a + b ≠ 0`, and consider mixed crosses with
row directions the common points of `(n, a)`, `(a, b)`, `(b, n)` and distances `eNA`, `eAB`, `eBN`
to `g`. There is one sign `s` such that the three completed column sketches are within
`eNA + 2 (eNA + eAB)`, `eAB + 4 (eNA + eAB)` and `eBN + 2 (eAB + eBN) + 4 (eNA + eAB)` of `g`. -/
theorem exists_commonSign_fanoCycle_columnCompletions
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2)
    (phiNA phiAB phiBN : FanoRowSketch q)
    (psiNA psiAB psiBN : (Fin 3 → F2) → Sign)
    (g : MatrixSpace 3 q → Sign) :
    ∃ s : Sign,
      hammingDistance
          (fun T ↦ Cross.columnSketch vNA.1
            (mixedColumnCompletion (fanoCommonPoint n a hna)
              sigmaNA s psiNA) T) g ≤
        mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
            sigmaNA phiNA psiNA g +
          2 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) ∧
      hammingDistance
          (fun T ↦ Cross.columnSketch vAB.1
            (mixedColumnCompletion (fanoCommonPoint a b hab)
              sigmaAB s psiAB) T) g ≤
        mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
            sigmaAB phiAB psiAB g +
          4 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) ∧
      hammingDistance
          (fun T ↦ Cross.columnSketch vBN.1
            (mixedColumnCompletion (fanoCommonPoint b n hnb.symm)
              sigmaBN s psiBN) T) g ≤
        mixedCrossAmbientError (fanoCommonPoint b n hnb.symm) vBN
            sigmaBN phiBN psiBN g +
          2 * (mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g +
            mixedCrossAmbientError (fanoCommonPoint b n hnb.symm) vBN
              sigmaBN phiBN psiBN g) +
          4 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) := by
  let eNA := mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
    sigmaNA phiNA psiNA g
  let eAB := mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
    sigmaAB phiAB psiAB g
  let eBN := mixedCrossAmbientError (fanoCommonPoint b n hnb.symm) vBN
    sigmaBN phiBN psiBN g
  obtain ⟨s, hsNA, hsAB, hsBN⟩ :=
    exists_commonSign_for_fanoCycle_selectedRowBranches
      n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
        phiNA phiAB phiBN psiNA psiAB psiBN g
  have hNA := hammingDistance_columnCompletion_le_mixedCrossAmbientError_add_half
    (fanoCommonPoint n a hna) vNA sigmaNA phiNA psiNA s g
  have hAB := hammingDistance_columnCompletion_le_mixedCrossAmbientError_add_half
    (fanoCommonPoint a b hab) vAB sigmaAB phiAB psiAB s g
  have hBN := hammingDistance_columnCompletion_le_mixedCrossAmbientError_add_half
    (fanoCommonPoint b n hnb.symm) vBN sigmaBN phiBN psiBN s g
  refine ⟨s, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- Let `n`, `a`, `b` be three distinct planes with `n + a + b ≠ 0`. If the three mixed crosses with
row directions the common points of `(n, a)`, `(a, b)`, `(b, n)` are equal as `Cross` values, then
there is one sign `s` such that each of them equals, as a function of matrices, its column
completion with `s`. Equality of `Cross` values forces equal row directions, and the three common
points of such a triple are distinct, so the hypotheses `hNAAB`, `hABBN` cannot hold as stated; the
proof uses only their consequence that the crosses agree as functions of matrices. -/
theorem exists_commonSign_fanoCycle_exact_columnCompletions
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2)
    (phiNA phiAB phiBN : FanoRowSketch q)
    (psiNA psiAB psiBN : (Fin 3 → F2) → Sign)
    (hNAAB :
      Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
          (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA =
        Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB)
    (hABBN :
      Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB =
        Cross.mixedCross (fanoCommonPoint b n hnb.symm).1 vBN.1
          (fanoCommonPoint b n hnb.symm).2 vBN.2 sigmaBN phiBN psiBN) :
    ∃ s : Sign,
      (fun T ↦ Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
          (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA T) =
        (fun T ↦ Cross.columnSketch vNA.1
          (mixedColumnCompletion (fanoCommonPoint n a hna)
            sigmaNA s psiNA) T) ∧
      (fun T ↦ Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB T) =
        (fun T ↦ Cross.columnSketch vAB.1
          (mixedColumnCompletion (fanoCommonPoint a b hab)
            sigmaAB s psiAB) T) ∧
      (fun T ↦ Cross.mixedCross (fanoCommonPoint b n hnb.symm).1 vBN.1
          (fanoCommonPoint b n hnb.symm).2 vBN.2 sigmaBN phiBN psiBN T) =
        fun T ↦ Cross.columnSketch vBN.1
          (mixedColumnCompletion (fanoCommonPoint b n hnb.symm)
            sigmaBN s psiBN) T := by
  obtain ⟨s, hsNA, hsAB, hsBN⟩ :=
    exists_common_constant_on_fanoCycle_selectedRowBranches
      n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
        phiNA phiAB phiBN psiNA psiAB psiBN hNAAB hABBN
  refine ⟨s, ?_, ?_, ?_⟩
  · exact mixedCross_eq_columnCompletion_of_selectedRowHalf_constant
      (fanoCommonPoint n a hna) vNA sigmaNA phiNA psiNA s hsNA
  · exact mixedCross_eq_columnCompletion_of_selectedRowHalf_constant
      (fanoCommonPoint a b hab) vAB sigmaAB phiAB psiAB s hsAB
  · exact mixedCross_eq_columnCompletion_of_selectedRowHalf_constant
      (fanoCommonPoint b n hnb.symm) vBN sigmaBN phiBN psiBN s hsBN

end
end Grassmann.BilinearForms
