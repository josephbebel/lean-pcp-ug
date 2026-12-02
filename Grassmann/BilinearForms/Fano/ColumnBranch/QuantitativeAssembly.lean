import Grassmann.BilinearForms.Fano.ColumnBranch.CutAssembly

/-!
# Quantitative classification of the marked Fano cut

For local crosses `localCross : NonzeroVector 3 → Cross 3 q` on the seven planes of `F₂³` and a
sign function `g`, let `ε = fanoMarkedCutAverageError localCross g` be the average distance from the
local crosses to `g`. Under the residual bound `< 1/84` and the overlap bound `< 1/504`, the column
side of the marked cut has zero, one, two or three components, and
`Cross.fanoMarkedCut_quantitativeAssembly` records what each case gives: all planes offset-type and
a local cross within `ε` of `g`; or, for each component, a column function installed at cost
`49 ε` per plane with the rewritten representative within `56 ε` of `g`, together with (for two
and three components) a row or mixed cross within `343 ε`, or a pure sketch within `35 ε`, of `g`.

The corollary `Cross.exists_cross_hammingDistance_le_of_fanoMarkedCut` extracts in every case one
generalized cross within `343 ε` of `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- The average over the seven Fano planes of the Hamming distance from the local cross to `g`. -/
def fanoMarkedCutAverageError {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun m : NonzeroVector 3 ↦
    hammingDistance (fun T ↦ localCross m T) g)

/-- The plane `root` has Fano column type `v`, and `localCross root` with its column function
replaced by `kappa` is within `56 ε` of `g` (`ε = fanoMarkedCutAverageError localCross g`). -/
def FanoControlledColumnRoot {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) (root : NonzeroVector 3)
    (v : NonzeroVector q) (kappa : (Fin 3 → F2) → Sign) : Prop :=
  FanoColumnPlaneType localCross root v ∧
    hammingDistance
        (fun T ↦ replaceColumnBranch (localCross root) kappa T) g ≤
      56 * fanoMarkedCutAverageError localCross g

/-- The plane `m` is `FanoColumnConnected` to `root`, has Fano column type `v`, and replacing the
column function of `localCross m` by `kappa` moves it by at most `49 ε`
(`ε = fanoMarkedCutAverageError localCross g`). -/
def FanoPlaneAssignedToColumnBranch {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) (m root : NonzeroVector 3)
    (v : NonzeroVector q) (kappa : (Fin 3 → F2) → Sign) : Prop :=
  FanoColumnConnected localCross m root ∧
    FanoColumnPlaneType localCross m v ∧
    hammingDistance (fun T ↦ localCross m T)
        (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
      49 * fanoMarkedCutAverageError localCross g

/-- For some point `x`, the row sketch in direction `x`, or some mixed cross with row direction
`x`, whose row function is the rounded overlap sketch `fanoRoundedConditionalOverlapSketch` at `x`,
is within `343 ε` of `g` (`ε = fanoMarkedCutAverageError localCross g`). -/
def FanoDecodedAlignedCrossClose {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  (∃ x : NonzeroVector 3,
      hammingDistance
          (fun T ↦ Cross.rowSketch x.1
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) T) g ≤
        343 * fanoMarkedCutAverageError localCross g) ∨
    ∃ (x : NonzeroVector 3) (v : NonzeroVector q) (sigma : F2)
        (psi : (Fin 3 → F2) → Sign),
      hammingDistance
          (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) psi T) g ≤
        343 * fanoMarkedCutAverageError localCross g

/-- Some row sketch or some column sketch is within `35 ε` of `g`
(`ε = fanoMarkedCutAverageError localCross g`). This is the outcome of the cyclic
three-component case. -/
def FanoPureCrossClose {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  (∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
      hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
        35 * fanoMarkedCutAverageError localCross g) ∨
    ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
      hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
        35 * fanoMarkedCutAverageError localCross g

/-- `FanoDecodedAlignedCrossClose` or `FanoPureCrossClose`: the outcome of the three-component case.
-/
def FanoStitchedCrossClose {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  FanoDecodedAlignedCrossClose localCross g ∨ FanoPureCrossClose localCross g

/-- The outcome when all seven planes are offset-type: they are, and some local cross is within
`fanoMarkedCutAverageError localCross g` of `g`. -/
def FanoAllOffsetCrossOutcome {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  (∀ n, n ∈ fanoOffsetTypePlanes localCross) ∧
    ∃ root : NonzeroVector 3,
      root ∈ fanoOffsetTypePlanes localCross ∧
      hammingDistance (fun T ↦ localCross root T) g ≤
        fanoMarkedCutAverageError localCross g

/-- The outcome when the column side has one component: a representative `root` with column
direction `v` and column function `kappa` satisfying `FanoControlledColumnRoot`, to which every
column-side plane is assigned (`FanoPlaneAssignedToColumnBranch`). -/
def FanoSingletonBranchOutcome {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  ∃ (root : NonzeroVector 3) (v : NonzeroVector q)
      (kappa : (Fin 3 → F2) → Sign),
    FanoControlledColumnRoot localCross g root v kappa ∧
      ∀ m, m ∉ fanoOffsetTypePlanes localCross →
        FanoPlaneAssignedToColumnBranch localCross g m root v kappa

/-- The outcome when the column side has two components: distinct representatives `n`, `a`, each
with a column direction and column function satisfying `FanoControlledColumnRoot`, every
column-side plane assigned to one of them, and `FanoDecodedAlignedCrossClose`. -/
def FanoPairBranchOutcome {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  ∃ (n a : NonzeroVector 3) (vN vA : NonzeroVector q)
      (kappaN kappaA : (Fin 3 → F2) → Sign),
    n ≠ a ∧
      FanoControlledColumnRoot localCross g n vN kappaN ∧
      FanoControlledColumnRoot localCross g a vA kappaA ∧
      (∀ m, m ∉ fanoOffsetTypePlanes localCross →
        FanoPlaneAssignedToColumnBranch localCross g m n vN kappaN ∨
        FanoPlaneAssignedToColumnBranch localCross g m a vA kappaA) ∧
      FanoDecodedAlignedCrossClose localCross g

/-- The outcome when the column side has three components: distinct representatives `n`, `a`, `b`,
each with a column direction and column function satisfying `FanoControlledColumnRoot`, every
column-side plane assigned to one of them, and `FanoStitchedCrossClose`. -/
def FanoTripleBranchOutcome {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) : Prop :=
  ∃ (n a b : NonzeroVector 3) (vN vA vB : NonzeroVector q)
      (kappaN kappaA kappaB : (Fin 3 → F2) → Sign),
    n ≠ a ∧ n ≠ b ∧ a ≠ b ∧
      FanoControlledColumnRoot localCross g n vN kappaN ∧
      FanoControlledColumnRoot localCross g a vA kappaA ∧
      FanoControlledColumnRoot localCross g b vB kappaB ∧
      (∀ m, m ∉ fanoOffsetTypePlanes localCross →
        FanoPlaneAssignedToColumnBranch localCross g m n vN kappaN ∨
        FanoPlaneAssignedToColumnBranch localCross g m a vA kappaA ∨
        FanoPlaneAssignedToColumnBranch localCross g m b vB kappaB) ∧
      FanoStitchedCrossClose localCross g

/-- If all seven planes are offset-type, some local cross is within the average distance
`fanoMarkedCutAverageError localCross g` of `g`. -/
theorem exists_close_localCross_of_all_offset
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hall : ∀ n, n ∈ fanoOffsetTypePlanes localCross) :
    FanoAllOffsetCrossOutcome localCross g := by
  let localError : NonzeroVector 3 → ℝ := fun n ↦
    hammingDistance (fun T ↦ localCross n T) g
  obtain ⟨root, hroot⟩ := exists_le_avg localError
  refine ⟨hall, root, hall root, ?_⟩
  exact hroot

/-- Classification of the marked Fano cut: under the residual bound `< 1/84` and the overlap bound
`< 1/504`, one of `FanoAllOffsetCrossOutcome`, `FanoSingletonBranchOutcome`,
`FanoPairBranchOutcome` and `FanoTripleBranchOutcome` holds, according to the number of
components of the column side. -/
theorem fanoMarkedCut_quantitativeAssembly
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504) :
    FanoAllOffsetCrossOutcome localCross g ∨
      FanoSingletonBranchOutcome localCross g ∨
      FanoPairBranchOutcome localCross g ∨
      FanoTripleBranchOutcome localCross g := by
  obtain ⟨s, hsOutside, hsDisconnected, hsCard, hsCover⟩ :=
    exists_fanoColumnComponent_representatives localCross
  by_cases hzero : s.card = 0
  · left
    apply exists_close_localCross_of_all_offset
    exact all_offsetType_of_componentRepresentatives_eq_empty
      localCross s hsCover (Finset.card_eq_zero.mp hzero)
  · by_cases hone : s.card = 1
    · right
      left
      obtain ⟨n, hs⟩ := Finset.card_eq_one.mp hone
      obtain ⟨v, kappa, hnColumn, hnClose, hall⟩ :=
        exists_commonColumnBranch_of_componentRepresentatives_eq_singleton
          localCross g hresidual hoverlap s hsOutside hsCover n hs
      refine ⟨n, v, kappa, ⟨hnColumn, hnClose⟩, ?_⟩
      intro m hmOutside
      obtain ⟨r, hr, hmr⟩ := hsCover m hmOutside
      have hrn : r = n := by
        rw [hs] at hr
        simp at hr
        exact hr
      subst r
      obtain ⟨hmColumn, hmReplace⟩ := hall m hmOutside
      exact ⟨hmr, hmColumn, hmReplace⟩
    · by_cases htwo : s.card = 2
      · right
        right
        left
        obtain ⟨n, a, hna, hs⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨vN, vA, kappaN, kappaA, hnColumn, haColumn,
            hboundary, hnClose, haClose, hcomponents⟩ :=
          exists_commonColumnBranches_of_componentRepresentatives_eq_pair
            localCross g hresidual hoverlap s hsOutside hsDisconnected hsCover
              n a hna hs
        have hdecoded :=
          exists_decoded_alignedCross_of_componentRepresentatives_eq_pair
            localCross g hresidual hoverlap s hsOutside hsDisconnected hsCover
              n a hna hs
        refine ⟨n, a, vN, vA, kappaN, kappaA, hna,
          ⟨hnColumn, hnClose⟩, ⟨haColumn, haClose⟩, ?_, hdecoded⟩
        intro m hmOutside
        exact hcomponents m hmOutside
      · right
        right
        right
        have hthree : s.card = 3 := by
          omega
        obtain ⟨n, a, b, hna, hnb, hab, hs⟩ :=
          Finset.card_eq_three.mp hthree
        obtain ⟨vN, vA, vB, kappaN, kappaA, kappaB,
            hnColumn, haColumn, hbColumn, hnClose, haClose, hbClose,
            hcomponents, hstitched⟩ :=
          exists_commonColumnBranches_and_stitchedCross_of_representatives_eq_triple
            localCross g hresidual hoverlap s hsOutside hsDisconnected hsCover
              n a b hna hnb hab hs
        refine ⟨n, a, b, vN, vA, vB, kappaN, kappaA, kappaB,
          hna, hnb, hab, ⟨hnColumn, hnClose⟩, ⟨haColumn, haClose⟩,
          ⟨hbColumn, hbClose⟩, ?_, hstitched⟩
        intro m hmOutside
        exact hcomponents m hmOutside

/-- Under the residual bound `< 1/84` and the overlap bound `< 1/504`, some generalized cross is
within `343` times the average distance `fanoMarkedCutAverageError localCross g` of `g`. -/
theorem exists_cross_hammingDistance_le_of_fanoMarkedCut
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504) :
    ∃ G : Cross 3 q,
      hammingDistance (fun T ↦ G T) g ≤
        343 * fanoMarkedCutAverageError localCross g := by
  have herrorNonneg : 0 ≤ fanoMarkedCutAverageError localCross g := by
    unfold fanoMarkedCutAverageError
    apply Probability.avg_nonneg
    intro n
    exact hammingDistance_nonneg _ _
  have hdecodedWitness : FanoDecodedAlignedCrossClose localCross g →
      ∃ G : Cross 3 q,
        hammingDistance (fun T ↦ G T) g ≤
          343 * fanoMarkedCutAverageError localCross g := by
    intro hdecoded
    rcases hdecoded with hrow | hmixed
    · obtain ⟨x, hx⟩ := hrow
      exact ⟨Cross.rowSketch x.1
        (fanoRoundedConditionalOverlapSketch
          (fun m T ↦ localCross m T) x), hx⟩
    · obtain ⟨x, v, sigma, psi, hx⟩ := hmixed
      exact ⟨Cross.mixedCross x.1 v.1 x.2 v.2 sigma
        (fanoRoundedConditionalOverlapSketch
          (fun m T ↦ localCross m T) x) psi, hx⟩
  have hpureWitness : FanoPureCrossClose localCross g →
      ∃ G : Cross 3 q,
        hammingDistance (fun T ↦ G T) g ≤
          343 * fanoMarkedCutAverageError localCross g := by
    intro hpure
    rcases hpure with hrow | hcolumn
    · obtain ⟨x, phi, hx⟩ := hrow
      refine ⟨Cross.rowSketch x.1 phi, ?_⟩
      calc
        hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
            35 * fanoMarkedCutAverageError localCross g := hx
        _ ≤ 343 * fanoMarkedCutAverageError localCross g := by
          nlinarith
    · obtain ⟨v, psi, hv⟩ := hcolumn
      refine ⟨Cross.columnSketch v.1 psi, ?_⟩
      calc
        hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
            35 * fanoMarkedCutAverageError localCross g := hv
        _ ≤ 343 * fanoMarkedCutAverageError localCross g := by
          nlinarith
  rcases fanoMarkedCut_quantitativeAssembly
      localCross g hresidual hoverlap with
    hallOffset | hsingleton | hpair | htriple
  · obtain ⟨hall, root, hrootOffset, hroot⟩ := hallOffset
    refine ⟨localCross root, ?_⟩
    calc
      hammingDistance (fun T ↦ localCross root T) g ≤
          fanoMarkedCutAverageError localCross g := hroot
      _ ≤ 343 * fanoMarkedCutAverageError localCross g := by
        nlinarith
  · obtain ⟨root, v, kappa, hroot, hcomponents⟩ := hsingleton
    refine ⟨replaceColumnBranch (localCross root) kappa, ?_⟩
    calc
      hammingDistance
          (fun T ↦ replaceColumnBranch (localCross root) kappa T) g ≤
        56 * fanoMarkedCutAverageError localCross g := hroot.2
      _ ≤ 343 * fanoMarkedCutAverageError localCross g := by
        nlinarith
  · obtain ⟨n, a, vN, vA, kappaN, kappaA, hna,
        hnRoot, haRoot, hcomponents, hdecoded⟩ := hpair
    exact hdecodedWitness hdecoded
  · obtain ⟨n, a, b, vN, vA, vB, kappaN, kappaA, kappaB,
        hna, hnb, hab, hnRoot, haRoot, hbRoot, hcomponents,
        hdecoded | hpure⟩ := htriple
    · exact hdecodedWitness hdecoded
    · exact hpureWitness hpure

end Cross

end
end Grassmann.BilinearForms
