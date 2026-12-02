import Grassmann.BilinearForms.Fano.MarkedCut.SmallComponentAssembly

/-!
# Structural classification of the marked Fano cut

A maximal family of pairwise disconnected representatives of the column-side components has zero,
one, two or three members. The four cases give, respectively: all seven planes are offset-type;
all column-side planes have one common column direction; two components with column directions
`vN`, `vA`, whose representatives' common point is the row direction of one of their local crosses;
or three components, where a row or mixed cross within `343 ε` of `g`, or a pure sketch within
`35 ε` of `g`, exists (`ε` the average distance from the local crosses to `g`). This is
`Cross.fanoMarkedCut_finalAssembly`; `Cross.fanoMarkedCut_quantitativeAssembly` adds the common
column functions and their cost bounds.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- Classification of the marked Fano cut under the residual bound `< 1/84` and the overlap bound
`< 1/504`. One of the following holds: every plane is offset-type; every column-side plane has one
column type `v`; there are two representatives `n ≠ a` of column types `vN`, `vA` whose common point
is the row direction of `localCross n` or `localCross a`, and every column-side plane is connected
to one of them with the corresponding column type; or a row or mixed cross whose row function is
the rounded overlap sketch is within `343 ε` of `g`, or a row or column sketch is within `35 ε` of
`g`, where `ε` is the average distance from the local crosses to `g`. -/
theorem fanoMarkedCut_finalAssembly
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504) :
    (∀ n, n ∈ fanoOffsetTypePlanes localCross) ∨
    (∃ v : NonzeroVector q,
      ∀ m, m ∉ fanoOffsetTypePlanes localCross →
        FanoColumnPlaneType localCross m v) ∨
    (∃ (n a : NonzeroVector 3) (vN vA : NonzeroVector q),
      ∃ hna : n ≠ a,
        FanoColumnPlaneType localCross n vN ∧
        FanoColumnPlaneType localCross a vA ∧
        ((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∨
          (localCross a).rowDirection? = some (fanoCommonPoint n a hna)) ∧
        ∀ m, m ∉ fanoOffsetTypePlanes localCross →
          (FanoColumnConnected localCross m n ∧
            FanoColumnPlaneType localCross m vN) ∨
          (FanoColumnConnected localCross m a ∧
            FanoColumnPlaneType localCross m vA)) ∨
    (((∃ x : NonzeroVector 3,
          hammingDistance
              (fun T ↦ Cross.rowSketch x.1
                (fanoRoundedConditionalOverlapSketch
                  (fun m T ↦ localCross m T) x) T) g ≤
            343 * Probability.avg (fun m : NonzeroVector 3 ↦
              hammingDistance (fun T ↦ localCross m T) g)) ∨
        ∃ (x : NonzeroVector 3) (v : NonzeroVector q) (sigma : F2)
            (psi : (Fin 3 → F2) → Sign),
          hammingDistance
              (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
                (fanoRoundedConditionalOverlapSketch
                  (fun m T ↦ localCross m T) x) psi T) g ≤
            343 * Probability.avg (fun m : NonzeroVector 3 ↦
              hammingDistance (fun T ↦ localCross m T) g)) ∨
      ((∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
          hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
            35 * Probability.avg (fun m : NonzeroVector 3 ↦
              hammingDistance (fun T ↦ localCross m T) g)) ∨
        ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
          hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
            35 * Probability.avg (fun m : NonzeroVector 3 ↦
              hammingDistance (fun T ↦ localCross m T) g))) := by
  obtain ⟨s, hsOutside, hsDisconnected, hsCard, hsCover⟩ :=
    exists_fanoColumnComponent_representatives localCross
  by_cases hzero : s.card = 0
  · left
    exact all_offsetType_of_componentRepresentatives_eq_empty
      localCross s hsCover (Finset.card_eq_zero.mp hzero)
  · by_cases hone : s.card = 1
    · right
      left
      obtain ⟨n, hs⟩ := Finset.card_eq_one.mp hone
      obtain ⟨v, _, hv⟩ :=
        exists_common_columnDirection_of_componentRepresentatives_eq_singleton
          localCross hresidual hoverlap s hsOutside hsCover n hs
      exact ⟨v, hv⟩
    · by_cases htwo : s.card = 2
      · right
        right
        left
        obtain ⟨n, a, hna, hs⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨vN, vA, hnColumn, haColumn, hboundary, hcomponents⟩ :=
          exists_two_columnDirections_of_componentRepresentatives_eq_pair
            localCross hresidual hoverlap s hsOutside hsDisconnected hsCover
              n a hna hs
        exact ⟨n, a, vN, vA, hna, hnColumn, haColumn, hboundary, hcomponents⟩
      · right
        right
        right
        have hthree : s.card = 3 := by
          omega
        obtain ⟨n, a, b, hna, hnb, hab, hs⟩ :=
          Finset.card_eq_three.mp hthree
        have hn : n ∈ s := by
          rw [hs]
          simp
        have ha : a ∈ s := by
          rw [hs]
          simp
        have hb : b ∈ s := by
          rw [hs]
          simp
        exact exists_stitchedCross_of_three_pairwise_disconnected_components
          localCross g s hsOutside hsDisconnected n a b hn ha hb hna hnb hab

end Cross

end
end Grassmann.BilinearForms
