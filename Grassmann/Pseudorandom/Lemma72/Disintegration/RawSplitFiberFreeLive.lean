import Grassmann.Pseudorandom.Lemma72.Disintegration.AdaptedPrefixRawSplitFiber

/-!
# Raw split fibers and free semantic live averages

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), assignments are
written in basis-(26) coordinates (*semantic*) or form-(18) coordinates (*raw*), split into static
coordinates (held fixed) and live coordinates (the variables that §7 Fourier-expands). Averages
over the raw fibers `FixedSemanticStaticRawSplitFiber` over fixed semantic static assignments are
rewritten as averages over the free semantic live coordinate, and a pair of raw fiber assignments
is replaced by an anchor and a semantic live difference. Applied to the `M₁` and `M₃` coefficient
squares, this writes their product at fixed semantic static assignments as a joint
anchor/difference average.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Four-fold reindexing: a quadruple nested average over two pairs of
raw fibers (one pair over `firstStatic`, one pair over `thirdStatic`) of a weight `G` of the four
raw points equals the quadruple average over four free semantic live points, with `G` evaluated
at their images under `semanticRawSplitAssignmentEquiv`. -/
theorem MainTheorem.Eq30.avg_avg_avg_avg_fixedSemanticStaticRawSplitFiber_eq_avg_avg_avg_avg_semanticLive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (G :
      (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) →
        (HVertex (termOneD1StaticIndex data) V ×
            HVertex (termOneD1LiveIndex data) V) →
          (HVertex (termOneD1StaticIndex data) V ×
              HVertex (termOneD1LiveIndex data) V) →
            (HVertex (termOneD1StaticIndex data) V ×
                HVertex (termOneD1LiveIndex data) V) → ℝ) :
    Probability.avg (fun firstAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic =>
      Probability.avg (fun thirdAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G firstAnchor.1 thirdAnchor.1
              firstCompanion.1 thirdCompanion.1)))) =
      Probability.avg (fun firstLive :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun thirdLive :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun firstCompanionLive :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdCompanionLive :
                HVertex data.source.simultaneousLiveIndex V =>
              G
                (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal (firstStatic, firstLive))
                (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal (thirdStatic, thirdLive))
                (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal (firstStatic, firstCompanionLive))
                (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal (thirdStatic, thirdCompanionLive)))))) := by
  classical
  let e1 := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal firstStatic
  let e3 := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal thirdStatic
  have he1 (live : HVertex data.source.simultaneousLiveIndex V) :
      (e1 live).1 =
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (firstStatic, live) := rfl
  have he3 (live : HVertex data.source.simultaneousLiveIndex V) :
      (e3 live).1 =
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (thirdStatic, live) := rfl
  calc
    _ = Probability.avg (fun firstLive :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G (e1 firstLive).1 thirdAnchor.1
              firstCompanion.1 thirdCompanion.1)))) := by
      exact (avg_comp_equiv e1 (fun firstAnchor =>
        Probability.avg (fun thirdAnchor :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          Probability.avg (fun firstCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal firstStatic =>
            Probability.avg (fun thirdCompanion :
                MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                  data hnormal thirdStatic =>
              G firstAnchor.1 thirdAnchor.1
                firstCompanion.1 thirdCompanion.1))))).symm
    _ = Probability.avg (fun firstLive :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdLive :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G (e1 firstLive).1 (e3 thirdLive).1
              firstCompanion.1 thirdCompanion.1)))) := by
      apply Probability.avg_eq_of_const
      intro firstLive
      exact (avg_comp_equiv e3 (fun thirdAnchor =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G (e1 firstLive).1 thirdAnchor.1
              firstCompanion.1 thirdCompanion.1)))).symm
    _ = Probability.avg (fun firstLive :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdLive :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun firstCompanionLive :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G (e1 firstLive).1 (e3 thirdLive).1
              (e1 firstCompanionLive).1 thirdCompanion.1)))) := by
      apply Probability.avg_eq_of_const
      intro firstLive
      apply Probability.avg_eq_of_const
      intro thirdLive
      exact (avg_comp_equiv e1 (fun firstCompanion :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun thirdCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          G (e1 firstLive).1 (e3 thirdLive).1
            firstCompanion.1 thirdCompanion.1))).symm
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro firstLive
      apply Probability.avg_eq_of_const
      intro thirdLive
      apply Probability.avg_eq_of_const
      intro firstCompanionLive
      rw [he1 firstLive, he3 thirdLive, he1 firstCompanionLive]
      exact (avg_comp_equiv e3 (fun thirdCompanion :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        G
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (firstStatic, firstLive))
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (thirdStatic, thirdLive))
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (firstStatic, firstCompanionLive))
          thirdCompanion.1)).symm

/-- The source-side reduction of the Lemma 7.2 integrand: at fixed
semantic static assignments, the four nested averages over raw fibers become
four nested averages over the free semantic live coordinate. The raw row
factors become the paper split-row factors at the corresponding
semantic static/live points, and the transported semantic live differences
become sums of the free semantic live variables. -/
theorem MainTheorem.Eq30.avg_avg_avg_avg_fixedSemanticStaticRawSplitFiberRowOrthogonality_eq_avg_avg_avg_avg_semanticLive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun firstAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic =>
      Probability.avg (fun thirdAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            termOneD1CommonAmbientSplitRowFactor data F 0
                  firstAnchor.1.1 firstAnchor.1.2 *
                termOneD1CommonAmbientSplitRowFactor data F 0
                  firstCompanion.1.1 firstCompanion.1.2 *
              (termOneD1CommonAmbientSplitRowFactor data F 2
                  thirdAnchor.1.1 thirdAnchor.1.2 *
                termOneD1CommonAmbientSplitRowFactor data F 2
                  thirdCompanion.1.1 thirdCompanion.1.2) *
              termOneRoleOrthogonalityProduct
                (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                  (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                      data hnormal).symm firstAnchor.1).2 +
                    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm firstCompanion.1).2))
                (tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
                  (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                      data hnormal).symm thirdAnchor.1).2 +
                    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm thirdCompanion.1).2)))))) =
      Probability.avg (fun firstLive :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun thirdLive :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun firstCompanionLive :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdCompanionLive :
                HVertex data.source.simultaneousLiveIndex V =>
              MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 0 firstStatic firstLive *
                  MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 0 firstStatic
                    firstCompanionLive *
                (MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 2 thirdStatic thirdLive *
                  MainTheorem.Eq30.paperSplitRowFactor
                    data F (data.paperRows hnormal) 2 thirdStatic
                    thirdCompanionLive) *
                termOneRoleOrthogonalityProduct
                  (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                    (firstLive + firstCompanionLive))
                  (tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
                    (thirdLive + thirdCompanionLive)))))) := by
  classical
  rw [MainTheorem.Eq30.avg_avg_avg_avg_fixedSemanticStaticRawSplitFiber_eq_avg_avg_avg_avg_semanticLive
    data hnormal firstStatic thirdStatic
    (fun a1 a3 c1 c3 =>
      termOneD1CommonAmbientSplitRowFactor data F 0 a1.1 a1.2 *
          termOneD1CommonAmbientSplitRowFactor data F 0 c1.1 c1.2 *
        (termOneD1CommonAmbientSplitRowFactor data F 2 a3.1 a3.2 *
          termOneD1CommonAmbientSplitRowFactor data F 2 c3.1 c3.2) *
        termOneRoleOrthogonalityProduct
          (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
            (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal).symm a1).2 +
              ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm c1).2))
          (tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
            (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal).symm a3).2 +
              ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm c3).2)))]
  apply Probability.avg_eq_of_const
  intro firstLive
  apply Probability.avg_eq_of_const
  intro thirdLive
  apply Probability.avg_eq_of_const
  intro firstCompanionLive
  apply Probability.avg_eq_of_const
  intro thirdCompanionLive
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [← MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment
        data hnormal F 0 firstStatic firstLive,
      ← MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment
        data hnormal F 0 firstStatic firstCompanionLive,
      ← MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment
        data hnormal F 2 thirdStatic thirdLive,
      ← MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment
        data hnormal F 2 thirdStatic thirdCompanionLive]


/-- Reindex the two semantic anchors in the `M₁`/`M₃` square product through
their raw fibers, keeping the two semantic difference variables of the signed role sum. -/
theorem MainTheorem.Eq30.avg_twoSemanticAnchors_eq_rawSplitFibers
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (weight :
      (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) →
        (HVertex (termOneD1StaticIndex data) V ×
            HVertex (termOneD1LiveIndex data) V) →
          HVertex data.source.simultaneousLiveIndex V →
            HVertex data.source.simultaneousLiveIndex V → ℝ) :
    Probability.avg (fun firstAnchor :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdAnchor :
          HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun firstDifference :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun thirdDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            weight
              (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal (firstStatic, firstAnchor))
              (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal (thirdStatic, thirdAnchor))
              firstDifference thirdDifference)))) =
      Probability.avg (fun firstAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun thirdAnchor :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          Probability.avg (fun firstDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdDifference :
                HVertex data.source.simultaneousLiveIndex V =>
              weight firstAnchor.1 thirdAnchor.1
                firstDifference thirdDifference)))) := by
  let firstEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal firstStatic
  let thirdEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal thirdStatic
  let firstWeight :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic → ℝ :=
    fun firstAnchor =>
      Probability.avg (fun thirdAnchor :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun firstDifference :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun thirdDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            weight firstAnchor.1 (thirdEquiv thirdAnchor).1
              firstDifference thirdDifference)))
  calc
    _ = Probability.avg firstWeight := by
      change Probability.avg (fun firstAnchor =>
        firstWeight (firstEquiv firstAnchor)) = Probability.avg firstWeight
      exact avg_comp_equiv firstEquiv firstWeight
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro firstAnchor
      let thirdWeight :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic → ℝ :=
        fun thirdAnchor =>
          Probability.avg (fun firstDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdDifference :
                HVertex data.source.simultaneousLiveIndex V =>
              weight firstAnchor.1 thirdAnchor.1
                firstDifference thirdDifference))
      change Probability.avg (fun thirdAnchor =>
        thirdWeight (thirdEquiv thirdAnchor)) = Probability.avg thirdWeight
      exact avg_comp_equiv thirdEquiv thirdWeight

/-- At fixed semantic static assignments, the product of the `M₁` and
`M₃` partial-Fourier squares equals the joint raw-anchor/difference average, with both signed role
characters evaluated at their semantic differences. This is the square-level coordinate change
in Lemma 7.2. -/
theorem MainTheorem.Eq30.paperSplitRowSquarePair_eq_rawAnchorDifferences
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (firstFrequency thirdFrequency :
      data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 0 firstStatic firstFrequency ^ 2 *
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
          (data.paperRows hnormal) 2 thirdStatic thirdFrequency ^ 2 =
      Probability.avg (fun firstAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun thirdAnchor :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          Probability.avg (fun firstDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdDifference :
                HVertex data.source.simultaneousLiveIndex V =>
              let firstCompanion := firstAnchor.1 +
                MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal firstDifference
              let thirdCompanion := thirdAnchor.1 +
                MainTheorem.Eq30.semanticLiveRawSplitAssignment
                  data hnormal thirdDifference
              termOneD1CommonAmbientSplitRowFactor data F 0
                      firstAnchor.1.1 firstAnchor.1.2 *
                    termOneD1CommonAmbientSplitRowFactor data F 0
                      firstCompanion.1 firstCompanion.2 *
                  hCharacter B firstFrequency firstDifference *
                (termOneD1CommonAmbientSplitRowFactor data F 2
                        thirdAnchor.1.1 thirdAnchor.1.2 *
                      termOneD1CommonAmbientSplitRowFactor data F 2
                        thirdCompanion.1 thirdCompanion.2 *
                    hCharacter B thirdFrequency thirdDifference))))) := by
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_affineStaticKernelAverage
    data hnormal hb B F]
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_affineStaticKernelAverage
    data hnormal hb B F]
  simp_rw [termOneD1StaticPrefixTail_affineRepresentative_eq data hb]
  simp_rw [avg_mul_hCharacter_sq_eq_anchorDifference]
  rw [← avg_avg_mul_separable]
  simp_rw [← avg_avg_mul_separable]
  simp_rw [
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_anchor_add_difference
      data hnormal]
  let weight :
      (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) →
        (HVertex (termOneD1StaticIndex data) V ×
            HVertex (termOneD1LiveIndex data) V) →
          HVertex data.source.simultaneousLiveIndex V →
            HVertex data.source.simultaneousLiveIndex V → ℝ :=
    fun firstAnchor thirdAnchor firstDifference thirdDifference =>
      let firstCompanion := firstAnchor +
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (0, firstDifference)
      let thirdCompanion := thirdAnchor +
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (0, thirdDifference)
      termOneD1CommonAmbientSplitRowFactor data F 0
              firstAnchor.1 firstAnchor.2 *
            termOneD1CommonAmbientSplitRowFactor data F 0
              firstCompanion.1 firstCompanion.2 *
          hCharacter B firstFrequency firstDifference *
        (termOneD1CommonAmbientSplitRowFactor data F 2
                thirdAnchor.1 thirdAnchor.2 *
              termOneD1CommonAmbientSplitRowFactor data F 2
                thirdCompanion.1 thirdCompanion.2 *
            hCharacter B thirdFrequency thirdDifference)
  change Probability.avg (fun firstAnchor =>
      Probability.avg (fun thirdAnchor =>
        Probability.avg (fun firstDifference =>
          Probability.avg (fun thirdDifference =>
            weight
              (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal (firstStatic, firstAnchor))
              (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal (thirdStatic, thirdAnchor))
              firstDifference thirdDifference)))) =
    Probability.avg (fun firstAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic =>
      Probability.avg (fun thirdAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        Probability.avg (fun firstDifference =>
          Probability.avg (fun thirdDifference =>
            weight firstAnchor.1 thirdAnchor.1
              firstDifference thirdDifference))))
  exact MainTheorem.Eq30.avg_twoSemanticAnchors_eq_rawSplitFibers
    data hnormal firstStatic thirdStatic weight

/-- At a fixed semantic static assignment, an average over pairs of raw fiber assignments equals
the average over an anchor fiber assignment and one semantic live difference.

This is the anchor/difference change of variables used for each of the
two coefficient squares in Lemma 7.2. The second raw assignment is the companion, built
through `fixedSemanticStaticRawSplitEquiv`; its raw static component in general differs from
that of the anchor. -/
theorem MainTheorem.Eq30.avg_pair_fixedSemanticStaticRawSplitFiber_eq_anchorDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (weight :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal static →
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal static → ℝ) :
    Probability.avg (fun first :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal static =>
      Probability.avg (fun second :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal static =>
        weight first second)) =
      Probability.avg (fun anchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal static =>
        Probability.avg (fun difference :
            HVertex data.source.simultaneousLiveIndex V =>
          let e := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
            data hnormal static
          weight anchor (e (e.symm anchor + difference)))) := by
  classical
  apply Probability.avg_eq_of_const
  intro anchor
  let e := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal static
  let translate :
      HVertex data.source.simultaneousLiveIndex V ≃
        HVertex data.source.simultaneousLiveIndex V := {
    toFun := fun difference => e.symm anchor + difference
    invFun := fun live => e.symm anchor + live
    left_inv := by
      intro difference
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    right_inv := by
      intro live
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }
  calc
    Probability.avg (fun second => weight anchor second) =
        Probability.avg (fun live => weight anchor (e live)) := by
      exact (avg_comp_equiv e (fun second => weight anchor second)).symm
    _ = Probability.avg (fun difference =>
        weight anchor (e (e.symm anchor + difference))) := by
      exact (avg_comp_equiv translate
        (fun live => weight anchor (e live))).symm


end Grassmann.Pseudorandom
