import UniqueGames.KMS.ExplicitGame.Basic
import UniqueGames.KMS.Reduction

/-!
# The explicit catalogue game satisfies the same promises as the global block game

In the Khot–Minzer–Safra (KMS) reduction, the explicit catalogue game
`canonicalCatalogueBundledGame` numbers its vertices by the normalized candidate catalogue, while
the bundled global block game numbers them by `Fintype.equivFin`. This file proves that the two
agree on the target promises: having a `(j, δ)` coloring (`BundledHasJDeltaColoring`), and the
completeness and soundness promises `JDeltaYes` and `JDeltaNo` (nonempty vertex set, alphabet
size `2 ^ ell`, quotient size `2 ^ (ell - 1)`, and, respectively, a `(1, 1 - δ)` coloring or no
`(j, δ)` coloring). The statements are given first for the source table `sourceTableEncode I` of
a bundled source `I`, then for an arbitrary source table satisfying the regularity conditions.
These are statements about the games; they do not provide a machine evaluating the catalogue game.
-/

namespace UniqueGames.KMS
namespace ExecutableExplicitGame

open Classical
open DKKMS
open DKKMS.ThreeLin
open ExecutableCandidateEnumeration
open ExecutableSourceEncoding
open GlobalColoring
open OuterPoints
open Reduction
open TransitiveGame

noncomputable section

/-! ## Regularity of the encoded source table -/

/-- The source table `sourceTableEncode I` of a bundled regular source satisfies the three
regularity conditions: three variables per equation, at most one variable shared by two
distinct equations, and every variable in five equations. -/
theorem sourceTableEncode_promises (I : BundledThreeLin) :
    (∀ e : Fin I.m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset
        (ExecutableSourceEncoding.Raw.sourceTableEncode I) e).card = 3) ∧
    (∀ e e' : Fin I.m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset
        (ExecutableSourceEncoding.Raw.sourceTableEncode I) e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset
          (ExecutableSourceEncoding.Raw.sourceTableEncode I) e').card ≤ 1) ∧
    (∀ i : Fin I.n,
      (Finset.univ.filter
        (fun e : Fin I.m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset
            (ExecutableSourceEncoding.Raw.sourceTableEncode I) e)).card = 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [ExecutableSourceEncoding.Raw.sourceTableVarsFinset_encode]
    exact I.inst.card_vars e
  · intro e e' hne
    simpa only [ExecutableSourceEncoding.Raw.sourceTableVarsFinset_encode] using
      I.regular.thin e e' hne
  · intro i
    simpa only [ExecutableSourceEncoding.Raw.sourceTableVarsFinset_encode] using
      I.regular.degree i

/-! ## Coloring transport -/

/-- The catalogue game of `sourceTableEncode I` has a `(j, δ)` coloring if and only if the bundled
global block game of `I` has one. -/
theorem canonicalCatalogueBundledHasJDeltaColoring_iff_bundle
    {ell k : ℕ} (I : BundledThreeLin) (hell : 1 ≤ ell)
    (j : ℕ) (δ : ℝ) :
    BundledHasJDeltaColoring
        (canonicalCatalogueBundledGame (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableEncode I)
          (sourceTableEncode_promises I).1
          (sourceTableEncode_promises I).2.1
          (sourceTableEncode_promises I).2.2 hell) j δ ↔
      BundledHasJDeltaColoring
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)) j δ := by
  have hsrc := ExecutableSourceEncoding.Raw.sourceTableToBundled_encode I
    (sourceTableEncode_promises I).1
    (sourceTableEncode_promises I).2.1
    (sourceTableEncode_promises I).2.2
  rw [canonicalCatalogueBundledHasJDeltaColoring_iff
    (ExecutableSourceEncoding.Raw.sourceTableEncode I)
    (sourceTableEncode_promises I).1
    (sourceTableEncode_promises I).2.1
    (sourceTableEncode_promises I).2.2 hell j δ]
  rw [hsrc]
  let α := GlobalBlockVertex I.inst ell k
  let G := globalBlockGame (inst := I.inst) (ell := ell) (k := k)
    I.regular.thin hell
  change
    (∃ X : Finset α,
      ∃ A : α → Finset (Fin (2 ^ ell)), JDeltaColoring G X A j δ) ↔
      BundledHasJDeltaColoring (bundleGame G) j δ
  constructor
  · rintro ⟨X, A, hA⟩
    let e := Fintype.equivFin α
    refine ⟨pushSupport e X, pushLists e A, ?_⟩
    change JDeltaColoring (transportGame e G)
      (pushSupport e X) (pushLists e A) j δ
    exact jDeltaColoring_push e G X A hA
  · rintro ⟨X, A, hA⟩
    let e := Fintype.equivFin α
    have hA' : JDeltaColoring (transportGame e G) X A j δ := by
      exact hA
    exact ⟨pullSupport e X, pullLists e A,
      jDeltaColoring_pull e G X A hA'⟩

/-! ## The completeness and soundness promises -/

/-- The catalogue game of `sourceTableEncode I` satisfies the completeness promise `JDeltaYes` if
and only if the bundled global block game of `I` does. -/
theorem canonicalCatalogueJDeltaYes_iff_bundle
    {ell k : ℕ} (I : BundledThreeLin) (hell : 1 ≤ ell)
    (δ : ℝ) :
    JDeltaYes ell δ
        (canonicalCatalogueBundledGame (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableEncode I)
          (sourceTableEncode_promises I).1
          (sourceTableEncode_promises I).2.1
          (sourceTableEncode_promises I).2.2 hell) ↔
      JDeltaYes ell δ
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)) := by
  have hsrc := ExecutableSourceEncoding.Raw.sourceTableToBundled_encode I
    (sourceTableEncode_promises I).1
    (sourceTableEncode_promises I).2.1
    (sourceTableEncode_promises I).2.2
  have hcard :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableEncode I)
        (sourceTableEncode_promises I).1
        (sourceTableEncode_promises I).2.1
        (sourceTableEncode_promises I).2.2).length =
        Fintype.card (GlobalBlockVertex I.inst ell k) := by
    calc
      _ = Fintype.card (GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled
            (ExecutableSourceEncoding.Raw.sourceTableEncode I)
            (sourceTableEncode_promises I).1
            (sourceTableEncode_promises I).2.1
            (sourceTableEncode_promises I).2.2).inst ell k) := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (canonicalCatalogueVertexEquiv (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableEncode I)
            (sourceTableEncode_promises I).1
            (sourceTableEncode_promises I).2.1
            (sourceTableEncode_promises I).2.2)
      _ = Fintype.card (GlobalBlockVertex I.inst ell k) := by rw [hsrc]
  have hvertex :
      (canonicalCatalogueBundledGame (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableEncode I)
          (sourceTableEncode_promises I).1
          (sourceTableEncode_promises I).2.1
          (sourceTableEncode_promises I).2.2 hell).vertexCard =
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)).vertexCard := by
    exact hcard
  have hcolor := canonicalCatalogueBundledHasJDeltaColoring_iff_bundle
    (ell := ell) (k := k) I hell 1 (1 - δ)
  constructor
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [← hvertex]
      exact hv
    · exact hcolor.mp hc
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [hvertex]
      exact hv
    · exact hcolor.mpr hc

/-- The catalogue game of `sourceTableEncode I` satisfies the soundness promise `JDeltaNo` if and
only if the bundled global block game of `I` does. -/
theorem canonicalCatalogueJDeltaNo_iff_bundle
    {ell k j : ℕ} (I : BundledThreeLin) (hell : 1 ≤ ell)
    (δ : ℝ) :
    JDeltaNo ell j δ
        (canonicalCatalogueBundledGame (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableEncode I)
          (sourceTableEncode_promises I).1
          (sourceTableEncode_promises I).2.1
          (sourceTableEncode_promises I).2.2 hell) ↔
      JDeltaNo ell j δ
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)) := by
  have hsrc := ExecutableSourceEncoding.Raw.sourceTableToBundled_encode I
    (sourceTableEncode_promises I).1
    (sourceTableEncode_promises I).2.1
    (sourceTableEncode_promises I).2.2
  have hcard :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableEncode I)
        (sourceTableEncode_promises I).1
        (sourceTableEncode_promises I).2.1
        (sourceTableEncode_promises I).2.2).length =
        Fintype.card (GlobalBlockVertex I.inst ell k) := by
    calc
      _ = Fintype.card (GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled
            (ExecutableSourceEncoding.Raw.sourceTableEncode I)
            (sourceTableEncode_promises I).1
            (sourceTableEncode_promises I).2.1
            (sourceTableEncode_promises I).2.2).inst ell k) := by
        simpa only [Fintype.card_fin] using Fintype.card_congr
          (canonicalCatalogueVertexEquiv (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableEncode I)
            (sourceTableEncode_promises I).1
            (sourceTableEncode_promises I).2.1
            (sourceTableEncode_promises I).2.2)
      _ = Fintype.card (GlobalBlockVertex I.inst ell k) := by rw [hsrc]
  have hvertex :
      (canonicalCatalogueBundledGame (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableEncode I)
          (sourceTableEncode_promises I).1
          (sourceTableEncode_promises I).2.1
          (sourceTableEncode_promises I).2.2 hell).vertexCard =
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)).vertexCard := by
    exact hcard
  have hcolor := canonicalCatalogueBundledHasJDeltaColoring_iff_bundle
    (ell := ell) (k := k) I hell j δ
  constructor
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [← hvertex]
      exact hv
    · exact fun hc' => hc (hcolor.mpr hc')
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [hvertex]
      exact hv
    · exact fun hc' => hc (hcolor.mp hc')

/-! ## Arbitrary regular source tables -/

/-- For any source table `T` satisfying the regularity conditions, the catalogue game of `T` has a
`(j, δ)` coloring if and only if the bundled global block game of `sourceTableToBundled T` has
one. This form applies to the row-major copied source `disjointCopySourceTable`. -/
theorem canonicalCatalogueBundledHasJDeltaColoring_iff_sourceTableBundle
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (j : ℕ) (δ : ℝ) :
    BundledHasJDeltaColoring
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) j δ ↔
      BundledHasJDeltaColoring
        (bundleGame (globalBlockGame (inst :=
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst)
          (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell)) j δ := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let G := globalBlockGame (k := k) I.regular.thin hell
  have hcolor := canonicalCatalogueBundledHasJDeltaColoring_iff
    (k := k) T hcard hthin hdegree hell j δ
  constructor
  · rintro ⟨X, A, hA⟩
    have hA' : ∃ X' : Finset (GlobalBlockVertex I.inst ell k),
        ∃ A' : GlobalBlockVertex I.inst ell k → Finset (Fin (2 ^ ell)),
          JDeltaColoring G X' A' j δ := by
      rw [← hcolor]
      exact ⟨X, A, hA⟩
    rcases hA' with ⟨X', A', hA'⟩
    let ef := Fintype.equivFin (GlobalBlockVertex I.inst ell k)
    refine ⟨pushSupport ef X', pushLists ef A', ?_⟩
    change JDeltaColoring (transportGame ef G)
      (pushSupport ef X') (pushLists ef A') j δ
    exact jDeltaColoring_push ef G X' A' hA'
  · rintro ⟨X, A, hA⟩
    have hA' : ∃ X' : Finset (GlobalBlockVertex I.inst ell k),
        ∃ A' : GlobalBlockVertex I.inst ell k → Finset (Fin (2 ^ ell)),
          JDeltaColoring G X' A' j δ := by
      let ef := Fintype.equivFin (GlobalBlockVertex I.inst ell k)
      have hA'' : JDeltaColoring (transportGame ef G) X A j δ := by
        exact hA
      exact ⟨pullSupport ef X, pullLists ef A,
        jDeltaColoring_pull ef G X A hA''⟩
    exact hcolor.mpr hA'

/-- For any source table `T` satisfying the regularity conditions, the catalogue game of `T`
satisfies `JDeltaYes` if and only if the bundled global block game of `sourceTableToBundled T`
does. -/
theorem canonicalCatalogueJDeltaYes_iff_sourceTableBundle
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (δ : ℝ) :
    JDeltaYes ell δ
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) ↔
      JDeltaYes ell δ
        (bundleGame (globalBlockGame (inst :=
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst)
          (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell)) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hcard' :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length = Fintype.card (GlobalBlockVertex I.inst ell k) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (canonicalCatalogueVertexEquiv (ell := ell) (k := k) T hcard hthin hdegree)
  have hvertex :
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell).vertexCard =
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)).vertexCard := by
    exact hcard'
  have hcolor := canonicalCatalogueBundledHasJDeltaColoring_iff_sourceTableBundle
    (k := k) T hcard hthin hdegree hell 1 (1 - δ)
  constructor
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [← hvertex]
      exact hv
    · exact hcolor.mp hc
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [hvertex]
      exact hv
    · exact hcolor.mpr hc

/-- For any source table `T` satisfying the regularity conditions, the catalogue game of `T`
satisfies `JDeltaNo` if and only if the bundled global block game of `sourceTableToBundled T`
does. -/
theorem canonicalCatalogueJDeltaNo_iff_sourceTableBundle
    {n m ell k j : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (δ : ℝ) :
    JDeltaNo ell j δ
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) ↔
      JDeltaNo ell j δ
        (bundleGame (globalBlockGame (inst :=
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst)
          (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell)) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hcard' :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length = Fintype.card (GlobalBlockVertex I.inst ell k) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (canonicalCatalogueVertexEquiv (ell := ell) (k := k) T hcard hthin hdegree)
  have hvertex :
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell).vertexCard =
        (bundleGame (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
          I.regular.thin hell)).vertexCard := by
    exact hcard'
  have hcolor := canonicalCatalogueBundledHasJDeltaColoring_iff_sourceTableBundle
    (k := k) T hcard hthin hdegree hell j δ
  constructor
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [← hvertex]
      exact hv
    · exact fun hc' => hc (hcolor.mpr hc')
  · rintro ⟨hv, ha, hq, hc⟩
    refine ⟨?_, ha, hq, ?_⟩
    · rw [hvertex]
      exact hv
    · exact fun hc' => hc (hcolor.mp hc')

end
end ExecutableExplicitGame
end UniqueGames.KMS
