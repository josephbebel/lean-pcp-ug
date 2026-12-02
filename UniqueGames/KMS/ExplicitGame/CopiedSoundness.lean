import UniqueGames.KMS.ExplicitGame.Promises
import UniqueGames.KMS.Soundness.GenericSource
import UniqueGames.KMS.Encoding.CopySource

/-!
# KMS: completeness and soundness transported to the explicit copied game

The catalogue game and the bundled global-block game use different finite vertex coordinates.  This
file transports the YES (completeness) and NO (soundness) promises `JDeltaYes`/`JDeltaNo` from the
global-block game of a validated source table to the explicit catalogue game
`canonicalCatalogueBundledGame` and to the direct edge-table game
`canonicalCatalogueDirectBundledGame`.  A no-coloring certificate is transported across the
catalogue equivalence, while positivity of the explicit vertex set is obtained from the
legitimate-tuple cardinality formula.  The main results are
`canonicalCatalogueJDeltaNo_of_disjointCopy_sourceSize` and its direct form
`canonicalCatalogueDirectJDeltaNo_of_disjointCopy_sourceSize` (soundness for the `r`-fold disjoint
copy of a regular source), and `canonicalCatalogueDirectJDeltaYes_of_source_assignment`
(completeness).  These are statements about the games; they do not mention the machine that
writes the encoding.
-/

namespace UniqueGames.KMS
namespace ExecutableExplicitGame

open Classical
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open ExecutableCandidateEnumeration
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open GlobalColoring
open OuterPoints
open Games
open Reduction
open SourceBlowup
open Grassmann.Pseudorandom
open TransitiveGame

noncomputable section

/-! ## Transport from the global-block game to the catalogue game -/

/-- The semantic YES coloring of the global-block game of a validated source table yields the
explicit catalogue's full `JDeltaYes` promise.  The color coordinates of the catalogue may be
chosen independently of those of the global-block game. -/
theorem canonicalCatalogueJDeltaYes_of_semanticColor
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
    (hell : 1 ≤ ell) (hellk : ell ≤ k) (δ : ℝ)
    (hlegit :
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k).Nonempty)
    (hColor : ∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
        ∃ A : GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
            Finset (Fin (2 ^ ell)),
          JDeltaColoring
            (globalBlockGame (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell)
            X A 1 (1 - δ)) :
    JDeltaYes ell δ
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell) := by
  have hcatCard :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length =
        Fintype.card (GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (canonicalCatalogueVertexEquiv (ell := ell) (k := k) T hcard hthin hdegree)
  have hlegitCard :
      0 < (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k).card :=
    Finset.card_pos.mpr hlegit
  have hgrCard : 0 < Grassmann.grCard (2 * k) ell :=
    Grassmann.grCard_pos (by omega)
  have hvertexSem : 0 < Fintype.card (GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) := by
    rw [globalBlockVertex_card_eq]
    exact Nat.mul_pos hlegitCard hgrCard
  have hvertexCat :
      0 < (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell).vertexCard := by
    change 0 < (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length
    rw [hcatCard]
    exact hvertexSem
  refine ⟨hvertexCat, rfl, rfl, ?_⟩
  apply (canonicalCatalogueBundledHasJDeltaColoring_iff_sourceTableBundle
    (k := k) T hcard hthin hdegree hell 1 (1 - δ)).2
  rcases hColor with ⟨X, A, hA⟩
  let ef := Fintype.equivFin (GlobalBlockVertex
    (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k)
  refine ⟨pushSupport ef X, pushLists ef A, ?_⟩
  change JDeltaColoring
    (transportGame ef (globalBlockGame (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell))
    (pushSupport ef X) (pushLists ef A) 1 (1 - δ)
  exact jDeltaColoring_push ef
    (globalBlockGame (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell) X A hA

/-- The semantic NO certificate for a validated source table yields the explicit catalogue's full
`JDeltaNo` promise. -/
theorem canonicalCatalogueJDeltaNo_of_semanticNo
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
    (hell : 1 ≤ ell) (hellk : ell ≤ k) (δ : ℝ)
    (hlegit :
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k).Nonempty)
    (hNo : ¬ ∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
      ∃ A : GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
          Finset (Fin (2 ^ ell)),
        JDeltaColoring
          (globalBlockGame (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
            hell)
          X A j δ) :
    JDeltaNo ell j δ
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hlegitCard : 0 < (legitTuples I.inst k).card :=
    Finset.card_pos.mpr hlegit
  have hgrCard : 0 < Grassmann.grCard (2 * k) ell :=
    Grassmann.grCard_pos (by omega)
  have hvertexSem : 0 < Fintype.card (GlobalBlockVertex I.inst ell k) := by
    rw [globalBlockVertex_card_eq]
    exact Nat.mul_pos hlegitCard hgrCard
  have hcatCard :
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length = Fintype.card (GlobalBlockVertex I.inst ell k) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (canonicalCatalogueVertexEquiv (ell := ell) (k := k) T hcard hthin hdegree)
  have hvertexCat : 0 <
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell).vertexCard := by
    change 0 < (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length
    rw [hcatCard]
    exact hvertexSem
  refine ⟨hvertexCat, rfl, rfl, ?_⟩
  intro hcolor
  have hBundle :=
    (canonicalCatalogueBundledHasJDeltaColoring_iff_sourceTableBundle
      (k := k) T hcard hthin hdegree hell j δ).mp hcolor
  rcases hBundle with ⟨X, A, hA⟩
  let ef := Fintype.equivFin (GlobalBlockVertex I.inst ell k)
  have hA' : JDeltaColoring
      (transportGame ef (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
        I.regular.thin hell)) X A j δ := by
    exact hA
  exact hNo ⟨pullSupport ef X, pullLists ef A,
      jDeltaColoring_pull ef (globalBlockGame (inst := I.inst) (ell := ell) (k := k)
      I.regular.thin hell) X A hA'⟩

/-- The YES transport for the direct edge-table game `canonicalCatalogueDirectBundledGame`: a
semantic YES coloring of the global-block game yields its `JDeltaYes` promise. -/

theorem canonicalCatalogueDirectJDeltaYes_of_semanticColor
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
    (hell : 1 ≤ ell) (hellk : ell ≤ k) (δ : ℝ)
    (hlegit :
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k).Nonempty)
    (hColor : ∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
        ∃ A : GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
            Finset (Fin (2 ^ ell)),
          JDeltaColoring
            (globalBlockGame (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell)
            X A 1 (1 - δ)) :
    JDeltaYes ell δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell) := by
  have hsem := canonicalCatalogueJDeltaYes_of_semanticColor
    T hcard hthin hdegree hell hellk δ hlegit hColor
  rcases hsem with ⟨hv, ha, hq, hc⟩
  refine ⟨hv, ha, hq, ?_⟩
  exact (canonicalCatalogueDirectBundledHasJDeltaColoring_iff
    T hcard hthin hdegree hell 1 (1 - δ)).mpr hc

/-- The NO transport for the direct edge-table game: a semantic NO certificate for the
global-block game yields the `JDeltaNo` promise of `canonicalCatalogueDirectBundledGame`. -/
theorem canonicalCatalogueDirectJDeltaNo_of_semanticNo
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
    (hell : 1 ≤ ell) (hellk : ell ≤ k) (δ : ℝ)
    (hlegit :
      (legitTuples
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst k).Nonempty)
    (hNo : ¬ ∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
      ∃ A : GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
          Finset (Fin (2 ^ ell)),
        JDeltaColoring
          (globalBlockGame (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
            hell)
          X A j δ) :
    JDeltaNo ell j δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell) := by
  have hsem := canonicalCatalogueJDeltaNo_of_semanticNo
    T hcard hthin hdegree hell hellk δ hlegit hNo
  rcases hsem with ⟨hv, ha, hq, hc⟩
  refine ⟨hv, ha, hq, ?_⟩
  intro hd
  exact hc ((canonicalCatalogueDirectBundledHasJDeltaColoring_iff
    T hcard hthin hdegree hell j δ).mp hd)

/-- `JDeltaYes` for the catalogue game `canonicalCatalogueBundledGame` implies `JDeltaYes` for the
direct edge-table game, via the relabeling
`canonicalCatalogueDirectBundledHasJDeltaColoring_iff`. -/

theorem canonicalCatalogueDirectJDeltaYes_of_canonicalCatalogueJDeltaYes
    {n m ell k : ℕ} {δ : ℝ}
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
    (hell : 1 ≤ ell)
    (h : JDeltaYes ell δ
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell)) :
    JDeltaYes ell δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell) := by
  rcases h with ⟨hv, ha, hq, hc⟩
  refine ⟨hv, ha, hq, ?_⟩
  exact (canonicalCatalogueDirectBundledHasJDeltaColoring_iff
    T hcard hthin hdegree hell 1 (1 - δ)).mpr hc

/-- `JDeltaNo` for the catalogue game implies `JDeltaNo` for the direct edge-table game. -/
theorem canonicalCatalogueDirectJDeltaNo_of_canonicalCatalogueJDeltaNo
    {n m ell k j : ℕ} {δ : ℝ}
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
    (hell : 1 ≤ ell)
    (h : JDeltaNo ell j δ
      (canonicalCatalogueBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell)) :
    JDeltaNo ell j δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
        hcard hthin hdegree hell) := by
  rcases h with ⟨hv, ha, hq, hc⟩
  refine ⟨hv, ha, hq, ?_⟩
  intro hd
  exact hc ((canonicalCatalogueDirectBundledHasJDeltaColoring_iff
    T hcard hthin hdegree hell j δ).mp hd)

open Classical in
/-- Completeness for the `r`-fold disjoint copy: an assignment satisfying a `1 - ε` fraction of
the source equations, with `227 ε k ≤ δ`, yields `JDeltaYes ell δ` for the direct edge-table game
of `disjointCopySourceTable r I`.  The assignment is copied and reindexed through
`finProdFinEquiv`; its satisfaction fraction is preserved by
`disjointCopySourceBundled_satFrac_eq`, and the regular-source coloring theorem supplies the
witness.  For `δ > 1` the satisfying-assignment coloring is used, so no `δ ≤ 1` hypothesis is
needed. -/
theorem canonicalCatalogueDirectJDeltaYes_of_source_assignment
    {I : BundledThreeLin} {r ell k : ℕ} {δ ε : ℝ}
    (hr : 0 < r) (hrk : k ≤ r) (hm : 0 < I.m)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hε : 0 ≤ ε) (hloss : ε * 227 * k ≤ δ)
    (x : Space (Fin I.n)) (hsat : 1 - ε ≤ I.inst.satFrac x) :
    JDeltaYes ell δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
        (disjointCopySourceTable r I)
        (disjointCopySourceTable_promises r I).1
        (disjointCopySourceTable_promises r I).2.1
        (disjointCopySourceTable_promises r I).2.2 hell) := by
  let hp := disjointCopySourceTable_promises r I
  let J := disjointCopySourceBundled r I
  let eV : (Fin r × Fin I.n) ≃ Fin (r * I.n) := finProdFinEquiv
  let y : Space (Fin (r * I.n)) :=
    fun i => copyAssignment x (eV.symm i)
  have hE : Nonempty (Fin I.m) := Fin.pos_iff_nonempty.mp hm
  have hlegitJ : (legitTuples J.inst k).Nonempty := by
    dsimp [J]
    exact disjointCopySourceBundled_legitTuples_nonempty r k I hm hrk
  have hsatJ : 1 - ε ≤ J.inst.satFrac y := by
    have htransport := disjointCopySourceBundled_satFrac_eq r I y
    have hy : (fun p => y (eV p)) = copyAssignment x := by
      funext p
      change copyAssignment x (eV.symm (eV p)) = copyAssignment x p
      exact congrArg (copyAssignment x) (eV.symm_apply_apply p)
    rw [htransport, hy, disjointCopy_satFrac_copyAssignment hr hE I.inst x]
    exact hsat
  have hJcolor :
      JDeltaColoring
        (globalBlockGame (inst := J.inst) (ell := ell) (k := k)
          J.regular.thin hell)
        (satisfyingGlobalBlockSupport (inst := J.inst) ell k y)
        (globalBlockFixedList
          (satisfyingBlockColors (inst := J.inst) (ell := ell) (k := k) y))
        1 (1 - δ) := by
    by_cases hδle : δ ≤ 1
    · have hδ0 : 0 ≤ 1 - ε * 227 * k := by
        linarith
      have hcolor := jDeltaColoring_of_regular_satFrac
        (inst := J.inst) J.regular hell hε hδ0 y hsatJ
      rcases hcolor with ⟨-, hcolor⟩
      rcases hcolor with ⟨hdensity, hcards, htwo, hone⟩
      refine ⟨?_, hcards, htwo, hone⟩
      have hcard0 :
          0 ≤ (Fintype.card (GlobalBlockVertex J.inst ell k) : ℝ) := by
        positivity
      have htarget : 1 - δ ≤ 1 - ε * 227 * k := by
        linarith
      exact (mul_le_mul_of_nonneg_right htarget hcard0).trans hdensity
    · have hleft :
          (1 - δ) * ((legitTuples J.inst k).card : ℝ) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · linarith
        · positivity
      have hright : (0 : ℝ) ≤ (satTuples J.inst y k).card := by
        positivity
      have hineq := hleft.trans hright
      exact jDeltaColoring_of_satisfyingGlobalAssignment
        J.regular.thin hell y hineq
  have hJ : J = ExecutableSourceEncoding.Raw.sourceTableToBundled
      (disjointCopySourceTable r I) hp.1 hp.2.1 hp.2.2 := by
    rfl
  apply canonicalCatalogueDirectJDeltaYes_of_semanticColor
    (disjointCopySourceTable r I) hp.1 hp.2.1 hp.2.2 hell hellk δ
  · rw [← hJ]
    exact hlegitJ
  · rw [← hJ]
    exact ⟨satisfyingGlobalBlockSupport (inst := J.inst) ell k y,
      globalBlockFixedList
        (satisfyingBlockColors (inst := J.inst) (ell := ell) (k := k) y),
      hJcolor⟩

/-! ## Soundness for the disjoint copy of a regular source -/

open Boolean Grassmann Games.Rao
open Classical in
/-- Soundness for the `r`-fold disjoint copy: if no assignment of the regular source `I`
satisfies more than an `s < 1` fraction of its equations, the numerical conditions
`hscaleHalf`, `hPow`, `hNum` and `hBlockExp` on `β, C, α, j, ell, k, q` hold, the Grassmann
list-agreement hypothesis `hMainAtGeneric` holds in every dimension `n ≥ nMain`, and the copy is
large enough (`hsize`, `hLoss`, in terms of `r * I.m` equations), then the catalogue game of
`disjointCopySourceTable r I` satisfies `JDeltaNo ell j δ`.  The analytic soundness theorem is
applied to the bundled copied instance; the source table supplies its coordinates. -/
theorem canonicalCatalogueJDeltaNo_of_disjointCopy_sourceSize
    {s β : ℝ} {j ell k q : ℕ} {δ C : ℝ} {α : ℕ → ℝ}
    (I : BundledThreeLin)
    (r : ℕ) (hr : 0 < r) (hrk : k ≤ r) (hm : 0 < I.m)
    (hsatI : ∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s)
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (hsize : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * ((r * I.m : ℕ) : ℝ))
    (hLoss : kmsLegitimacyLoss k (r * I.m) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    JDeltaNo ell j δ
      (canonicalCatalogueBundledGame (ell := ell) (k := k)
        (disjointCopySourceTable r I)
        (disjointCopySourceTable_promises r I).1
        (disjointCopySourceTable_promises r I).2.1
        (disjointCopySourceTable_promises r I).2.2 hell) := by
  let hp := disjointCopySourceTable_promises r I
  let J := disjointCopySourceBundled r I
  have hregJ : J.inst.IsRegular := J.regular
  have hlegitJ : (legitTuples J.inst k).Nonempty := by
    dsimp [J]
    exact disjointCopySourceBundled_legitTuples_nonempty r k I hm hrk
  have hsatJ : ∀ y : Space (Fin (r * I.n)), J.inst.satFrac y ≤ s := by
    intro y
    have hE : 0 < Fintype.card (Fin I.m) := by simpa using hm
    have hcopy := disjointCopy_satFrac_le hr hE hsatI
      (fun p => y (finProdFinEquiv (m := r) (n := I.n) p))
    have htransport := disjointCopySourceBundled_satFrac_eq r I y
    simpa [J, hp, disjointCopySourceBundled] using htransport ▸ hcopy
  have hsizeJ : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * (Fintype.card (Fin (r * I.m)) : ℝ) := by
    simpa using hsize
  have hLossJ : kmsLegitimacyLoss k (Fintype.card (Fin (r * I.m))) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8 := by
    simpa using hLoss
  have hNo : ¬ ∃ (Assigned : Finset (GlobalBlockVertex J.inst ell k))
        (F : ∀ U : Finset (Fin J.m),
          ∀ v : BlockVertex J.inst ell k U,
            Finset (BlockColor J.inst ell k U v)),
        JDeltaColoring
          (globalBlockGame hregJ.thin hell)
          Assigned (globalBlockFixedList F) j δ :=
    noJDeltaColoring_of_regular_sourceSize
      (inst := J.inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
      (δ := δ) (q := q) (C := C) (α := α)
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk hscaleHalf hPow hNum
      nMain hNMain hMainAtGeneric hBlockExp hregJ hlegitJ hsatJ hsizeJ hLossJ
  have hNoA : ¬ ∃ (X : Finset (GlobalBlockVertex J.inst ell k)),
      ∃ A : GlobalBlockVertex J.inst ell k → Finset (Fin (2 ^ ell)),
        JDeltaColoring (globalBlockGame hregJ.thin hell) X A j δ := by
    rintro ⟨X, A, hA⟩
    let F : ∀ U : Finset (Fin J.m),
        ∀ v : BlockVertex J.inst ell k U,
          Finset (BlockColor J.inst ell k U v) := fun U v =>
      if hU : U ∈ legitTuples J.inst k then
        let x' : GlobalBlockVertex J.inst ell k := ⟨⟨U, hU⟩, v⟩
        (A x').map (globalBlockColorEquivFin x').symm.toEmbedding
      else
        ∅
    have hF : globalBlockFixedList F = A := by
      funext x'
      rcases x' with ⟨U, v⟩
      ext a
      rw [globalBlockFixedList_mem_iff]
      change (globalBlockColorEquivFin (⟨U, v⟩ :
        GlobalBlockVertex J.inst ell k)).symm a ∈ F U v ↔ a ∈ A ⟨U, v⟩
      rw [show F U v = (A ⟨U, v⟩).map
          (globalBlockColorEquivFin (⟨U, v⟩)).symm.toEmbedding by
        dsimp [F]
        rw [ite_eq_left U.property]]
      rw [Finset.mem_map]
      constructor
      · rintro ⟨b, hb, hba⟩
        have hba' := (globalBlockColorEquivFin (⟨U, v⟩ :
          GlobalBlockVertex J.inst ell k)).symm.injective hba
        simpa [hba'] using hb
      · intro ha
        exact ⟨a, ha, rfl⟩
    apply hNo
    exact ⟨X, F, by simpa [hF] using hA⟩
  exact canonicalCatalogueJDeltaNo_of_semanticNo
    (disjointCopySourceTable r I) hp.1 hp.2.1 hp.2.2 hell hellk δ hlegitJ hNoA

open Boolean Grassmann Games.Rao
open Classical in
/-- Soundness for the direct edge-table game of the `r`-fold disjoint copy, under the same
hypotheses as `canonicalCatalogueJDeltaNo_of_disjointCopy_sourceSize`; the no-coloring certificate
comes from that theorem, transported along the relabeling. -/
theorem canonicalCatalogueDirectJDeltaNo_of_disjointCopy_sourceSize
    {s β : ℝ} {j ell k q : ℕ} {δ C : ℝ} {α : ℕ → ℝ}
    (I : BundledThreeLin)
    (r : ℕ) (hr : 0 < r) (hrk : k ≤ r) (hm : 0 < I.m)
    (hsatI : ∀ x : Space (Fin I.n), I.inst.satFrac x ≤ s)
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (hsize : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * ((r * I.m : ℕ) : ℝ))
    (hLoss : kmsLegitimacyLoss k (r * I.m) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    JDeltaNo ell j δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
        (disjointCopySourceTable r I)
        (disjointCopySourceTable_promises r I).1
        (disjointCopySourceTable_promises r I).2.1
        (disjointCopySourceTable_promises r I).2.2 hell) := by
  have hOld := canonicalCatalogueJDeltaNo_of_disjointCopy_sourceSize
    I r hr hrk hm hsatI hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp hsize hLoss
  exact canonicalCatalogueDirectJDeltaNo_of_canonicalCatalogueJDeltaNo
    (disjointCopySourceTable r I)
    (disjointCopySourceTable_promises r I).1
    (disjointCopySourceTable_promises r I).2.1
    (disjointCopySourceTable_promises r I).2.2 hell hOld

end
end ExecutableExplicitGame
end UniqueGames.KMS
