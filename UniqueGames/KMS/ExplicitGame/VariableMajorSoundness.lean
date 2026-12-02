import Probability.Average.Basic
import UniqueGames.DKKMS.Reduction.ThreeLin
import UniqueGames.KMS.ExplicitGame.CopiedSoundness
import UniqueGames.KMS.Encoding.VariableMajor

/-!
# UniqueGames.KMS: source endpoints for the variable-major copied table

The source-copy transducer emits variables in `(i,q)` order.  The corresponding semantic source
has the same coloring and source-satisfaction promises as the existing copied source, after the
explicit coordinate swap.  These endpoints instantiate the generic explicit-game soundness
theorems at that paper-facing table; they do not assert equality with the old row-major bytes or
provide the finite-control evaluator.
-/

set_option autoImplicit false

namespace UniqueGames.KMS
namespace ExecutableExplicitGame

open Classical
open Boolean
open UniqueGames.DKKMS
open UniqueGames.DKKMS.ThreeLin
open ExecutableCandidateEnumeration
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open GlobalColoring
open OuterPoints
open Games
open Reduction
open SourceBlowup
open Grassmann
open Grassmann.Pseudorandom
open TransitiveGame

noncomputable section

/-! ## Completeness -/

/- A satisfying source assignment gives the explicit variable-major copied game a YES coloring.
The only coordinate conversion is the fixed swap between `(q,i)` and `(i,q)`. -/
set_option maxHeartbeats 1500000 in
open Classical in
theorem canonicalCatalogueDirectJDeltaYes_of_variableMajor_source_assignment
    {I : BundledThreeLin} {r ell k : ℕ} {δ ε : ℝ}
    (hr : 0 < r) (hrk : k ≤ r) (hm : 0 < I.m)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hε : 0 ≤ ε) (hloss : ε * 227 * k ≤ δ)
    (x : Space (Fin I.n)) (hsat : 1 - ε ≤ I.inst.satFrac x) :
    JDeltaYes ell δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
        (disjointCopySourceTableVariableMajor r I)
        (disjointCopySourceTableVariableMajor_promises r I).1
        (disjointCopySourceTableVariableMajor_promises r I).2.1
        (disjointCopySourceTableVariableMajor_promises r I).2.2 hell) := by
  let hp := disjointCopySourceTableVariableMajor_promises r I
  let J := disjointCopySourceBundledVariableMajor r I
  let vEq : (Fin I.n × Fin r) ≃ Fin (I.n * r) := finProdFinEquiv
  let vInv : Fin (I.n * r) → Fin r × Fin I.n := fun i =>
    let p := vEq.symm i
    (p.2, p.1)
  let y : Space (Fin (I.n * r)) :=
    fun i => copyAssignment x (vInv i)
  have hE : Nonempty (Fin I.m) := Fin.pos_iff_nonempty.mp hm
  have hlegitJ : (legitTuples J.inst k).Nonempty := by
    dsimp [J]
    exact disjointCopySourceBundledVariableMajor_legitTuples_nonempty r k I hm hrk
  have hsatJ : 1 - ε ≤ J.inst.satFrac y := by
    have htransport := disjointCopySourceBundledVariableMajor_satFrac_eq r I y
    have hy : (fun p => y (finProdFinEquiv (m := I.n) (n := r) (p.2, p.1))) =
        copyAssignment x := by
      funext p
      simp [y, vInv, vEq]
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
      (disjointCopySourceTableVariableMajor r I) hp.1 hp.2.1 hp.2.2 := by
    rfl
  apply canonicalCatalogueDirectJDeltaYes_of_semanticColor
    (disjointCopySourceTableVariableMajor r I) hp.1 hp.2.1 hp.2.2 hell hellk δ
  · rw [← hJ]
    exact hlegitJ
  · rw [← hJ]
    exact ⟨satisfyingGlobalBlockSupport (inst := J.inst) ell k y,
      globalBlockFixedList
        (satisfyingBlockColors (inst := J.inst) (ell := ell) (k := k) y),
      hJcolor⟩

/-! ## Soundness -/

/- The regular copied-source NO endpoint, with the variable-major coordinate interface. -/
set_option maxHeartbeats 1500000 in
open Classical in
theorem canonicalCatalogueDirectJDeltaNo_of_variableMajor_disjointCopy_sourceSize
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
      Real.exp (-(Rao.raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (hsize : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * ((r * I.m : ℕ) : ℝ))
    (hLoss : kmsLegitimacyLoss k (r * I.m) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    JDeltaNo ell j δ
      (canonicalCatalogueDirectBundledGame (ell := ell) (k := k)
        (disjointCopySourceTableVariableMajor r I)
        (disjointCopySourceTableVariableMajor_promises r I).1
        (disjointCopySourceTableVariableMajor_promises r I).2.1
        (disjointCopySourceTableVariableMajor_promises r I).2.2 hell) := by
  let hp := disjointCopySourceTableVariableMajor_promises r I
  let J := disjointCopySourceBundledVariableMajor r I
  have hregJ : J.inst.IsRegular := J.regular
  have hlegitJ : (legitTuples J.inst k).Nonempty := by
    dsimp [J]
    exact disjointCopySourceBundledVariableMajor_legitTuples_nonempty r k I hm hrk
  have hsatJ : ∀ y : Space (Fin (I.n * r)), J.inst.satFrac y ≤ s := by
    intro y
    have hE : 0 < Fintype.card (Fin I.m) := by simpa using hm
    have hcopy := disjointCopy_satFrac_le hr hE hsatI
      (fun p => y (finProdFinEquiv (m := I.n) (n := r) (p.2, p.1)))
    have htransport := disjointCopySourceBundledVariableMajor_satFrac_eq r I y
    simpa [J, hp, disjointCopySourceBundledVariableMajor] using htransport ▸ hcopy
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
          (globalBlockColorEquivFin (⟨U, v⟩ : GlobalBlockVertex J.inst ell k)).symm.toEmbedding by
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
  have hJ : J = ExecutableSourceEncoding.Raw.sourceTableToBundled
      (disjointCopySourceTableVariableMajor r I) hp.1 hp.2.1 hp.2.2 := by
    rfl
  exact canonicalCatalogueDirectJDeltaNo_of_semanticNo
    (disjointCopySourceTableVariableMajor r I) hp.1 hp.2.1 hp.2.2 hell hellk δ
    (by rw [← hJ]; exact hlegitJ)
    (by rw [← hJ]; exact hNoA)

end
end ExecutableExplicitGame
end UniqueGames.KMS
