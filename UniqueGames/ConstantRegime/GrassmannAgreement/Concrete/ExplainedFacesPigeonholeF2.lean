import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.LiftF2
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives

/-!
# Pigeonhole lift from many explained faces

If a `j`-patch has more good explained hyperplane faces than there are global labels in the
list, then two of those faces are explained by the same global label.  The existing two-face
Grassmann lift then explains the whole patch by that label.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section Pigeonhole

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_explainedFacesPigeonhole : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_explainedFacesPigeonhole : NeZero 2 :=
  ⟨by decide⟩

/--
More good explained hyperplane faces than listed global labels force the whole patch to be
explained by one of the listed labels.
-/
theorem grassmannPatchExplainedByList_of_more_explainedFaces_than_list
    {j : ℕ}
    [DecidableEq (V →ₗ[F2] F2)]
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (Λ : Finset (V →ₗ[F2] F2))
    (W : GrassmannSubspace F2 V j)
    [DecidableEq (GrassmannFaceUnder F2 V (r := j - 1) W)]
    (H : Finset (GrassmannFaceUnder F2 V (r := j - 1) W))
    (hcard : Λ.card < H.card)
    (hgood :
      ∀ S ∈ H, grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)
    (hexpl :
      ∀ S ∈ H, ∃ ell ∈ Λ, fj1 S.1 = GrassmannFunctional.globalRestrict ell S.1) :
    grassmannPatchExplainedByList fj Λ W := by
  classical
  let FaceInH : Type _ := H
  let LabelInΛ : Type _ := Λ
  let chosenLabel (S : FaceInH) : V →ₗ[F2] F2 :=
    Classical.choose (hexpl S.1 S.2)
  have chosenLabel_mem (S : FaceInH) : chosenLabel S ∈ Λ :=
    (Classical.choose_spec (hexpl S.1 S.2)).1
  have chosenLabel_explains (S : FaceInH) :
      fj1 S.1.1 = GrassmannFunctional.globalRestrict (chosenLabel S) S.1.1 :=
    (Classical.choose_spec (hexpl S.1 S.2)).2
  let φ : FaceInH → LabelInΛ := fun S => ⟨chosenLabel S, chosenLabel_mem S⟩
  have hface_card : Fintype.card FaceInH = H.card := by
    dsimp [FaceInH]
    simp
  have hlabel_card : Fintype.card LabelInΛ = Λ.card := by
    dsimp [LabelInΛ]
    simp
  have hnot_injective : ¬ Function.Injective φ := by
    intro hinj
    have hle : Fintype.card FaceInH ≤ Fintype.card LabelInΛ :=
      Fintype.card_le_of_injective φ hinj
    rw [hface_card, hlabel_card] at hle
    omega
  have hcollision : ∃ S T : FaceInH, S ≠ T ∧ φ S = φ T := by
    by_contra hnone
    apply hnot_injective
    intro S T hST
    by_cases hEq : S = T
    · exact hEq
    · exact False.elim (hnone ⟨S, T, hEq, hST⟩)
  rcases hcollision with ⟨S, T, hST_sub, hφ⟩
  let ell : V →ₗ[F2] F2 := chosenLabel S
  have hell_mem : ell ∈ Λ := chosenLabel_mem S
  have hST : S.1 ≠ T.1 := by
    intro hfaces
    exact hST_sub (Subtype.ext hfaces)
  have hSexpl :
      fj1 S.1.1 = GrassmannFunctional.globalRestrict ell S.1.1 := by
    exact chosenLabel_explains S
  have hell_eq : chosenLabel S = chosenLabel T := by
    exact congrArg Subtype.val hφ
  have hTexpl :
      fj1 T.1.1 = GrassmannFunctional.globalRestrict ell T.1.1 := by
    have hT := chosenLabel_explains T
    rw [← hell_eq] at hT
    exact hT
  have hW :
      fj W = GrassmannFunctional.globalRestrict ell W :=
    grassmannPatchExplained_of_good_distinct_hyperplaneFaces
      fj fj1 ell W S.1 T.1 hST
      (hgood S.1 S.2) (hgood T.1 T.2)
      hSexpl hTexpl
  exact ⟨ell, hell_mem, hW⟩

/-- A face is both incidence-good and lower-list-explained. -/
def grassmannGoodExplainedFaceByList
    {j : ℕ}
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (Λ : Finset (V →ₗ[F2] F2))
    (W : GrassmannSubspace F2 V j)
    (S : GrassmannFaceUnder F2 V (r := j - 1) W) : Prop :=
  grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S ∧
    grassmannPatchExplainedByList fj1 Λ S.1

instance instDecidablePredGrassmannGoodExplainedFaceByList
    {j : ℕ}
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (Λ : Finset (V →ₗ[F2] F2))
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Decidable (grassmannPatchExplainedByList fj1 Λ S)]
    [∀ W S, Decidable (grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)]
    (W : GrassmannSubspace F2 V j) :
    DecidablePred (grassmannGoodExplainedFaceByList fj fj1 Λ W) := by
  intro S
  unfold grassmannGoodExplainedFaceByList
  infer_instance

/--
Reverse-averaging bridge from good lower-explained face density to patch explanation.

If each `j`-patch has `N` hyperplane faces, then an unexplained patch has at most `|Λ|`
good lower-explained faces by the pigeonhole lift above.  Thus average good lower-explained face
density `β` forces patch explanation mass at least `(β - |Λ|/N) / (1 - |Λ|/N)`.
-/
theorem grassmannPatchExplainedMass_ge_of_avg_goodExplainedFaceDensity_ge
    {j : ℕ}
    [DecidableEq (V →ₗ[F2] F2)]
    [Fintype (GrassmannSubspace F2 V j)] [Nonempty (GrassmannSubspace F2 V j)]
    [∀ W : GrassmannSubspace F2 V j,
      Fintype (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ W : GrassmannSubspace F2 V j,
      Nonempty (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ W : GrassmannSubspace F2 V j,
      DecidableEq (GrassmannFaceUnder F2 V (r := j - 1) W)]
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (Λ : Finset (V →ₗ[F2] F2))
    [DecidablePred (grassmannPatchExplainedByList fj Λ)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Decidable (grassmannPatchExplainedByList fj1 Λ S)]
    [∀ W S, Decidable (grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)]
    {β : ℝ} {N : ℕ}
    (hNpos : 0 < N)
    (hface_card :
      ∀ W : GrassmannSubspace F2 V j,
        Fintype.card (GrassmannFaceUnder F2 V (r := j - 1) W) = N)
    (hthreshold : (Λ.card : ℝ) / (N : ℝ) < 1)
    (havg :
      β ≤ Probability.avg (fun W : GrassmannSubspace F2 V j =>
        incidenceDensity
          (GrassmannFaceUnder F2 V (r := j - 1))
          (grassmannGoodExplainedFaceByList fj fj1 Λ) W)) :
    (β - (Λ.card : ℝ) / (N : ℝ)) / (1 - (Λ.card : ℝ) / (N : ℝ)) ≤
      grassmannPatchExplainedMass fj Λ := by
  classical
  let FaceGood :
      (W : GrassmannSubspace F2 V j) →
        GrassmannFaceUnder F2 V (r := j - 1) W → Prop :=
    fun W S => grassmannGoodExplainedFaceByList fj fj1 Λ W S
  have hbad_card :
      ∀ W : GrassmannSubspace F2 V j, ¬ grassmannPatchExplainedByList fj Λ W →
        ((Finset.univ : Finset (GrassmannFaceUnder F2 V (r := j - 1) W)).filter
          (FaceGood W)).card ≤ Λ.card := by
    intro W hnot
    by_contra hle
    have hcard_lt :
        Λ.card <
          ((Finset.univ : Finset (GrassmannFaceUnder F2 V (r := j - 1) W)).filter
            (FaceGood W)).card := Nat.lt_of_not_ge hle
    let H : Finset (GrassmannFaceUnder F2 V (r := j - 1) W) :=
      (Finset.univ : Finset (GrassmannFaceUnder F2 V (r := j - 1) W)).filter
        (FaceGood W)
    have hgood :
        ∀ S ∈ H, grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S := by
      intro S hS
      dsimp [H, FaceGood] at hS
      exact (Finset.mem_filter.mp hS).2.1
    have hexpl :
        ∀ S ∈ H, ∃ ell ∈ Λ,
          fj1 S.1 = GrassmannFunctional.globalRestrict ell S.1 := by
      intro S hS
      dsimp [H, FaceGood] at hS
      exact (Finset.mem_filter.mp hS).2.2
    have hpatch : grassmannPatchExplainedByList fj Λ W :=
      grassmannPatchExplainedByList_of_more_explainedFaces_than_list
        fj fj1 Λ W H hcard_lt hgood hexpl
    exact hnot hpatch
  have hgeneric :=
    predicateMass_ge_of_avg_incidenceDensity_ge_of_bad_face_card_le
      (Face := GrassmannFaceUnder F2 V (r := j - 1))
      (FaceGood := FaceGood)
      (PatchGood := grassmannPatchExplainedByList fj Λ)
      (β := β) (L := Λ.card) (N := N)
      hNpos hface_card hbad_card hthreshold
  have hresult := hgeneric havg
  simpa [grassmannPatchExplainedMass, finitePredicateMass, FaceGood] using hresult

end Pigeonhole

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
