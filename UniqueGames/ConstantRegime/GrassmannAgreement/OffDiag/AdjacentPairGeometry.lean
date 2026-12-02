import UniqueGames.ConstantRegime.GrassmannAgreement.AdjacentPairCover
import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.Nonempty

/-!
# Concrete adjacent-pair geometry

This file supplies the basic geometric fact behind the diagonal/off-diagonal decomposition:
two distinct hyperplanes of a fixed `k`-patch span the whole patch.  It packages such a pair as a
`GrassmannAdjacentPair`, and records that two good faces of one patch induce a good adjacent pair.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

section HyperplaneSpan

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Distinct codimension-one faces under a fixed patch span that patch. -/
theorem grassmannFaceUnder_sup_eq_patch_of_ne
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (W : GrassmannSubspace 𝔽 V k)
    (S T : GrassmannFaceUnder 𝔽 V (r := k - 1) W)
    (hST : S ≠ T) :
    (S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V) = (W : Submodule 𝔽 V) := by
  classical
  have : FiniteDimensional 𝔽 (W : Submodule 𝔽 V) :=
    FiniteDimensional.of_injective
      (Submodule.subtype (W : Submodule 𝔽 V))
      (show Function.Injective (Submodule.subtype (W : Submodule 𝔽 V)) from Subtype.val_injective)
  have hsup_le : (S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V) ≤
      (W : Submodule 𝔽 V) :=
    sup_le S.2 T.2
  by_contra hne
  have hlt : (S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V) <
      (W : Submodule 𝔽 V) :=
    lt_of_le_of_ne hsup_le hne
  have hfin_lt :
      Module.finrank 𝔽
        ↥((S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V)) < k := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    rw [W.finrank_eq] at h
    exact h
  have hS_le_sup : (S.1 : Submodule 𝔽 V) ≤
      (S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V) :=
    le_sup_left
  have hS_fin_le :
      k - 1 ≤ Module.finrank 𝔽
        ↥((S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V)) := by
    exact S.1.finrank_eq.symm.trans_le (Submodule.finrank_mono hS_le_sup)
  have hsup_fin_le :
      Module.finrank 𝔽
        ↥((S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V)) ≤ k - 1 := by
    omega
  have hS_eq_sup :
      (S.1 : Submodule 𝔽 V) =
        (S.1 : Submodule 𝔽 V) ⊔ (T.1 : Submodule 𝔽 V) := by
    exact Submodule.eq_of_le_of_finrank_eq hS_le_sup (by
      exact le_antisymm (Submodule.finrank_mono hS_le_sup) (by
        rw [S.1.finrank_eq]
        exact hsup_fin_le))
  have hT_le_S : (T.1 : Submodule 𝔽 V) ≤ (S.1 : Submodule 𝔽 V) := by
    rw [hS_eq_sup]
    exact le_sup_right
  have hT_eq_S : (T.1 : Submodule 𝔽 V) = (S.1 : Submodule 𝔽 V) := by
    exact Submodule.eq_of_le_of_finrank_eq hT_le_S (by rw [T.1.finrank_eq, S.1.finrank_eq])
  have hSubtype : T = S := by
    apply Subtype.ext
    exact GrassmannSubspace.ext hT_eq_S
  exact hST hSubtype.symm

/-- Distinct hyperplane faces under a patch, packaged as a concrete adjacent pair. -/
def grassmannAdjacentPairOfDistinctHyperplaneFaces
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (W : GrassmannSubspace 𝔽 V k)
    (S T : GrassmannFaceUnder 𝔽 V (r := k - 1) W)
    (hST : S ≠ T) :
    GrassmannAdjacentPair 𝔽 V (k - 1) k where
  left := S.1
  right := T.1
  span := W
  left_le_span := S.2
  right_le_span := T.2
  span_eq_sup := grassmannFaceUnder_sup_eq_patch_of_ne W S T hST

end HyperplaneSpan

section GoodPairs

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Two good distinct hyperplane faces of one patch form a good adjacent pair. -/
theorem grassmannAdjacentPairGood_of_good_distinct_hyperplaneFaces
    [FiniteDimensional 𝔽 V] {k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V (k - 1), GrassmannFunctional 𝔽 V S)
    (W : GrassmannSubspace 𝔽 V k)
    (S T : GrassmannFaceUnder 𝔽 V (r := k - 1) W)
    (hST : S ≠ T)
    (hS : grassmannGoodFace 𝔽 V (r := k - 1) (k := k) f g W S)
    (hT : grassmannGoodFace 𝔽 V (r := k - 1) (k := k) f g W T) :
    grassmannAdjacentPairGood 𝔽 V f g
      (grassmannAdjacentPairOfDistinctHyperplaneFaces W S T hST) := by
  exact ⟨hS, hT⟩

end GoodPairs

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
