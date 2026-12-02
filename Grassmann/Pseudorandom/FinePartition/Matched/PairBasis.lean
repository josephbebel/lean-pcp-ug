import Grassmann.Subspace.MatchedBasis

/-!
# Matched bases across two linearly equivalent spaces

Lemma A.3 of Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), starts with two coordinate spaces `P` and `Q` with
matched original bases, that is, a fixed linear equivalence `e : P ≃ₗ Q`.  Given projection
subspaces `A ≤ P` and `B ≤ Q`, we pull `B` back to `P`, build the matched basis of `P` adapted to
`A` and that pullback, and push the same basis forward along `e` to `Q`.

This is the formal version of applying one matrix to both original bases: the index partition
is shared, the left selected vectors span `A` (`span_matchedPairLeftFamily`), and the
corresponding right selected vectors span `B` (`span_matchedPairRightFamily`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The pullback `e⁻¹(B) ≤ P` of a subspace `B ≤ Q` along the matching `e`. -/
def matchedPullbackRightSubspace (e : P ≃ₗ[K] Q) (B : Submodule K Q) : Submodule K P :=
  B.comap (e : P →ₗ[K] Q)

/-- Pushing the pulled-back right subspace forward recovers the original right subspace. -/
theorem map_matchedPullbackRightSubspace (e : P ≃ₗ[K] Q) (B : Submodule K Q) :
    (matchedPullbackRightSubspace e B).map (e : P →ₗ[K] Q) = B := by
  ext q
  constructor
  · rintro ⟨p, hp, hq⟩
    rw [← hq]
    exact hp
  · intro hq
    refine ⟨e.symm q, ?_, ?_⟩
    · change e (e.symm q) ∈ B
      rw [e.apply_symm_apply]
      exact hq
    · exact e.apply_symm_apply q

/-- If `B ≤ e(A)`, then the pullback `e⁻¹(B)` is contained in `A`. -/
theorem matchedPullbackRightSubspace_le
    (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q)
    (hB : B ≤ A.map (e : P →ₗ[K] Q)) :
    matchedPullbackRightSubspace e B ≤ A := by
  intro p hp
  obtain ⟨a, ha, hea⟩ := hB hp
  exact e.injective hea ▸ ha

/-- The common index type for matched bases of `P` and `Q`. -/
abbrev matchedPairIndex (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :=
  matchedSubspaceIndex A (matchedPullbackRightSubspace e B)

/-- The basis of `P` adapted to `A` and `e⁻¹(B)` (`matchedSubspaceBasisTop`): the common changed
basis on the left. -/
def matchedPairLeftBasis (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    Basis (matchedPairIndex e A B) K P :=
  matchedSubspaceBasisTop A (matchedPullbackRightSubspace e B)

/-- The basis of `Q` obtained by pushing `matchedPairLeftBasis` forward along `e`: the common
changed basis on the right. -/
def matchedPairRightBasis (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    Basis (matchedPairIndex e A B) K Q :=
  (matchedPairLeftBasis e A B).map e

@[simp] theorem matchedPairRightBasis_apply
    (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q)
    (i : matchedPairIndex e A B) :
    matchedPairRightBasis e A B i = e (matchedPairLeftBasis e A B i) := by
  rfl

/-- Applying the fixed matching does not change coordinates in the common changed basis. -/
@[simp] theorem matchedPairRightBasis_repr
    (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) (p : P) :
    (matchedPairRightBasis e A B).repr (e p) =
      (matchedPairLeftBasis e A B).repr p := by
  simp [matchedPairRightBasis]

/-- The left selected subfamily in the common changed basis. -/
def matchedPairLeftFamily (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    matchedSharedIndex A (matchedPullbackRightSubspace e B) ⊕
      matchedLeftPrivateIndex A (matchedPullbackRightSubspace e B) → P :=
  matchedSubspaceLeftFamily A (matchedPullbackRightSubspace e B)

/-- The right selected subfamily in the common changed basis. -/
def matchedPairRightFamily (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    matchedSharedIndex A (matchedPullbackRightSubspace e B) ⊕
      matchedRightPrivateIndex A (matchedPullbackRightSubspace e B) → Q :=
  fun i => e (matchedSubspaceRightFamily A (matchedPullbackRightSubspace e B) i)

/-- The left selected subfamily spans the left projection subspace. -/
theorem span_matchedPairLeftFamily
    (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    Submodule.span K (Set.range (matchedPairLeftFamily e A B)) = A :=
  span_matchedSubspaceLeftFamily A (matchedPullbackRightSubspace e B)

/-- The right selected subfamily spans the right projection subspace. -/
theorem span_matchedPairRightFamily
    (e : P ≃ₗ[K] Q) (A : Submodule K P) (B : Submodule K Q) :
    Submodule.span K (Set.range (matchedPairRightFamily e A B)) = B := by
  let C : Submodule K P := matchedPullbackRightSubspace e B
  calc
    Submodule.span K (Set.range (matchedPairRightFamily e A B)) =
        (Submodule.span K (Set.range (matchedSubspaceRightFamily A C))).map
          (e : P →ₗ[K] Q) := by
          rw [Submodule.map_span]
          congr 1
          ext q
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨matchedSubspaceRightFamily A C i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = C.map (e : P →ₗ[K] Q) := by
          rw [span_matchedSubspaceRightFamily A C]
    _ = B := map_matchedPullbackRightSubspace e B

end Grassmann.Pseudorandom
