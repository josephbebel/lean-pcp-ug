import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.SamplerF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairF2

/-!
# Uniformity facts for the concrete off-diagonal sampler

This file identifies the adjacent-pair type in the hyperplane case with the sampler consisting
of a `k`-patch and an ordered pair of distinct `(k-1)` faces below it. It proves the uniform
patch marginal for the binary sampler under the stated dimension hypotheses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section AdjacentPairEquiv

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]

/-- Off-diagonal face data is an ordered distinct pair of faces below the same patch. -/
def offDiagFacesEquivOrderedDistinctPair {k : ℕ} (W : GrassmannSubspace 𝔽 V k) :
    OffDiagFaces (𝔽 := 𝔽) (V := V) k W ≃
      OrderedDistinctPair (GrassmannFaceUnder 𝔽 V (r := k - 1) W) where
  toFun s := ⟨(s.left, s.right), s.distinct⟩
  invFun p :=
    { left := p.1.1
      right := p.1.2
      distinct := p.2 }
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

noncomputable instance instFintypeOffDiagFaces {k : ℕ}
    (W : GrassmannSubspace 𝔽 V k)
    [Fintype (GrassmannFaceUnder 𝔽 V (r := k - 1) W)]
    [DecidableEq (GrassmannFaceUnder 𝔽 V (r := k - 1) W)] :
    Fintype (OffDiagFaces (𝔽 := 𝔽) (V := V) k W) :=
  Fintype.ofEquiv
    (OrderedDistinctPair (GrassmannFaceUnder 𝔽 V (r := k - 1) W))
    (offDiagFacesEquivOrderedDistinctPair (𝔽 := 𝔽) (V := V) W).symm

noncomputable instance instFintypeGrassmannOffDiagSampler {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)]
    [∀ W : GrassmannSubspace 𝔽 V k,
      Fintype (OffDiagFaces (𝔽 := 𝔽) (V := V) k W)] :
    Fintype (GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k) :=
  Fintype.ofEquiv
    (Sigma (fun W : GrassmannSubspace 𝔽 V k =>
      OffDiagFaces (𝔽 := 𝔽) (V := V) k W))
    (GrassmannOffDiagSampler.equivSigma (𝔽 := 𝔽) (V := V) k).symm

omit [FiniteDimensional 𝔽 V] in
/-- Off-diagonal faces are nonempty when the face fiber has at least two elements. -/
theorem offDiagFaces_nonempty_of_one_lt_face_card {k : ℕ}
    (W : GrassmannSubspace 𝔽 V k)
    [Fintype (GrassmannFaceUnder 𝔽 V (r := k - 1) W)]
    (hcard : 1 < Fintype.card (GrassmannFaceUnder 𝔽 V (r := k - 1) W)) :
    Nonempty (OffDiagFaces (𝔽 := 𝔽) (V := V) k W) := by
  rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨S, T, hST⟩
  exact ⟨{ left := S, right := T, distinct := hST }⟩

omit [FiniteDimensional 𝔽 V] in
/-- In the hyperplane case, the two faces of an adjacent pair are genuinely distinct. -/
theorem grassmannAdjacentPair_left_ne_right_of_hyperplane
    {k : ℕ} (hk : 1 ≤ k)
    (a : GrassmannAdjacentPair 𝔽 V (k - 1) k) :
    a.left ≠ a.right := by
  intro hleft_right
  have hsub_eq :
      (a.left : Submodule 𝔽 V) = (a.span : Submodule 𝔽 V) := by
    have hsup :
        (a.left : Submodule 𝔽 V) ⊔ (a.right : Submodule 𝔽 V) =
          (a.left : Submodule 𝔽 V) := by
      simp [hleft_right]
    have hspan := a.span_eq_sup
    rw [hsup] at hspan
    exact hspan
  have hdim : k - 1 = k := by
    calc
      k - 1 = Module.finrank 𝔽 (a.left : Submodule 𝔽 V) := a.left.finrank_eq.symm
      _ = Module.finrank 𝔽 (a.span : Submodule 𝔽 V) := by rw [hsub_eq]
      _ = k := a.span.finrank_eq
  omega

/--
Adjacent hyperplane pairs are the same data as an explicit off-diagonal patch/faces sample.
-/
noncomputable def grassmannAdjacentPairEquivOffDiagSampler
    {k : ℕ} (hk : 1 ≤ k) :
    GrassmannAdjacentPair 𝔽 V (k - 1) k ≃
      GrassmannOffDiagSampler (𝔽 := 𝔽) (V := V) k where
  toFun a :=
    { patch := a.span
      faces :=
        { left := ⟨a.left, a.left_le_span⟩
          right := ⟨a.right, a.right_le_span⟩
          distinct := by
            intro hfaces
            have hsub : a.left = a.right := by
              exact Subtype.ext_iff.mp hfaces
            exact grassmannAdjacentPair_left_ne_right_of_hyperplane
              (𝔽 := 𝔽) (V := V) hk a hsub } }
  invFun s := s.toAdjacentPair
  left_inv a := by
    cases a
    simp [GrassmannOffDiagSampler.toAdjacentPair,
      grassmannAdjacentPairOfDistinctHyperplaneFaces]
  right_inv s := by
    cases s with
    | mk W faces =>
        cases faces
        rfl

end AdjacentPairEquiv

section UniformMarginal

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_offDiagUniform : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagUniform : NeZero 2 :=
  ⟨by decide⟩

lemma two_pow_sub_one_gt_one {k : ℕ} (hk : 2 ≤ k) :
    1 < 2 ^ k - 1 := by
  have hpow : 2 ^ 2 ≤ 2 ^ k := by
    exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  norm_num at hpow ⊢
  omega

omit [FiniteDimensional F2 V] in
/-- Every binary `k`-patch with `2 ≤ k` has an off-diagonal hyperplane-face sample. -/
theorem offDiagFaces_nonempty_F2 {k : ℕ} (hk : 2 ≤ k)
    (W : GrassmannSubspace F2 V k)
    [Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)] :
    Nonempty (OffDiagFaces (𝔽 := F2) (V := V) k W) := by
  have hcard :
      Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = 2 ^ k - 1 :=
    grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
  apply offDiagFaces_nonempty_of_one_lt_face_card (𝔽 := F2) (V := V) W
  rw [hcard]
  exact two_pow_sub_one_gt_one hk

omit [FiniteDimensional F2 V] in
/--
The explicit off-diagonal sampler has uniform patch marginal: sampling a patch and then an
ordered distinct pair of hyperplane faces projects back to the uniform patch distribution.
-/
theorem grassmannOffDiagSampler_patch_uniform_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (P : GrassmannSubspace F2 V k → Prop) [DecidablePred P] :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if P s.patch then (1 : ℝ) else 0) =
        finitePredicateMass P := by
  classical
  let n : ℕ := (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1)
  have :
      ∀ W : GrassmannSubspace F2 V k,
        Nonempty (OffDiagFaces (𝔽 := F2) (V := V) k W) := by
    intro W
    exact offDiagFaces_nonempty_F2 (V := V) hk W
  have hcard :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W) = n := by
    intro W
    have hface :
        Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = 2 ^ k - 1 :=
      grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
    calc
      Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W)
          =
        Fintype.card
          (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) := by
            exact Fintype.card_congr
              (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
      _ =
        Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) *
            Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) -
          Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) := by
            exact orderedDistinctPair_card_eq
              (GrassmannFaceUnder F2 V (r := k - 1) W)
      _ = n := by
            simp [n, hface]
  calc
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if P s.patch then (1 : ℝ) else 0)
        =
      Probability.avg
        (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
          OffDiagFaces (𝔽 := F2) (V := V) k W) =>
            if P s.1 then (1 : ℝ) else 0) := by
        rw [← avg_comp_equiv
          (GrassmannOffDiagSampler.equivSigma (𝔽 := F2) (V := V) k)
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              if P s.1 then (1 : ℝ) else 0)]
        rfl
    _ = Probability.avg (fun W : GrassmannSubspace F2 V k => if P W then (1 : ℝ) else 0) := by
        exact avg_sigma_fst_of_fiber_card_const
          (α := GrassmannSubspace F2 V k)
          (β := fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W)
          n hcard
          (fun W => if P W then (1 : ℝ) else 0)
    _ = finitePredicateMass P := rfl

/-- The concrete hyperplane adjacent-pair model has uniform patch marginal. -/
theorem grassmannAdjacentPairCoverModel_hasUniformPatchMarginal_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [Fintype (GrassmannAdjacentPair F2 V (k - 1) k)]
    [Nonempty (GrassmannAdjacentPair F2 V (k - 1) k)]
    [DecidableEq (V →ₗ[F2] F2)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S) :
    (grassmannAdjacentPairCoverModel F2 V f g).HasUniformPatchMarginal := by
  classical
  intro P hP
  let e := grassmannAdjacentPairEquivOffDiagSampler
    (𝔽 := F2) (V := V) (k := k) (le_trans (by norm_num : 1 ≤ 2) hk)
  change
    finitePredicateMass
        (fun a : GrassmannAdjacentPair F2 V (k - 1) k => P a.span) =
      finitePredicateMass P
  unfold finitePredicateMass
  calc
    Probability.avg (fun x : GrassmannAdjacentPair F2 V (k - 1) k =>
        if P x.span then (1 : ℝ) else 0)
        =
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if P s.patch then (1 : ℝ) else 0) := by
        rw [← avg_comp_equiv e
          (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if P s.patch then (1 : ℝ) else 0)]
        rfl
    _ = Probability.avg (fun x : GrassmannSubspace F2 V k => if P x then (1 : ℝ) else 0) :=
        grassmannOffDiagSampler_patch_uniform_F2 (V := V) hk P

end UniformMarginal

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
