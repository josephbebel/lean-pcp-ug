import UniqueGames.ConstantRegime.CompressedQary.Quotient.RightUniformGrassmannF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.PredicatesF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.Regularity

/-!
# Right quotient-patch off-diagonal keys

This file starts the staged right sampler construction.  The standard
Grassmann off-diagonal sampler chooses an `(r + 1)`-dimensional dual image and two distinct
`r`-faces below it.  The quotient-patch layer then samples concrete quotient patches from the
conditional fibers over those two faces.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section OffDiagFaceUniform

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_offDiagFaceUniform : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagFaceUniform : NeZero 2 :=
  ⟨by decide⟩

omit [FiniteDimensional F2 V] in
/-- The binary off-diagonal sampler is nonempty whenever its upper Grassmannian is nonempty. -/
theorem grassmannOffDiagSampler_nonempty_F2 {k : ℕ} (hk : 2 ≤ k)
    [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)] :
    Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) := by
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W⟩
  rcases offDiagFaces_nonempty_F2 (V := V) (k := k) hk W with ⟨faces⟩
  exact ⟨⟨W, faces⟩⟩

/-- The left sampled face of the binary off-diagonal sampler is uniform, for real averages. -/
theorem grassmannOffDiagSampler_leftFace_avg_uniform_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)]
    [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (F : GrassmannSubspace F2 V (k - 1) → ℝ) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        F s.faces.left.1) =
      Probability.avg F := by
  classical
  rw [grassmannOffDiagSampler_leftFace_avg_F2 (V := V) (k := k) hk
    (fun _W S => F S.1)]
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 1))) with ⟨S₀⟩
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W₀⟩
  have hswap := grassmann_incidence_swap_of_finiteDimensional F2 V
    (r := k - 1) (k := k) (Nat.sub_le k 1) S₀ W₀
    (fun S _W => F S)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact avg_const (F S)

/-- The right sampled face of the binary off-diagonal sampler is uniform, for real averages. -/
theorem grassmannOffDiagSampler_rightFace_avg_uniform_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)]
    [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (F : GrassmannSubspace F2 V (k - 1) → ℝ) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        F s.faces.right.1) =
      Probability.avg F := by
  classical
  rw [grassmannOffDiagSampler_rightFace_avg_F2 (V := V) (k := k) hk
    (fun _W S => F S.1)]
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 1))) with ⟨S₀⟩
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W₀⟩
  have hswap := grassmann_incidence_swap_of_finiteDimensional F2 V
    (r := k - 1) (k := k) (Nat.sub_le k 1) S₀ W₀
    (fun S _W => F S)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact avg_const (F S)

/-- The left sampled face of the binary off-diagonal sampler is uniform on hyperplanes. -/
theorem grassmannOffDiagSampler_leftFace_uniform_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)]
    [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (pred : GrassmannSubspace F2 V (k - 1) → Prop) [DecidablePred pred] :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if pred s.faces.left.1 then (1 : ℝ) else 0) =
      Probability.avg (fun S : GrassmannSubspace F2 V (k - 1) =>
        if pred S then (1 : ℝ) else 0) := by
  classical
  rw [grassmannOffDiagSampler_leftFace_avg_F2 (V := V) (k := k) hk
    (fun _W S => if pred S.1 then (1 : ℝ) else 0)]
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 1))) with ⟨S₀⟩
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W₀⟩
  have hswap := grassmann_incidence_swap_of_finiteDimensional F2 V
    (r := k - 1) (k := k) (Nat.sub_le k 1) S₀ W₀
    (fun S _W => if pred S then (1 : ℝ) else 0)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact avg_const (if pred S then (1 : ℝ) else 0)

/-- The right sampled face of the binary off-diagonal sampler is uniform on hyperplanes. -/
theorem grassmannOffDiagSampler_rightFace_uniform_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)]
    [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (pred : GrassmannSubspace F2 V (k - 1) → Prop) [DecidablePred pred] :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if pred s.faces.right.1 then (1 : ℝ) else 0) =
      Probability.avg (fun S : GrassmannSubspace F2 V (k - 1) =>
        if pred S then (1 : ℝ) else 0) := by
  classical
  rw [grassmannOffDiagSampler_rightFace_avg_F2 (V := V) (k := k) hk
    (fun _W S => if pred S.1 then (1 : ℝ) else 0)]
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 1))) with ⟨S₀⟩
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W₀⟩
  have hswap := grassmann_incidence_swap_of_finiteDimensional F2 V
    (r := k - 1) (k := k) (Nat.sub_le k 1) S₀ W₀
    (fun S _W => if pred S then (1 : ℝ) else 0)
  rw [← hswap]
  apply Probability.avg_eq_of_const
  intro S
  exact avg_const (if pred S then (1 : ℝ) else 0)

end OffDiagFaceUniform

end GrassmannAgreement

namespace AffineProjectionQuotientEdge
open Boolean

local instance instFactNatPrimeTwo_rightQuotientPatchOffDiag : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_rightQuotientPatchOffDiag : NeZero 2 :=
  ⟨by decide⟩

/-- A component-facing inter pair of right quotient patches, before adding an outer right vertex. -/
structure QuotientPatchInterPair (m r : ℕ) where
  p₁ : QuotientPatch 2 m r
  p₂ : QuotientPatch 2 m r
  span :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (r + 1)
  left_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) p₁.dualImageF2 span
  right_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) p₂.dualImageF2 span
  span_eq_sup :
    ((p₁.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
      (p₂.dualImageF2 : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) =
      (span : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))

namespace QuotientPatchInterPair

instance instFintype (m r : ℕ) : Fintype (QuotientPatchInterPair m r) := by
  classical
  refine Fintype.ofInjective
    (fun p : QuotientPatchInterPair m r => (p.p₁, p.p₂, p.span))
    ?_
  intro p q h
  cases p
  cases q
  simp at h
  rcases h with ⟨rfl, rfl, rfl⟩
  congr

end QuotientPatchInterPair

/-- The Grassmann off-diagonal base for right quotient-patch keys. -/
abbrev RightQuotientPatchOffDiagBase (m r : ℕ) :=
  GrassmannAgreement.GrassmannOffDiagSampler (𝔽 := F2)
    (V := Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r)

/-- The conditional concrete quotient-patch choices over a right off-diagonal Grassmann key. -/
abbrev RightQuotientPatchOffDiagFiber (m r : ℕ)
    (s : RightQuotientPatchOffDiagBase m r) :=
  QuotientPatchDualImageFiber m r s.faces.left.1 ×
    QuotientPatchDualImageFiber m r s.faces.right.1

/--
Staged right quotient-patch off-diagonal key: choose a Grassmann off-diagonal dual-image sample,
then choose one concrete quotient patch in each of the two sampled dual-image fibers.
-/
abbrev RightQuotientPatchOffDiagKey (m r : ℕ) :=
  Σ s : RightQuotientPatchOffDiagBase m r, RightQuotientPatchOffDiagFiber m r s

/-- Every right dual image has a nonempty quotient-patch fiber. -/
theorem exists_quotientPatch_dualImageF2_eq
    {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    ∃ patch : QuotientPatch 2 m r, patch.dualImageF2 = W := by
  rcases exists_surjectiveBinaryMatrixRows_dualImageF2_eq (m := m) (r := r) W with
    ⟨rows, hrows⟩
  let patch : QuotientPatch 2 m r :=
    (quotientPatchEquivSurjectiveRowsProd m r).symm
      (rows, (0 : SmallLabelSpace 2 r))
  refine ⟨patch, ?_⟩
  have hdual := quotientPatch_dualImageF2_eq_surjectiveRowsDualImageF2
    (m := m) (r := r) patch
  rw [hdual]
  change surjectiveBinaryMatrixRowsDualImageF2
      ((quotientPatchEquivSurjectiveRowsProd m r
        ((quotientPatchEquivSurjectiveRowsProd m r).symm
          (rows, (0 : SmallLabelSpace 2 r)))).1) = W
  simp [hrows]

/-- Every right dual image has a nonempty quotient-patch fiber. -/
theorem quotientPatchDualImageFiber_nonempty
    {m r : ℕ}
    (W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    Nonempty (QuotientPatchDualImageFiber m r W) := by
  rcases exists_quotientPatch_dualImageF2_eq (m := m) (r := r) W with
    ⟨patch, hpatch⟩
  exact ⟨⟨patch, hpatch⟩⟩

/--
Uniform quotient patches disintegrate as: first sample the dual image uniformly, then sample
uniformly inside the concrete fiber over that dual image.
-/
theorem quotientPatch_avg_eq_avg_dualImageFiber
    {m r : ℕ}
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg F =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1)) := by
  classical
  have :
      ∀ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        Nonempty (QuotientPatchDualImageFiber m r W) := by
    intro W
    exact quotientPatchDualImageFiber_nonempty (m := m) (r := r) W
  rcases (inferInstance :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r)) with
    ⟨W₀⟩
  let n : ℕ := Fintype.card (QuotientPatchDualImageFiber m r W₀)
  have hcard :
      ∀ W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r,
        Fintype.card (QuotientPatchDualImageFiber m r W) = n := by
    intro W
    exact quotientPatchDualImageFiber_card_eq (m := m) (r := r) W W₀
  calc
    Probability.avg F =
      Probability.avg
        (fun x : Sigma (fun W :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
          QuotientPatchDualImageFiber m r W) => F x.2.1) := by
        rw [← GrassmannAgreement.avg_comp_equiv
          (quotientPatchEquivDualImageSigma m r)
          (fun x : Sigma (fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
            QuotientPatchDualImageFiber m r W) => F x.2.1)]
        rfl
    _ =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1)) := by
        exact GrassmannAgreement.avg_sigma_of_fiber_card_const
          (α := GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r)
          (β := fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
            QuotientPatchDualImageFiber m r W)
          n hcard
          (fun x : Sigma (fun W :
            GrassmannAgreement.GrassmannSubspace F2
              (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
            QuotientPatchDualImageFiber m r W) => F x.2.1)

/-- Averaging over an unused nonempty left product coordinate does not change the average. -/
theorem avg_prod_ignore_left
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (F : β → ℝ) :
    Probability.avg (fun p : α × β => F p.2) = Probability.avg F := by
  calc
    Probability.avg (fun p : α × β => F p.2)
        =
      Probability.avg (fun p : β × α => F p.1) := by
        refine avg_equiv (Equiv.prodComm α β)
          (fun p : α × β => F p.2)
          (fun p : β × α => F p.1) ?_
        intro p
        rfl
    _ = Probability.avg F := by
        exact mixedGrassmann_avg_prod_ignore_right F

namespace RightQuotientPatchOffDiagKey

/-- The sampled Grassmann off-diagonal datum. -/
def grassmannKey {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    GrassmannAgreement.GrassmannOffDiagSampler (𝔽 := F2)
      (V := Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r) :=
  key.1

/-- The left concrete quotient patch sampled in the left dual-image fiber. -/
def leftPatch {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    QuotientPatch 2 m r :=
  key.2.1.1

/-- The right concrete quotient patch sampled in the right dual-image fiber. -/
def rightPatch {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    QuotientPatch 2 m r :=
  key.2.2.1

/-- The `(r + 1)`-dimensional dual image spanning the two sampled endpoint dual images. -/
def span {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) (r + 1) :=
  key.grassmannKey.patch

@[simp]
theorem leftPatch_dualImageF2 {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    key.leftPatch.dualImageF2 = key.grassmannKey.faces.left.1 :=
  key.2.1.2

@[simp]
theorem rightPatch_dualImageF2 {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    key.rightPatch.dualImageF2 = key.grassmannKey.faces.right.1 :=
  key.2.2.2

/-- The concrete fiber over every Grassmann off-diagonal key is nonempty. -/
theorem fiber_nonempty {m r : ℕ} (s : RightQuotientPatchOffDiagBase m r) :
    Nonempty (RightQuotientPatchOffDiagFiber m r s) := by
  rcases quotientPatchDualImageFiber_nonempty (m := m) (r := r) s.faces.left.1 with
    ⟨left⟩
  rcases quotientPatchDualImageFiber_nonempty (m := m) (r := r) s.faces.right.1 with
    ⟨right⟩
  exact ⟨(left, right)⟩

/-- The conditional concrete fiber size is independent of the sampled off-diagonal key. -/
theorem fiber_card_eq
    {m r : ℕ} (s : RightQuotientPatchOffDiagBase m r)
    (W₀ :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r) :
    Fintype.card (RightQuotientPatchOffDiagFiber m r s) =
      Fintype.card (QuotientPatchDualImageFiber m r W₀) *
        Fintype.card (QuotientPatchDualImageFiber m r W₀) := by
  classical
  have hleft :=
    quotientPatchDualImageFiber_card_eq (m := m) (r := r) s.faces.left.1 W₀
  have hright :=
    quotientPatchDualImageFiber_card_eq (m := m) (r := r) s.faces.right.1 W₀
  rw [Fintype.card_prod, hleft, hright]

/--
For staged right off-diagonal keys, forgetting the concrete quotient-patch choices has the
uniform Grassmann off-diagonal marginal.
-/
theorem grassmannKey_avg
    {m r : ℕ}
    [Fintype (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (F : RightQuotientPatchOffDiagBase m r → ℝ) :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r => F key.grassmannKey) =
      Probability.avg F := by
  classical
  have :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Nonempty (RightQuotientPatchOffDiagFiber m r s) := by
    intro s
    exact fiber_nonempty (m := m) (r := r) s
  rcases (inferInstance :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r)) with
    ⟨W₀⟩
  let n : ℕ :=
    Fintype.card (QuotientPatchDualImageFiber m r W₀) *
      Fintype.card (QuotientPatchDualImageFiber m r W₀)
  have hcard :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Fintype.card (RightQuotientPatchOffDiagFiber m r s) = n := by
    intro s
    exact fiber_card_eq (m := m) (r := r) s W₀
  simpa [RightQuotientPatchOffDiagKey, grassmannKey]
    using
      (GrassmannAgreement.avg_sigma_fst_of_fiber_card_const
        (α := RightQuotientPatchOffDiagBase m r)
        (β := RightQuotientPatchOffDiagFiber m r)
        n hcard F)

/-- The left concrete patch dual image has the left Grassmann-face marginal. -/
theorem leftDualImage_avg_eq_leftFace_avg
    {m r : ℕ}
    [Fintype (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.leftPatch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if pred s.faces.left.1 then (1 : ℝ) else 0) := by
  calc
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.leftPatch.dualImageF2 then (1 : ℝ) else 0)
        =
      Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.grassmannKey.faces.left.1 then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro key
        rw [leftPatch_dualImageF2]
    _ =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if pred s.faces.left.1 then (1 : ℝ) else 0) := by
        exact grassmannKey_avg
          (m := m) (r := r)
          (F := fun s : RightQuotientPatchOffDiagBase m r =>
            if pred s.faces.left.1 then (1 : ℝ) else 0)

/-- The right concrete patch dual image has the right Grassmann-face marginal. -/
theorem rightDualImage_avg_eq_rightFace_avg
    {m r : ℕ}
    [Fintype (RightQuotientPatchOffDiagBase m r)]
    [Nonempty (RightQuotientPatchOffDiagBase m r)]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.rightPatch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if pred s.faces.right.1 then (1 : ℝ) else 0) := by
  calc
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.rightPatch.dualImageF2 then (1 : ℝ) else 0)
        =
      Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.grassmannKey.faces.right.1 then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro key
        rw [rightPatch_dualImageF2]
    _ =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        if pred s.faces.right.1 then (1 : ℝ) else 0) := by
        exact grassmannKey_avg
          (m := m) (r := r)
          (F := fun s : RightQuotientPatchOffDiagBase m r =>
            if pred s.faces.right.1 then (1 : ℝ) else 0)

/-- The staged right off-diagonal key has uniform left endpoint dual-image marginal. -/
theorem leftDualImage_uniform
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.leftPatch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        if pred W then (1 : ℝ) else 0) := by
  classical
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  have :
      Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := Module.Dual F2 (AffineLabelSpace 2 m)) hk
  have :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1)) := by
    simpa using
      (inferInstance :
        Nonempty
          (GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r))
  have :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1),
        Nonempty (GrassmannAgreement.GrassmannPatchOver F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S) := by
    simpa using
      (inferInstance :
        ∀ S :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r,
          Nonempty (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S))
  rw [leftDualImage_avg_eq_leftFace_avg (m := m) (r := r) pred]
  exact GrassmannAgreement.grassmannOffDiagSampler_leftFace_uniform_F2
    (V := Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) hk pred

/-- The staged right off-diagonal key has uniform right endpoint dual-image marginal. -/
theorem rightDualImage_uniform
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (pred :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r → Prop)
    [DecidablePred pred] :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r =>
        if pred key.rightPatch.dualImageF2 then (1 : ℝ) else 0) =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        if pred W then (1 : ℝ) else 0) := by
  classical
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  have :
      Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := Module.Dual F2 (AffineLabelSpace 2 m)) hk
  have :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1)) := by
    simpa using
      (inferInstance :
        Nonempty
          (GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r))
  have :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1),
        Nonempty (GrassmannAgreement.GrassmannPatchOver F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S) := by
    simpa using
      (inferInstance :
        ∀ S :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r,
          Nonempty (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S))
  rw [rightDualImage_avg_eq_rightFace_avg (m := m) (r := r) pred]
  exact GrassmannAgreement.grassmannOffDiagSampler_rightFace_uniform_F2
    (V := Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) hk pred

/-- The staged right off-diagonal key has uniform left concrete quotient-patch marginal. -/
theorem leftPatch_avg_eq_quotientPatch_avg
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r => F key.leftPatch) =
      Probability.avg F := by
  classical
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  have :
      Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := Module.Dual F2 (AffineLabelSpace 2 m)) hk
  have :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1)) := by
    simpa using
      (inferInstance :
        Nonempty
          (GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r))
  have :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1),
        Nonempty (GrassmannAgreement.GrassmannPatchOver F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S) := by
    simpa using
      (inferInstance :
        ∀ S :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r,
          Nonempty (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S))
  have :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Nonempty (RightQuotientPatchOffDiagFiber m r s) := by
    intro s
    exact fiber_nonempty (m := m) (r := r) s
  rcases (inferInstance :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r)) with
    ⟨W₀⟩
  let n : ℕ :=
    Fintype.card (QuotientPatchDualImageFiber m r W₀) *
      Fintype.card (QuotientPatchDualImageFiber m r W₀)
  have hcard :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Fintype.card (RightQuotientPatchOffDiagFiber m r s) = n := by
    intro s
    exact fiber_card_eq (m := m) (r := r) s W₀
  calc
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r => F key.leftPatch)
        =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        Probability.avg (fun pair : RightQuotientPatchOffDiagFiber m r s => F pair.1.1)) := by
        simpa [RightQuotientPatchOffDiagKey, leftPatch]
          using
            (GrassmannAgreement.avg_sigma_of_fiber_card_const
              (α := RightQuotientPatchOffDiagBase m r)
              (β := RightQuotientPatchOffDiagFiber m r)
              n hcard
              (fun x : Sigma (RightQuotientPatchOffDiagFiber m r) => F x.2.1.1))
    _ =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r s.faces.left.1 => F patch.1)) := by
        apply Probability.avg_eq_of_const
        intro s
        have : Nonempty (QuotientPatchDualImageFiber m r s.faces.right.1) :=
          quotientPatchDualImageFiber_nonempty (m := m) (r := r) s.faces.right.1
        exact mixedGrassmann_avg_prod_ignore_right
          (α := QuotientPatchDualImageFiber m r s.faces.left.1)
          (β := QuotientPatchDualImageFiber m r s.faces.right.1)
          (fun patch : QuotientPatchDualImageFiber m r s.faces.left.1 => F patch.1)
    _ =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1)) := by
        exact GrassmannAgreement.grassmannOffDiagSampler_leftFace_avg_uniform_F2
          (V := Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) hk
          (fun W =>
            Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1))
    _ = Probability.avg F := by
        exact (quotientPatch_avg_eq_avg_dualImageFiber (m := m) (r := r) F).symm

/-- The staged right off-diagonal key has uniform right concrete quotient-patch marginal. -/
theorem rightPatch_avg_eq_quotientPatch_avg
    {m r : ℕ} (hr : 1 ≤ r)
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r)]
    [Fintype
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [Nonempty
      (GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r))]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Fintype (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ S :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) r,
      Nonempty (GrassmannAgreement.GrassmannPatchOver F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      Fintype (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    [∀ W :
      GrassmannAgreement.GrassmannSubspace F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r),
      DecidableEq (GrassmannAgreement.GrassmannFaceUnder F2
        (Module.Dual F2 (AffineLabelSpace 2 m)) (r := Nat.succ r - 1) W)]
    (F : QuotientPatch 2 m r → ℝ) :
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r => F key.rightPatch) =
      Probability.avg F := by
  classical
  have hk : 2 ≤ Nat.succ r := Nat.succ_le_succ hr
  have :
      Nonempty (RightQuotientPatchOffDiagBase m r) :=
    GrassmannAgreement.grassmannOffDiagSampler_nonempty_F2
      (V := Module.Dual F2 (AffineLabelSpace 2 m)) hk
  have :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1)) := by
    simpa using
      (inferInstance :
        Nonempty
          (GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r))
  have :
      ∀ S :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (Nat.succ r - 1),
        Nonempty (GrassmannAgreement.GrassmannPatchOver F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S) := by
    simpa using
      (inferInstance :
        ∀ S :
          GrassmannAgreement.GrassmannSubspace F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) r,
          Nonempty (GrassmannAgreement.GrassmannPatchOver F2
            (Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) S))
  have :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Nonempty (RightQuotientPatchOffDiagFiber m r s) := by
    intro s
    exact fiber_nonempty (m := m) (r := r) s
  rcases (inferInstance :
      Nonempty
        (GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r)) with
    ⟨W₀⟩
  let n : ℕ :=
    Fintype.card (QuotientPatchDualImageFiber m r W₀) *
      Fintype.card (QuotientPatchDualImageFiber m r W₀)
  have hcard :
      ∀ s : RightQuotientPatchOffDiagBase m r,
        Fintype.card (RightQuotientPatchOffDiagFiber m r s) = n := by
    intro s
    exact fiber_card_eq (m := m) (r := r) s W₀
  calc
    Probability.avg (fun key : RightQuotientPatchOffDiagKey m r => F key.rightPatch)
        =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        Probability.avg (fun pair : RightQuotientPatchOffDiagFiber m r s => F pair.2.1)) := by
        simpa [RightQuotientPatchOffDiagKey, rightPatch]
          using
            (GrassmannAgreement.avg_sigma_of_fiber_card_const
              (α := RightQuotientPatchOffDiagBase m r)
              (β := RightQuotientPatchOffDiagFiber m r)
              n hcard
              (fun x : Sigma (RightQuotientPatchOffDiagFiber m r) => F x.2.2.1))
    _ =
      Probability.avg (fun s : RightQuotientPatchOffDiagBase m r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r s.faces.right.1 => F patch.1)) := by
        apply Probability.avg_eq_of_const
        intro s
        have : Nonempty (QuotientPatchDualImageFiber m r s.faces.left.1) :=
          quotientPatchDualImageFiber_nonempty (m := m) (r := r) s.faces.left.1
        exact avg_prod_ignore_left
          (α := QuotientPatchDualImageFiber m r s.faces.left.1)
          (β := QuotientPatchDualImageFiber m r s.faces.right.1)
          (fun patch : QuotientPatchDualImageFiber m r s.faces.right.1 => F patch.1)
    _ =
      Probability.avg (fun W :
        GrassmannAgreement.GrassmannSubspace F2
          (Module.Dual F2 (AffineLabelSpace 2 m)) r =>
        Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1)) := by
        exact GrassmannAgreement.grassmannOffDiagSampler_rightFace_avg_uniform_F2
          (V := Module.Dual F2 (AffineLabelSpace 2 m)) (k := Nat.succ r) hk
          (fun W =>
            Probability.avg (fun patch : QuotientPatchDualImageFiber m r W => F patch.1))
    _ = Probability.avg F := by
        exact (quotientPatch_avg_eq_avg_dualImageFiber (m := m) (r := r) F).symm

/-- The left endpoint dual image is contained in the sampled span. -/
theorem left_le_span {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) key.leftPatch.dualImageF2 key.span := by
  rw [leftPatch_dualImageF2]
  exact key.grassmannKey.faces.left.2

/-- The right endpoint dual image is contained in the sampled span. -/
theorem right_le_span {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 m)) key.rightPatch.dualImageF2 key.span := by
  rw [rightPatch_dualImageF2]
  exact key.grassmannKey.faces.right.2

/-- The sampled span is exactly the sum of the two endpoint dual images. -/
theorem span_eq_sup {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    ((key.leftPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
      (key.rightPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) =
      (key.span : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
  have hspan := key.grassmannKey.toAdjacentPair.span_eq_sup
  calc
    ((key.leftPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
      (key.rightPatch.dualImageF2 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))))
        =
      ((key.grassmannKey.faces.left.1 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) ⊔
      (key.grassmannKey.faces.right.1 :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m)))) := by
        rw [leftPatch_dualImageF2, rightPatch_dualImageF2]
    _ = (key.span : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 m))) := by
        simpa [span, grassmannKey] using hspan

/-- Forget a staged key to the component-facing quotient-patch inter-pair record. -/
def toInterPair {m r : ℕ} (key : RightQuotientPatchOffDiagKey m r) :
    QuotientPatchInterPair m r where
  p₁ := key.leftPatch
  p₂ := key.rightPatch
  span := key.span
  left_le_span := key.left_le_span
  right_le_span := key.right_le_span
  span_eq_sup := key.span_eq_sup

end RightQuotientPatchOffDiagKey

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
