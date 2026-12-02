import PCP.MRLowDegree.Section4.AffineFlatAlgebra
import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction
import PCP.MRLowDegree.Section4.Uniformity

/-!
# Moshkovitz–Raz §4, Proposition 4.4: every `k`-flat lies in the same number of `k'`-flats

This file proves `PCP.MRLowDegree.SubfieldAffineFlat.exists_superflatCount_const`
(Proposition 4.4 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*):

> For `k ≤ k' ≤ m` there is a constant `T` such that every represented flat
> `s ∈ S^m_k` is contained in exactly `T` flats of dimension `k'`.

The proof has two independent parts:

* **Grassmannian uniformity** (`containing_submodule_card_uniform`):
  for `K`-submodules `W₁ W₂` of a finite-dimensional `K`-space of equal dimension, the
  number of `k'`-dimensional `K`-subspaces containing `W₁` equals the number
  containing `W₂`.  This is `GLₘ(K)`-transitivity on equal-rank subspaces,
  via a `K`-linear ambient automorphism (`exists_linearEquiv_map_eq`, built from
  complements).  The same argument gives the count of subspaces contained in `W`
  (`contained_submodule_card_uniform`).

* **Super-flat ↔ containing-`K`-subspace correspondence**: the map
  `s' ↦ directionSubmodule s'` (`superToContaining`) fibers the `k'`-flats
  containing `s` over the `k'`-dimensional `K`-subspaces containing
  `directionSubmodule s`.  Each fiber is the set of frames representing one fixed
  carrier `s.base + baseChangeSpan Y'`, of constant size `T(k')` (Proposition 4.1,
  `exists_frameMultiplicity_const`).  The recovery of `Y'` from the carrier
  is `baseChangeSpan_injective` (base change along the field extension `K → F`
  is injective on submodules, proved by a dimension count).

The two parts combine in `superflat_card_eq_mul_grassmannian` and then
`exists_superflatCount_const`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

/-! ## Grassmannian uniformity over `K`

Pure linear algebra: the count of `k'`-dimensional subspaces containing a fixed
subspace `W` of a finite-dimensional `K`-space depends only on `finrank W`.
-/

section Grassmannian

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **GLₘ(K)-transitivity on equal-rank subspaces.**  Two `K`-submodules of a
finite-dimensional `K`-space of equal dimension are related by a `K`-linear
automorphism of the whole space. -/
theorem exists_linearEquiv_map_eq (W₁ W₂ : Submodule K V)
    (h : Module.finrank K W₁ = Module.finrank K W₂) :
    ∃ φ : V ≃ₗ[K] V, Submodule.map (φ : V →ₗ[K] V) W₁ = W₂ := by
  classical
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl W₂
  -- complements have equal dimension
  have hsum₁ : Module.finrank K W₁ + Module.finrank K C₁ = Module.finrank K V := by
    rw [← Module.finrank_prod]
    exact (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).finrank_eq
  have hsum₂ : Module.finrank K W₂ + Module.finrank K C₂ = Module.finrank K V := by
    rw [← Module.finrank_prod]
    exact (Submodule.prodEquivOfIsCompl W₂ C₂ hC₂).finrank_eq
  have hC : Module.finrank K C₁ = Module.finrank K C₂ := by omega
  -- equivalences on the pieces
  let eW : W₁ ≃ₗ[K] W₂ := LinearEquiv.ofFinrankEq _ _ h
  let eC : C₁ ≃ₗ[K] C₂ := LinearEquiv.ofFinrankEq _ _ hC
  -- assemble: V ≃ W₁ × C₁ ≃ W₂ × C₂ ≃ V
  let φ : V ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).symm ≪≫ₗ
      (eW.prodCongr eC) ≪≫ₗ (Submodule.prodEquivOfIsCompl W₂ C₂ hC₂)
  refine ⟨φ, ?_⟩
  -- It suffices to show `map φ W₁ ≤ W₂`, then conclude by equal finrank.
  have hle : Submodule.map (φ : V →ₗ[K] V) W₁ ≤ W₂ := by
    rintro _ ⟨x, hx, rfl⟩
    -- `(prodEquivOfIsCompl W₁ C₁).symm x = (⟨x, hx⟩, 0)` for `x ∈ W₁`
    have hsymm : (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).symm x = (⟨x, hx⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl W₁ C₁ hC₁).injective
      rw [LinearEquiv.apply_symm_apply]
      rw [← LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl]
      simp
    show φ x ∈ W₂
    simp only [φ, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply, map_zero]
    have hval : (W₂.prodEquivOfIsCompl C₂ hC₂) (eW ⟨x, hx⟩, 0) = ((eW ⟨x, hx⟩ : W₂) : V) := by
      rw [← LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl]; simp
    rw [hval]
    exact (eW ⟨x, hx⟩).2
  have hfr : Module.finrank K (Submodule.map (φ : V →ₗ[K] V) W₁) = Module.finrank K W₂ := by
    rw [LinearEquiv.finrank_map_eq, h]
  exact Submodule.eq_of_le_of_finrank_eq hle hfr

/-- The set of `k'`-dimensional `K`-subspaces of `V` containing a fixed subspace
`W`, as a subtype. -/
abbrev containingSubspaces (W : Submodule K V) (k' : ℕ) :=
  {Y : Submodule K V // W ≤ Y ∧ Module.finrank K Y = k'}

/-- A `K`-linear automorphism `φ` of `V` induces an equivalence between the
`k'`-dimensional subspaces containing `W` and those containing `Submodule.map φ
W`.  (The bijection is `Y ↦ Submodule.map φ Y`.) -/
def containingSubspacesEquivOfLinearEquiv (φ : V ≃ₗ[K] V) (W : Submodule K V) (k' : ℕ) :
    containingSubspaces W k' ≃ containingSubspaces (Submodule.map (φ : V →ₗ[K] V) W) k' where
  toFun Y := ⟨Submodule.map (φ : V →ₗ[K] V) Y.1, by
    refine ⟨?_, ?_⟩
    · exact Submodule.map_mono Y.2.1
    · rw [LinearEquiv.finrank_map_eq]; exact Y.2.2⟩
  invFun Y := ⟨Submodule.comap (φ : V →ₗ[K] V) Y.1, by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Submodule.mem_comap]
      exact Y.2.1 ⟨x, hx, rfl⟩
    · have : Submodule.comap (φ : V →ₗ[K] V) Y.1 = Submodule.map (φ.symm : V →ₗ[K] V) Y.1 := by
        rw [Submodule.comap_equiv_eq_map_symm]
      rw [this, LinearEquiv.finrank_map_eq]; exact Y.2.2⟩
  left_inv Y := by
    apply Subtype.ext
    simp [Submodule.comap_map_eq_of_injective φ.injective]
  right_inv Y := by
    apply Subtype.ext
    simp [Submodule.map_comap_eq_of_surjective φ.surjective]

/-- **Grassmannian uniformity.**  The number of `k'`-dimensional `K`-subspaces
of a finite-dimensional `K`-space containing a fixed subspace `W` depends only
on `Module.finrank K W`.  (This is `GLₘ(K)`-transitivity on
equal-rank subspaces.) -/
theorem containing_submodule_card_uniform (W₁ W₂ : Submodule K V) (k' : ℕ)
    (h : Module.finrank K W₁ = Module.finrank K W₂) :
    Nat.card (containingSubspaces W₁ k') = Nat.card (containingSubspaces W₂ k') := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_eq W₁ W₂ h
  have e := containingSubspacesEquivOfLinearEquiv φ W₁ k'
  rw [hφ] at e
  exact Nat.card_congr e

/-- The set of `k'`-dimensional `K`-subspaces of `V` contained in a fixed
subspace `W`, as a subtype.  (The "sub-Grassmannian" of `W`.) -/
abbrev containedSubspaces (W : Submodule K V) (k' : ℕ) :=
  {Y : Submodule K V // Y ≤ W ∧ Module.finrank K Y = k'}

/-- A `K`-linear automorphism `φ` of `V` induces an equivalence between the
`k'`-dimensional subspaces contained in `W` and those contained in `Submodule.map
φ W`.  (The bijection is `Y ↦ Submodule.map φ Y`.) -/
def containedSubspacesEquivOfLinearEquiv (φ : V ≃ₗ[K] V) (W : Submodule K V) (k' : ℕ) :
    containedSubspaces W k' ≃ containedSubspaces (Submodule.map (φ : V →ₗ[K] V) W) k' where
  toFun Y := ⟨Submodule.map (φ : V →ₗ[K] V) Y.1, by
    refine ⟨?_, ?_⟩
    · exact Submodule.map_mono Y.2.1
    · rw [LinearEquiv.finrank_map_eq]; exact Y.2.2⟩
  invFun Y := ⟨Submodule.comap (φ : V →ₗ[K] V) Y.1, by
    refine ⟨?_, ?_⟩
    · have hmono : Submodule.comap (φ : V →ₗ[K] V) Y.1 ≤
          Submodule.comap (φ : V →ₗ[K] V) (Submodule.map (φ : V →ₗ[K] V) W) :=
        Submodule.comap_mono Y.2.1
      rwa [Submodule.comap_map_eq_of_injective φ.injective] at hmono
    · have : Submodule.comap (φ : V →ₗ[K] V) Y.1 = Submodule.map (φ.symm : V →ₗ[K] V) Y.1 := by
        rw [Submodule.comap_equiv_eq_map_symm]
      rw [this, LinearEquiv.finrank_map_eq]; exact Y.2.2⟩
  left_inv Y := by
    apply Subtype.ext
    simp [Submodule.comap_map_eq_of_injective φ.injective]
  right_inv Y := by
    apply Subtype.ext
    simp [Submodule.map_comap_eq_of_surjective φ.surjective]

/-- **Sub-Grassmannian uniformity.**  The number of `k'`-dimensional `K`-subspaces
of a finite-dimensional `K`-space contained in a fixed subspace `W` depends only
on `Module.finrank K W`.  (This is `GLₘ(K)`-transitivity on
equal-rank subspaces.) -/
theorem contained_submodule_card_uniform (W₁ W₂ : Submodule K V) (k' : ℕ)
    (h : Module.finrank K W₁ = Module.finrank K W₂) :
    Nat.card (containedSubspaces W₁ k') = Nat.card (containedSubspaces W₂ k') := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_eq W₁ W₂ h
  have e := containedSubspacesEquivOfLinearEquiv φ W₁ k'
  rw [hφ] at e
  exact Nat.card_congr e

end Grassmannian

/-! ## Base-change injectivity over `K`

The base change `baseChangeSpan : Submodule K (Fin m → K) → Submodule F (Fin m → F)`
is injective: a `K`-submodule is recovered from its `F`-span as the set of
subfield vectors landing in that span (`K`-rationality / faithful flatness).  We
prove this via dimension: base change preserves `finrank`
(`finrank_baseChangeSpan`), so `embed u ∈ baseChangeSpan V` forces `u ∈ V`.
-/

section BaseChange

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Base change is monotone in the `K`-submodule. -/
theorem baseChangeSpan_mono {m : ℕ} {V W : Submodule K (Fin m → K)} (h : V ≤ W) :
    baseChangeSpan (F := F) V ≤ baseChangeSpan (F := F) W := by
  rw [baseChangeSpan, baseChangeSpan, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  exact embeddedSubfieldVector_mem_baseChangeSpan (h hu)

/-- Base change distributes over the join: the base change of `V ⊔ W` is the
join of the base changes.  (Both sides are the `F`-span of the embedded union of
generators.) -/
theorem baseChangeSpan_sup {m : ℕ} (V W : Submodule K (Fin m → K)) :
    baseChangeSpan (F := F) (V ⊔ W) =
      baseChangeSpan (F := F) V ⊔ baseChangeSpan (F := F) W := by
  apply le_antisymm
  · rw [baseChangeSpan, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    rw [SetLike.mem_coe, embeddedSubfieldVector_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (embeddedSubfieldVector_mem_baseChangeSpan hv))
      (Submodule.mem_sup_right (embeddedSubfieldVector_mem_baseChangeSpan hw))
  · refine sup_le ?_ ?_
    · rw [baseChangeSpan, baseChangeSpan, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_left hu)
    · rw [baseChangeSpan, baseChangeSpan, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      exact embeddedSubfieldVector_mem_baseChangeSpan (Submodule.mem_sup_right hu)

/-- **`K`-rationality recovery.**  A subfield vector lies in the base change of a
`K`-submodule iff it already lies in that submodule.  The nontrivial `→`
direction is faithful flatness, proved here by a dimension count: adjoining `u`
to `V` does not increase the `F`-dimension of the base change, hence does not
increase the `K`-dimension of `V`. -/
theorem embeddedSubfieldVector_mem_baseChangeSpan_iff {m : ℕ}
    (V : Submodule K (Fin m → K)) (u : Fin m → K) :
    embeddedSubfieldVector (K := K) (F := F) u ∈ baseChangeSpan (F := F) V ↔ u ∈ V := by
  constructor
  · intro hmem
    -- `V ⊔ span{u}` has the same base change as `V`, hence the same `K`-finrank.
    have hsup : baseChangeSpan (F := F) (V ⊔ Submodule.span K {u}) = baseChangeSpan (F := F) V := by
      rw [baseChangeSpan_sup]
      apply le_antisymm
      · refine sup_le le_rfl ?_
        rw [baseChangeSpan, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        rw [SetLike.mem_coe, embeddedSubfieldVector_smul]
        exact Submodule.smul_mem _ _ hmem
      · exact le_sup_left
    have hfr : Module.finrank K ((V ⊔ Submodule.span K {u} : Submodule K (Fin m → K)))
        = Module.finrank K V := by
      have h1 := finrank_baseChangeSpan (F := F) (V ⊔ Submodule.span K {u})
      have h2 := finrank_baseChangeSpan (F := F) V
      rw [hsup] at h1
      omega
    have hle : V ≤ V ⊔ Submodule.span K {u} := le_sup_left
    have heq : V ⊔ Submodule.span K {u} = V :=
      (Submodule.eq_of_le_of_finrank_eq hle hfr.symm).symm
    have : u ∈ V ⊔ Submodule.span K {u} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    rwa [heq] at this
  · intro hu
    exact embeddedSubfieldVector_mem_baseChangeSpan hu

/-- **Base-change injectivity.**  Two `K`-submodules with equal base change are
equal.  (Each submodule is the preimage of its base change under the embedding.) -/
theorem baseChangeSpan_injective {m : ℕ} {V W : Submodule K (Fin m → K)}
    (h : baseChangeSpan (F := F) V = baseChangeSpan (F := F) W) : V = W := by
  apply le_antisymm
  · intro u hu
    rw [← embeddedSubfieldVector_mem_baseChangeSpan_iff (F := F), ← h,
      embeddedSubfieldVector_mem_baseChangeSpan_iff]
    exact hu
  · intro u hu
    rw [← embeddedSubfieldVector_mem_baseChangeSpan_iff (F := F), h,
      embeddedSubfieldVector_mem_baseChangeSpan_iff]
    exact hu

end BaseChange

/-! ## Super-flat ↔ containing-`K`-subspace correspondence

We now specialize to `V = Fin m → K` and the represented subfield flats.  The
direction submodule `directionSubmodule s'` of a super-flat `s' ⊇ s` is a
`k'`-dimensional `K`-subspace of `Fin m → K` containing the `k`-dimensional
`directionSubmodule s`.  This identifies the super-flats of `s` with the
Grassmannian of `directionSubmodule s`, whose cardinality is uniform by the
Grassmannian uniformity above.
-/

namespace SubfieldAffineFlat

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {k k' m : ℕ}

/-- If a represented flat's carrier is contained in another's, then the
`K`-linear direction submodule of the smaller is contained in that of the
larger.  Each direction `s.direction i` embeds into a direction
of `s'`, and by base-change closure that embedded vector has `s'`-subfield
coordinates, i.e. `s.direction i ∈ directionSubmodule s'`. -/
theorem directionSubmodule_mono
    (s : SubfieldAffineFlat K F k m) (s' : SubfieldAffineFlat K F k' m)
    (hsub : s.carrier ⊆ s'.carrier) :
    s.directionSubmodule ≤ s'.directionSubmodule := by
  rw [directionSubmodule, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  -- `s.direction i ∈ directionSubmodule s'` iff its embedding is a subfield
  -- direction of `s'`; the embedding lies in `s'.directionCarrier` by carrier
  -- containment, and base-change closure converts membership.
  rw [SetLike.mem_coe, s'.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier]
  rw [← s'.embeddedSubfieldVector_mem_directionCarrier_iff]
  exact embeddedSubfieldVector_direction_mem_ambient_directionCarrier s' s hsub i

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- The forward map of the Prop 4.4 correspondence: a `k'`-flat `s'`
containing `s` is sent to its `K`-linear direction submodule, which is a
`k'`-dimensional `K`-subspace containing `directionSubmodule s`. -/
def superToContaining (s : SubfieldAffineFlat K F k m) :
    {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier} →
      containingSubspaces s.directionSubmodule k' :=
  fun s' => ⟨s'.1.directionSubmodule,
    directionSubmodule_mono s s'.1 s'.2, s'.1.directionSubmodule_finrank⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The carrier of a flat is the translate of its `F`-direction submodule by any
of its points (not just the base point). -/
theorem carrier_eq_point_add_directionFSubmodule
    (s' : SubfieldAffineFlat K F k' m) {z : Fin m → F} (hz : z ∈ s'.carrier) :
    s'.carrier = (fun v => z + v) '' (s'.directionFSubmodule : Set (Fin m → F)) := by
  ext x
  simp only [Set.mem_image]
  constructor
  · intro hx
    refine ⟨x - z, ?_, by ring⟩
    rw [← directionCarrier_eq_coe_directionFSubmodule]
    exact s'.sub_mem_directionCarrier_of_mem_carrier hx hz
  · rintro ⟨v, hv, rfl⟩
    rw [← directionCarrier_eq_coe_directionFSubmodule] at hv
    exact s'.add_directionCarrier_mem_carrier hz hv

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The `F`-direction submodule of a flat is the base change of its `K`-direction
submodule.  (This is `directionFSubmodule_eq_span_image_directionSubmodule`
restated through `baseChangeSpan`.) -/
theorem directionFSubmodule_eq_baseChangeSpan_directionSubmodule
    (s' : SubfieldAffineFlat K F k' m) :
    s'.directionFSubmodule = baseChangeSpan (F := F) s'.directionSubmodule := by
  rw [directionFSubmodule_eq_span_image_directionSubmodule, baseChangeSpan]

/-- The canonical carrier attached to a containing `K`-subspace `Y'` (through the
fixed base point `s.base`): the translate of the base change of `Y'`. -/
def canonicalCarrier (s : SubfieldAffineFlat K F k m) (Y' : Submodule K (Fin m → K)) :
    Set (Fin m → F) :=
  (fun v => s.base + v) '' (baseChangeSpan (F := F) Y' : Set (Fin m → F))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A super-flat `s'` of `s` has carrier equal to the canonical carrier attached
to its own direction submodule (through the common base point `s.base`). -/
theorem super_carrier_eq_canonicalCarrier
    (s : SubfieldAffineFlat K F k m) (s' : SubfieldAffineFlat K F k' m)
    (hsub : s.carrier ⊆ s'.carrier) :
    s'.carrier = canonicalCarrier s s'.directionSubmodule := by
  have hz : s.base ∈ s'.carrier := hsub s.base_mem_carrier
  rw [carrier_eq_point_add_directionFSubmodule s' hz,
    directionFSubmodule_eq_baseChangeSpan_directionSubmodule]
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The canonical carrier attached to a `K`-subspace `Y' ⊇ directionSubmodule s`
contains `s.carrier`. -/
theorem subset_canonicalCarrier_of_le
    (s : SubfieldAffineFlat K F k m) {Y' : Submodule K (Fin m → K)}
    (hY' : s.directionSubmodule ≤ Y') :
    s.carrier ⊆ canonicalCarrier s Y' := by
  have hbase : s.directionFSubmodule = baseChangeSpan (F := F) s.directionSubmodule :=
    directionFSubmodule_eq_baseChangeSpan_directionSubmodule s
  rw [carrier_eq_base_add_directionFSubmodule s, hbase]
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  rw [SetLike.mem_coe] at hv ⊢
  exact baseChangeSpan_mono (F := F) hY' hv

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A flat whose carrier is a canonical carrier of `Y'` has direction submodule
exactly `Y'` (base-change injectivity recovery). -/
theorem directionSubmodule_eq_of_carrier_eq_canonicalCarrier
    (s : SubfieldAffineFlat K F k m) (s' : SubfieldAffineFlat K F k' m)
    {Y' : Submodule K (Fin m → K)} (hcar : s'.carrier = canonicalCarrier s Y') :
    s'.directionSubmodule = Y' := by
  -- The carrier determines the `F`-direction submodule, which is the base change
  -- of both `directionSubmodule s'` and `Y'`; injectivity descends to equality.
  have hz : s.base ∈ s'.carrier := by
    rw [hcar]; exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hdirF : s'.directionFSubmodule = baseChangeSpan (F := F) Y' := by
    have hcar' := carrier_eq_point_add_directionFSubmodule s' hz
    rw [hcar] at hcar'
    -- `canonicalCarrier s Y' = (s.base + ·) '' baseChangeSpan Y'`, and also
    -- `= (s.base + ·) '' directionFSubmodule s'`; cancel the injective translate.
    have hinj : Function.Injective (fun v : Fin m → F => s.base + v) := by
      intro a b hab; simpa using hab
    have := Set.image_injective.mpr hinj hcar'.symm
    apply le_antisymm <;> intro x hx
    · have : x ∈ (baseChangeSpan (F := F) Y' : Set (Fin m → F)) := by
        rw [← this]; exact hx
      exact this
    · have : x ∈ (s'.directionFSubmodule : Set (Fin m → F)) := by
        rw [this]; exact hx
      exact this
  have hbase : s'.directionFSubmodule = baseChangeSpan (F := F) s'.directionSubmodule :=
    directionFSubmodule_eq_baseChangeSpan_directionSubmodule s'
  exact baseChangeSpan_injective (by rw [← hbase, hdirF])

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- **Realization.**  Every `k'`-dimensional `K`-subspace `Y'` is the direction
submodule of a represented `k'`-flat based at `s.base`, whose carrier is exactly
`canonicalCarrier s Y'`.  (Take a `K`-basis of `Y'` as the direction frame.) -/
theorem exists_flat_carrier_eq_canonicalCarrier
    (s : SubfieldAffineFlat K F k m) {Y' : Submodule K (Fin m → K)}
    (hY' : Module.finrank K Y' = k') :
    ∃ t : SubfieldAffineFlat K F k' m, t.carrier = canonicalCarrier s Y' := by
  classical
  -- A `K`-basis of `Y'`, presented as `k'` ambient vectors.
  let bY : Module.Basis (Fin k') K Y' := hY' ▸ Module.finBasis K Y'
  let b : Fin k' → Fin m → K := fun i => (bY i : Fin m → K)
  have hb_indep : LinearIndependent K b :=
    (bY.linearIndependent).map' Y'.subtype (by simp [Submodule.ker_subtype])
  have hb_span : Submodule.span K (Set.range b) = Y' := by
    have hstep : Submodule.span K (Set.range b) =
        Submodule.map Y'.subtype (Submodule.span K (Set.range bY)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, b]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨bY i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [hstep, bY.span_eq, Submodule.map_subtype_top]
  refine ⟨SubfieldAffineFlat.ofKIndependent s.base b hb_indep, ?_⟩
  rw [carrier_eq_base_add_directionFSubmodule, canonicalCarrier]
  congr 1
  -- the `F`-direction submodule of the realized flat is `baseChangeSpan Y'`
  have hdir : (SubfieldAffineFlat.ofKIndependent (K := K) (F := F) s.base b hb_indep).directionFSubmodule
      = baseChangeSpan (F := F) Y' := by
    rw [directionFSubmodule, baseChangeSpan]
    exact span_image_embedded_basis_eq_span_image b hb_span
  rw [hdir]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- **Realization at an arbitrary base point.**  Every `k'`-dimensional
`K`-subspace `Y'` is the direction submodule of a represented `k'`-flat based at
*any* chosen point `z`, whose carrier is the translate `z + baseChangeSpan Y'`.
(Take a `K`-basis of `Y'` as the direction frame.) -/
theorem exists_flat_base_directionSubmodule_eq
    (z : Fin m → F) {Y' : Submodule K (Fin m → K)}
    (hY' : Module.finrank K Y' = k') :
    ∃ t : SubfieldAffineFlat K F k' m,
      t.directionSubmodule = Y' ∧
        t.carrier = (fun v => z + v) '' (baseChangeSpan (F := F) Y' : Set (Fin m → F)) := by
  classical
  -- A `K`-basis of `Y'`, presented as `k'` ambient vectors.
  let bY : Module.Basis (Fin k') K Y' := hY' ▸ Module.finBasis K Y'
  let b : Fin k' → Fin m → K := fun i => (bY i : Fin m → K)
  have hb_indep : LinearIndependent K b :=
    (bY.linearIndependent).map' Y'.subtype (by simp [Submodule.ker_subtype])
  have hb_span : Submodule.span K (Set.range b) = Y' := by
    have hstep : Submodule.span K (Set.range b) =
        Submodule.map Y'.subtype (Submodule.span K (Set.range bY)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, b]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨bY i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [hstep, bY.span_eq, Submodule.map_subtype_top]
  refine ⟨SubfieldAffineFlat.ofKIndependent z b hb_indep, ?_, ?_⟩
  · -- the `K`-direction submodule is `span (range b) = Y'`
    show Submodule.span K (Set.range b) = Y'
    exact hb_span
  · rw [carrier_eq_base_add_directionFSubmodule]
    have hdir : (SubfieldAffineFlat.ofKIndependent (K := K) (F := F) z b hb_indep).directionFSubmodule
        = baseChangeSpan (F := F) Y' := by
      rw [directionFSubmodule, baseChangeSpan]
      exact span_image_embedded_basis_eq_span_image b hb_span
    rw [hdir]
    rfl

/-- **Fiber bijection.**  For a `K`-subspace `Y' ⊇ directionSubmodule s` realized
by a flat `t` (`t.carrier = canonicalCarrier s Y'`), the fiber of the
super-flat-to-direction map over `Y'` is in bijection with the frame
representations of `t`.  (Uses the carrier ↔ canonical-carrier
correspondence and base-change injectivity recovery.) -/
def superFiberEquivFrames (s : SubfieldAffineFlat K F k m)
    {Y' : Submodule K (Fin m → K)} (hle : s.directionSubmodule ≤ Y')
    (t : SubfieldAffineFlat K F k' m) (ht : t.carrier = canonicalCarrier s Y') :
    {s' : {s'' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s''.carrier} //
        s'.1.directionSubmodule = Y'} ≃
      {r : SubfieldAffineFlat K F k' m // r.carrier = t.carrier} where
  toFun s' := ⟨s'.1.1, by
    have h1 : s'.1.1.carrier = canonicalCarrier s s'.1.1.directionSubmodule :=
      super_carrier_eq_canonicalCarrier s s'.1.1 s'.1.2
    rw [h1, s'.2, ht]⟩
  invFun r :=
    ⟨⟨r.1, by
        rw [r.2, ht]
        exact subset_canonicalCarrier_of_le s hle⟩,
      directionSubmodule_eq_of_carrier_eq_canonicalCarrier s r.1 (by rw [r.2, ht])⟩
  left_inv s' := by
    apply Subtype.ext; apply Subtype.ext; rfl
  right_inv r := by
    apply Subtype.ext; rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Per-flat fibration count.**  For a fixed flat `s`, the number of `k'`-flats
containing `s` equals `M` times the Grassmannian count of `directionSubmodule s`,
where `M = T(k')` is the uniform frame multiplicity.  (By fibering
`superToContaining` over the containing `K`-subspaces.) -/
theorem superflat_card_eq_of_frameMultiplicity {M : ℕ}
    (hM : ∀ t : SubfieldAffineFlat K F k' m,
      @Fintype.card {r : SubfieldAffineFlat K F k' m // r.carrier = t.carrier}
        (frameRepresentationsFintype t) = M)
    (s : SubfieldAffineFlat K F k m) :
    @Fintype.card {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier}
        (superflatsFintype s) =
      M * Nat.card (containingSubspaces s.directionSubmodule k') := by
  classical
  let := superflatsFintype (K := K) (F := F) (k := k) (k' := k') (m := m) s
  -- Fibration of `superflats s` over `Submodule K (Fin m → K)` via the direction map.
  set φ : {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier} →
      Submodule K (Fin m → K) := fun s' => s'.1.directionSubmodule with hφ
  set E : Submodule K (Fin m → K) → Prop :=
    fun Y => s.directionSubmodule ≤ Y ∧ Module.finrank K Y = k' with hE
  -- Every super-flat lands in the containing-subspaces locus, so the preimage of
  -- the full event is the whole super-flat space.
  have hall : ∀ s' : {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier}, E (φ s') := by
    intro s'
    exact ⟨directionSubmodule_mono s s'.1 s'.2, s'.1.directionSubmodule_finrank⟩
  have hcong :
      @Fintype.card {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier} _ =
        Fintype.card {s' : {s'' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s''.carrier} // E (φ s')} :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv hall)).symm
  rw [hcong, card_preimageSubtype_eq_sum_fiber_cards φ E]
  -- Each fiber over a containing subspace `Y'` has card `M`.
  have hfib : ∀ Y : {Y : Submodule K (Fin m → K) // E Y},
      Fintype.card {s' : {s'' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s''.carrier} //
        φ s' = Y.1} = M := by
    intro Y
    obtain ⟨t, ht⟩ := exists_flat_carrier_eq_canonicalCarrier (k' := k') s Y.2.2
    let := frameRepresentationsFintype (K := K) (F := F) (k := k') (m := m) t
    rw [Fintype.card_congr
      (superFiberEquivFrames s (Y' := Y.1) Y.2.1 t ht)]
    exact hM t
  rw [Finset.sum_congr rfl (fun Y _ => hfib Y)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- `{Y // E Y}` is `containingSubspaces s.directionSubmodule k'`.
  rw [mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card]

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.4 super-flat ↔ Grassmannian count.**

There is `M` such that, for every `k`-flat `s`, the number of `k'`-flats containing `s` equals
`M` times the number of `k'`-dimensional `K`-subspaces containing `directionSubmodule s`.
Here `M` is the frame multiplicity `T(k')` of Proposition 4.1, the same for all `s`.

A containing flat is `s' = z + embed(Y')` for the common base point `z = s.base` and a
`k'`-dimensional `K`-subspace `Y' ⊇ directionSubmodule s`, and each carrier is
represented by `T(k')` frames.  The map `s' ↦ directionSubmodule s'` is `superToContaining`;
its fibers are counted by `superflat_card_eq_of_frameMultiplicity`.
-/
theorem superflat_card_eq_mul_grassmannian (k k' m : ℕ) (hk : k ≤ k') (hk' : k' ≤ m) :
    ∃ M : ℕ, ∀ s : SubfieldAffineFlat K F k m,
      @Fintype.card {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier}
          (superflatsFintype s) =
        M * Nat.card (containingSubspaces s.directionSubmodule k') := by
  have _ : k ≤ k' := hk
  have _ : k' ≤ m := hk'
  obtain ⟨M, hM⟩ := exists_frameMultiplicity_const (K := K) (F := F) k' m
  exact ⟨M, fun s => superflat_card_eq_of_frameMultiplicity (fun t => hM t) s⟩

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.4 (uniformity upwards).**  For `k ≤ k' ≤ m` there is a
constant `T` such that every flat `s ∈ S^m_k` is contained in exactly `T` flats
of dimension `k'`.

The constant is `M * G`, where `M` is the uniform frame multiplicity from
`superflat_card_eq_mul_grassmannian` and `G` is the Grassmannian count of any
`k`-dimensional `K`-subspace; the value is independent of `s` because every
`directionSubmodule s` has `K`-dimension exactly `k`
(`directionSubmodule_finrank`), so the Grassmannian counts all agree by
`containing_submodule_card_uniform`.
-/
theorem exists_superflatCount_const (k k' m : ℕ) (hk : k ≤ k') (hk' : k' ≤ m) :
    ∃ T : ℕ, ∀ s : SubfieldAffineFlat K F k m,
      @Fintype.card {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier}
        (superflatsFintype s) = T := by
  classical
  obtain ⟨M, hM⟩ := superflat_card_eq_mul_grassmannian (K := K) (F := F) k k' m hk hk'
  -- A reference `k`-dimensional `K`-subspace: the standard coordinate `k`-flat.
  let hkm : k ≤ m := le_trans hk hk'
  let sref : SubfieldAffineFlat K F k m :=
    ⟨0, fun i : Fin k => Pi.single (Fin.castLE hkm i) (1 : K), by
      have hli :=
        (linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) m).comp
          (fun i : Fin k => Fin.castLE hkm i)
          (fun a b hab => Fin.castLE_injective hkm hab)
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      exact hli g (by simpa [Function.comp_apply] using hg)⟩
  refine ⟨M * Nat.card (containingSubspaces sref.directionSubmodule k'), fun s => ?_⟩
  rw [hM s]
  congr 1
  -- The Grassmannian count depends only on the dimension `k` of the base
  -- submodule, which is the same (`k`) for `s` and `sref`.
  exact containing_submodule_card_uniform s.directionSubmodule sref.directionSubmodule k'
    (by rw [s.directionSubmodule_finrank, sref.directionSubmodule_finrank])

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
