import PCP.MRLowDegree.Section4.SuperFlatCount
import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import PCP.MRLowDegree.Section8.Carrier.Vertex

/-!
# Lemma 8.1 transverse ordered-pair fibration

This file proves the finite-geometry count behind Lemma 8.1 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*, in the form the paper's proof uses.

Lemma 8.1 uses the sets

`S_a = {(s₁, s₂) | s₁, s₂ ∈ S^k_{k-1}, s₁ ∩ s₂ = a}`

for a codimension-two affine subspace `a ∈ S^k_{k-2}`.  The probability/Fubini part is proved
in `PCP.MRLowDegree.Section8.FiniteGeometrySteps`: if the fibers `S_a` all have one positive
cardinality, the flat marginal is uniform.  This file proves that constant count,
`plowDimLemma81Sa_constantCount_exists`, from a count of the hyperplane carriers containing `a`
and the count of ordered distinct pairs.  The finite Grassmannian ingredients are the
projective-line lower bound (at least two hyperplanes contain `a`), which gives positivity, and
the affine transverse-intersection identity, which shows that two distinct hyperplanes
containing `a` meet exactly in `a`.  The file also proves `flat_uniform`, the uniform flat
marginal of the incidence `(a, (s₁, s₂) ∈ S_a)`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k : ℕ}

namespace SubfieldAffineFlat

variable {k' m : ℕ}

/--
Carrier-level `k'`-flats containing a represented flat `s`.

This is the quotient version of `superflatsFintype`: it counts affine subspaces (carriers), not
the represented frames for those carriers.  It is used in the `S_a` count of Lemma 8.1.
-/
abbrev carrierSuperflats (s : SubfieldAffineFlat K F k m) (k' : ℕ) :=
  {S : Set (Fin m → F) //
    ∃ t : SubfieldAffineFlat K F k' m, t.carrier = S ∧ s.carrier ⊆ S}

namespace carrierSuperflats

instance instFintype (s : SubfieldAffineFlat K F k m) :
    Fintype (carrierSuperflats (K := K) (F := F) s k') := by
  classical
  infer_instance

instance instDecidableEq (s : SubfieldAffineFlat K F k m) :
    DecidableEq (carrierSuperflats (K := K) (F := F) s k') := by
  classical
  infer_instance

end carrierSuperflats

/-- Map a carrier super-flat to its underlying containing `K`-direction subspace. -/
noncomputable def carrierSuperflatsToContainingSubspace
    (s : SubfieldAffineFlat K F k m)
    (S : carrierSuperflats (K := K) (F := F) s k') :
    containingSubspaces s.directionSubmodule k' := by
  classical
  let t : SubfieldAffineFlat K F k' m := Classical.choose S.2
  have hspec : t.carrier = S.1 ∧ s.carrier ⊆ S.1 :=
    Classical.choose_spec S.2
  have hsub : s.carrier ⊆ t.carrier := by
    rw [hspec.1]
    exact hspec.2
  exact ⟨t.directionSubmodule, directionSubmodule_mono s t hsub,
    t.directionSubmodule_finrank⟩

/-- Realize a containing `K`-direction subspace as the corresponding carrier. -/
noncomputable def carrierSuperflatsOfContainingSubspace
    (s : SubfieldAffineFlat K F k m)
    (Y : containingSubspaces s.directionSubmodule k') :
    carrierSuperflats (K := K) (F := F) s k' := by
  classical
  let hrealize :
      ∃ t : SubfieldAffineFlat K F k' m,
        t.carrier = canonicalCarrier s Y.1 ∧
          s.carrier ⊆ canonicalCarrier s Y.1 := by
    let t : SubfieldAffineFlat K F k' m :=
      Classical.choose (exists_flat_carrier_eq_canonicalCarrier (k' := k') s Y.2.2)
    have ht :
        t.carrier = canonicalCarrier s Y.1 :=
      Classical.choose_spec (exists_flat_carrier_eq_canonicalCarrier (k' := k') s Y.2.2)
    exact ⟨t, ht, subset_canonicalCarrier_of_le s Y.2.1⟩
  exact ⟨canonicalCarrier s Y.1, hrealize⟩

/--
Carrier super-flats over `s` are equivalent to the `K`-Grassmannian of
`k'`-dimensional direction submodules containing `s.directionSubmodule`.

This is the carrier-level version of Proposition 4.4.  The proof uses the
Proposition 4.5/base-change results in `PCP.MRLowDegree.Section4.SuperFlatCount`;
no frame multiplicity remains in the statement.
-/
noncomputable def carrierSuperflatsEquivContainingSubspaces
    (s : SubfieldAffineFlat K F k m) :
    carrierSuperflats (K := K) (F := F) s k' ≃
      containingSubspaces s.directionSubmodule k' where
  toFun := carrierSuperflatsToContainingSubspace (K := K) (F := F) (k' := k') s
  invFun := carrierSuperflatsOfContainingSubspace (K := K) (F := F) (k' := k') s
  left_inv S := by
    classical
    apply Subtype.ext
    let t : SubfieldAffineFlat K F k' m := Classical.choose S.2
    have hspec : t.carrier = S.1 ∧ s.carrier ⊆ S.1 :=
      Classical.choose_spec S.2
    have hsub : s.carrier ⊆ t.carrier := by
      rw [hspec.1]
      exact hspec.2
    have hcarrier : t.carrier = canonicalCarrier s t.directionSubmodule :=
      super_carrier_eq_canonicalCarrier s t hsub
    change canonicalCarrier s t.directionSubmodule = S.1
    rw [← hcarrier, hspec.1]
  right_inv Y := by
    classical
    apply Subtype.ext
    unfold carrierSuperflatsToContainingSubspace carrierSuperflatsOfContainingSubspace
    dsimp
    let hrealize :
        ∃ t : SubfieldAffineFlat K F k' m,
          t.carrier = canonicalCarrier s Y.1 ∧
            s.carrier ⊆ canonicalCarrier s Y.1 := by
      let t : SubfieldAffineFlat K F k' m :=
        Classical.choose (exists_flat_carrier_eq_canonicalCarrier (k' := k') s Y.2.2)
      have ht :
          t.carrier = canonicalCarrier s Y.1 :=
        Classical.choose_spec (exists_flat_carrier_eq_canonicalCarrier (k' := k') s Y.2.2)
      exact ⟨t, ht, subset_canonicalCarrier_of_le s Y.2.1⟩
    let t : SubfieldAffineFlat K F k' m := Classical.choose hrealize
    have ht : t.carrier = canonicalCarrier s Y.1 := (Classical.choose_spec hrealize).1
    change t.directionSubmodule = Y.1
    exact directionSubmodule_eq_of_carrier_eq_canonicalCarrier (K := K) (F := F) s t ht

/-- Carrier-superflat count equals the corresponding `K`-Grassmannian count. -/
theorem carrierSuperflats_card_eq_natCard_containingSubspaces
    (s : SubfieldAffineFlat K F k m) :
    Fintype.card (carrierSuperflats (K := K) (F := F) s k') =
      Nat.card (containingSubspaces s.directionSubmodule k') := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    (carrierSuperflatsEquivContainingSubspaces (K := K) (F := F) (k' := k') s)

/-- Carrier-superflat counts depend only on the `K`-dimension of the base flat. -/
theorem carrierSuperflats_card_uniform_of_direction_finrank_eq
    (s t : SubfieldAffineFlat K F k m)
    (hfin : Module.finrank K s.directionSubmodule = Module.finrank K t.directionSubmodule) :
    Fintype.card (carrierSuperflats (K := K) (F := F) s k') =
      Fintype.card (carrierSuperflats (K := K) (F := F) t k') := by
  classical
  rw [carrierSuperflats_card_eq_natCard_containingSubspaces,
    carrierSuperflats_card_eq_natCard_containingSubspaces]
  exact containing_submodule_card_uniform s.directionSubmodule t.directionSubmodule k' hfin

omit [Fintype K] [Fintype F] in
/--
If the quotient image of `x` modulo `W` is nonzero, then the new line `Kx`
meets `W` trivially.
-/
theorem inf_span_singleton_eq_bot_of_mkQ_ne_zero
    {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {x : V} (hx : W.mkQ x ≠ 0) :
    W ⊓ K ∙ x = ⊥ := by
  apply le_antisymm
  · intro y hy
    rw [Submodule.mem_bot]
    rcases (Submodule.mem_span_singleton.mp hy.2) with ⟨c, hc⟩
    by_cases hc0 : c = 0
    · rw [← hc, hc0, zero_smul]
    · exfalso
      have hxW : x ∈ W := by
        have hscale : c⁻¹ • y ∈ W := W.smul_mem c⁻¹ hy.1
        have hscale_eq : c⁻¹ • y = x := by
          rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        simpa [hscale_eq] using hscale
      exact hx (by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hxW)
  · exact bot_le

omit [Fintype K] [Fintype F] in
/--
Adjoining one quotient-nonzero vector to `W` raises the dimension by one.
-/
theorem finrank_sup_span_singleton_of_mkQ_ne_zero
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) {x : V} (hx : W.mkQ x ≠ 0) :
    Module.finrank K ↥(W ⊔ K ∙ x) = Module.finrank K W + 1 := by
  have hx_ne : x ≠ 0 := by
    intro hx0
    exact hx (by simp [hx0])
  have hinf : W ⊓ K ∙ x = ⊥ :=
    inf_span_singleton_eq_bot_of_mkQ_ne_zero (K := K) W hx
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ x)
  rw [hinf, finrank_bot, finrank_span_singleton hx_ne, add_zero] at hsum
  exact hsum

omit [Fintype K] [Fintype F] in
/--
Two represented affine flats with the same `K`-direction submodule and a common
point have the same carrier.

This is the affine translation step used below to turn distinct carrier
hyperplanes into distinct containing `K`-direction subspaces.
-/
theorem carrier_eq_of_directionSubmodule_eq_of_common_point
    {k₁ k₂ m : ℕ} (s : SubfieldAffineFlat K F k₁ m)
    (t : SubfieldAffineFlat K F k₂ m)
    (hdir : s.directionSubmodule = t.directionSubmodule)
    {z : Fin m → F} (hzs : z ∈ s.carrier) (hzt : z ∈ t.carrier) :
    s.carrier = t.carrier := by
  rw [carrier_eq_point_add_directionFSubmodule s hzs,
    carrier_eq_point_add_directionFSubmodule t hzt,
    directionFSubmodule_eq_baseChangeSpan_directionSubmodule s,
    directionFSubmodule_eq_baseChangeSpan_directionSubmodule t,
    hdir]

/--
Projective-line nondegeneracy for the codimension-two Grassmannian:
a `(k-1)`-dimensional `K`-subspace of `K^(k+1)` is contained in at least two
distinct `k`-dimensional `K`-subspaces.

This is the finite projective-line lower bound used to make the ordered-pair
count positive.  The proof uses the quotient `(K^(k+1))/W`, whose dimension is
two, and lifts two basis directions to two distinct one-dimensional extensions
of `W`.
-/
theorem containingSubspaces_codimTwo_hyperplane_card_two_le
    (hk : 1 ≤ k) (W : Submodule K (Fin (k + 1) → K))
    (hW : Module.finrank K W = k - 1) :
    2 ≤ Nat.card (containingSubspaces W k) := by
  classical
  have hquot₀ : Module.finrank K ((Fin (k + 1) → K) ⧸ W) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    have hamb : Module.finrank K (Fin (k + 1) → K) = k + 1 := by
      exact Module.finrank_fin_fun (R := K)
    rw [hW, hamb] at hsum
    omega
  let V := Fin (k + 1) → K
  have hquot : Module.finrank K (V ⧸ W) = 2 := by
    simpa [V] using hquot₀
  let b : Module.Basis (Fin 2) K (V ⧸ W) :=
    Module.finBasisOfFinrankEq K (V ⧸ W) hquot
  obtain ⟨x₀, hx₀⟩ := W.mkQ_surjective (b 0)
  obtain ⟨x₁, hx₁⟩ := W.mkQ_surjective (b 1)
  have hx₀_ne : W.mkQ x₀ ≠ 0 := by
    rw [hx₀]
    exact b.ne_zero 0
  have hx₁_ne : W.mkQ x₁ ≠ 0 := by
    rw [hx₁]
    exact b.ne_zero 1
  have hfin₀ : Module.finrank K ↥(W ⊔ K ∙ x₀) = k := by
    have hsup :=
      finrank_sup_span_singleton_of_mkQ_ne_zero (K := K) (V := V) W hx₀_ne
    calc
      Module.finrank K ↥(W ⊔ K ∙ x₀) = Module.finrank K W + 1 := hsup
      _ = k := by
        rw [hW]
        omega
  have hfin₁ : Module.finrank K ↥(W ⊔ K ∙ x₁) = k := by
    have hsup :=
      finrank_sup_span_singleton_of_mkQ_ne_zero (K := K) (V := V) W hx₁_ne
    calc
      Module.finrank K ↥(W ⊔ K ∙ x₁) = Module.finrank K W + 1 := hsup
      _ = k := by
        rw [hW]
        omega
  let Y₀ : containingSubspaces W k := ⟨W ⊔ K ∙ x₀, le_sup_left, hfin₀⟩
  let Y₁ : containingSubspaces W k := ⟨W ⊔ K ∙ x₁, le_sup_left, hfin₁⟩
  have hY_ne : Y₀ ≠ Y₁ := by
    intro hY
    have hsup_eq : W ⊔ K ∙ x₀ = W ⊔ K ∙ x₁ := congrArg Subtype.val hY
    have hx₀_mem : x₀ ∈ W ⊔ K ∙ x₁ := by
      rw [← hsup_eq]
      exact (le_sup_right : K ∙ x₀ ≤ W ⊔ K ∙ x₀)
        (Submodule.mem_span_singleton_self x₀)
    rw [Submodule.mem_sup] at hx₀_mem
    rcases hx₀_mem with ⟨w, hw, y, hy, rfl⟩
    rcases (Submodule.mem_span_singleton.mp hy) with ⟨c, hc⟩
    have hmk_w : W.mkQ w = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hw
    have hquot_dep : b 0 = c • b 1 := by
      calc
        b 0 = W.mkQ (w + y) := by rw [hx₀]
        _ = W.mkQ w + W.mkQ y := by rw [map_add]
        _ = 0 + W.mkQ y := by rw [hmk_w]
        _ = W.mkQ y := by rw [zero_add]
        _ = W.mkQ (c • x₁) := by rw [hc]
        _ = c • W.mkQ x₁ := by rw [map_smul]
        _ = c • b 1 := by rw [hx₁]
    exact (linearIndependent_fin2.mp b.linearIndependent).2 c hquot_dep.symm
  let f : Fin 2 → containingSubspaces W k := ![Y₀, Y₁]
  rw [Nat.card_eq_fintype_card]
  calc
    2 = Fintype.card (Fin 2) := by simp
    _ ≤ Fintype.card (containingSubspaces W k) := by
      apply Fintype.card_le_of_injective f
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact False.elim (hY_ne hij)
      · exact False.elim (hY_ne hij.symm)

omit [Fintype K] [Fintype F] in
/--
Two distinct hyperplane directions containing the same codimension-two direction meet exactly
in that codimension-two direction.

This is finite-dimensional linear algebra over `K`; the translation back to affine carriers and
the paper's `S_a` is `plowDimLemma81_inter_eq_of_distinct_superHyperplanes`.
-/
theorem inf_eq_of_distinct_codimTwo_containing_subspaces
    (hk : 1 ≤ k) {W Y1 Y2 : Submodule K (Fin (k + 1) → K)}
    (hW : Module.finrank K W = k - 1)
    (hY1 : Module.finrank K Y1 = k)
    (hY2 : Module.finrank K Y2 = k)
    (hWY1 : W ≤ Y1) (hWY2 : W ≤ Y2) (hne : Y1 ≠ Y2) :
    Y1 ⊓ Y2 = W := by
  classical
  have hW_le_inf : W ≤ Y1 ⊓ Y2 := le_inf hWY1 hWY2
  have hinf_fin_le : Module.finrank K ↥(Y1 ⊓ Y2) ≤ k := by
    have hmono : Module.finrank K ↥(Y1 ⊓ Y2) ≤ Module.finrank K Y1 :=
      Submodule.finrank_mono inf_le_left
    rwa [hY1] at hmono
  have hinf_fin_ne : Module.finrank K ↥(Y1 ⊓ Y2) ≠ k := by
    intro hinf_fin
    have hinf_eq_Y1 : Y1 ⊓ Y2 = Y1 := by
      exact Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hinf_fin, hY1])
    have hY1_le_Y2 : Y1 ≤ Y2 := by
      rw [← hinf_eq_Y1]
      exact inf_le_right
    have hY1_eq_Y2 : Y1 = Y2 := by
      exact Submodule.eq_of_le_of_finrank_eq hY1_le_Y2 (by rw [hY1, hY2])
    exact hne hY1_eq_Y2
  have hinf_fin_lt : Module.finrank K ↥(Y1 ⊓ Y2) < k :=
    lt_of_le_of_ne hinf_fin_le hinf_fin_ne
  have hW_fin_le_inf : k - 1 ≤ Module.finrank K ↥(Y1 ⊓ Y2) := by
    have hmono : Module.finrank K W ≤ Module.finrank K ↥(Y1 ⊓ Y2) :=
      Submodule.finrank_mono hW_le_inf
    rwa [hW] at hmono
  have hinf_fin_eq : Module.finrank K ↥(Y1 ⊓ Y2) = k - 1 := by
    omega
  have hW_eq_inf : W = Y1 ⊓ Y2 := by
    exact Submodule.eq_of_le_of_finrank_eq hW_le_inf (by rw [hW, hinf_fin_eq])
  exact hW_eq_inf.symm

end SubfieldAffineFlat

/-- The standard represented codimension-two flat in the Section 8 ambient space. -/
def plowDimStandardCodimTwoFlat :
    SubfieldAffineFlat K F (k - 1) (k + 1) where
  base := 0
  direction := fun i : Fin (k - 1) =>
    Pi.single (Fin.castLE (by omega : k - 1 ≤ k + 1) i) (1 : K)
  independent := by
    exact linearIndependent_embeddedSubfieldVector_single_one_comp
      (K := K) (F := F)
      (fun i : Fin (k - 1) => Fin.castLE (by omega : k - 1 ≤ k + 1) i)
      (fun a b hab => Fin.castLE_injective (by omega : k - 1 ≤ k + 1) hab)

/--
Carrier-level represented codimension-two flats in the Section 8 ambient space.

This stores the carrier set, not a `SubfieldAffineFlat` frame: the paper's `S^k_{k-2}` counts
affine subspaces, while a single carrier can have many subfield-rational frames, so the count
is proved at the carrier level.
-/
abbrev PlowDimFixedCoreSection8CodimTwoCarrier
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (k : ℕ) :=
  {S : Set (ManifoldAmbient F (k + 1)) //
    ∃ a : SubfieldAffineFlat K F (k - 1) (k + 1), a.carrier = S}

namespace PlowDimFixedCoreSection8CodimTwoCarrier

instance instFintypeCodimTwoCarrier :
    Fintype (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := by
  classical
  infer_instance

instance instDecidableEqCodimTwoCarrier :
    DecidableEq (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := by
  classical
  infer_instance

/-- The carrier vertex associated to a represented codimension-two flat. -/
def ofFlat (a : SubfieldAffineFlat K F (k - 1) (k + 1)) :
    PlowDimFixedCoreSection8CodimTwoCarrier K F k :=
  ⟨a.carrier, ⟨a, rfl⟩⟩

/-- A chosen represented codimension-two flat for a carrier. -/
def representative (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    SubfieldAffineFlat K F (k - 1) (k + 1) :=
  Classical.choose a.2

@[simp]
theorem carrier_representative
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    (representative (K := K) (F := F) (k := k) a).carrier = a.1 :=
  Classical.choose_spec a.2

end PlowDimFixedCoreSection8CodimTwoCarrier

/-- The Section 8 codimension-two carrier type is nonempty. -/
theorem plowDimFixedCoreSection8CodimTwoCarrier_nonempty :
    Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
  ⟨PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat
    (K := K) (F := F) (k := k)
    (plowDimStandardCodimTwoFlat (K := K) (F := F) (k := k))⟩

/-- Hyperplane carriers containing a codimension-two carrier `a`. -/
abbrev plowDimLemma81SuperHyperplaneCarrier
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) : Type _ :=
  {V : PlowDimFixedCoreSection8CarrierVertex K F k // a.1 ⊆ V.1}

namespace plowDimLemma81SuperHyperplaneCarrier

instance instFintype (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
  classical
  infer_instance

instance instDecidableEq (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    DecidableEq (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
  classical
  infer_instance

end plowDimLemma81SuperHyperplaneCarrier

/-- Carrier hyperplanes over `a` are the generic carrier superflats of a representative of `a`. -/
noncomputable def plowDimLemma81SuperHyperplaneCarrierEquivCarrierSuperflats
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ≃
      SubfieldAffineFlat.carrierSuperflats
        (K := K) (F := F)
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a) k where
  toFun V := by
    classical
    let i :=
      PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) V.1
    let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i
    refine ⟨V.1.1, ⟨H, ?_, ?_⟩⟩
    · exact
        PlowDimFixedCoreSection8CarrierVertex.carrier_representative
          (K := K) (F := F) (k := k) V.1
    · rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
        (K := K) (F := F) (k := k) a]
      exact V.2
  invFun S := by
    classical
    let H : SubfieldAffineFlat K F k (k + 1) := Classical.choose S.2
    have hspec : H.carrier = S.1 ∧
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).carrier ⊆ S.1 :=
      Classical.choose_spec S.2
    let i : PlowDimRepresentedHyperplaneIndex K F k :=
      plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) H
    have hdecode :
        plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i = H := by
      unfold i plowDimFixedCoreSection8Hyperplane plowDimRepresentedHyperplaneOfIndex
      simp
    refine
      ⟨PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i,
        ?_⟩
    intro x hx
    have hxrep :
        x ∈
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).carrier := by
      rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
        (K := K) (F := F) (k := k) a]
      exact hx
    change x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i).carrier
    rw [hdecode, hspec.1]
    exact hspec.2 hxrep
  left_inv V := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    let S : SubfieldAffineFlat.carrierSuperflats
        (K := K) (F := F)
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a) k :=
      ⟨V.1.1, by
        let i :=
          PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V.1
        let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i
        refine ⟨H, ?_, ?_⟩
        · exact
            PlowDimFixedCoreSection8CarrierVertex.carrier_representative
              (K := K) (F := F) (k := k) V.1
        · rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
            (K := K) (F := F) (k := k) a]
          exact V.2⟩
    let H : SubfieldAffineFlat K F k (k + 1) := Classical.choose S.2
    have hspec : H.carrier = S.1 ∧
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).carrier ⊆ S.1 :=
      Classical.choose_spec S.2
    let i : PlowDimRepresentedHyperplaneIndex K F k :=
      plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) H
    have hdecode :
        plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i = H := by
      unfold i plowDimFixedCoreSection8Hyperplane plowDimRepresentedHyperplaneOfIndex
      simp
    change (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i).carrier = V.1.1
    rw [hdecode, hspec.1]
  right_inv S := by
    classical
    apply Subtype.ext
    let H : SubfieldAffineFlat K F k (k + 1) := Classical.choose S.2
    have hspec : H.carrier = S.1 ∧
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).carrier ⊆ S.1 :=
      Classical.choose_spec S.2
    let i : PlowDimRepresentedHyperplaneIndex K F k :=
      plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) H
    have hdecode :
        plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i = H := by
      unfold i plowDimFixedCoreSection8Hyperplane plowDimRepresentedHyperplaneOfIndex
      simp
    change (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (k := k) i).carrier = S.1
    rw [hdecode, hspec.1]

/-- Carrier hyperplanes over `a` are counted by the corresponding `K`-Grassmannian. -/
theorem plowDimLemma81SuperHyperplaneCarrier_card_eq_containingSubspaces
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) =
      Nat.card
        (containingSubspaces
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).directionSubmodule k) := by
  classical
  rw [← SubfieldAffineFlat.carrierSuperflats_card_eq_natCard_containingSubspaces
      (K := K) (F := F) (k' := k)
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a)]
  exact Fintype.card_congr
    (plowDimLemma81SuperHyperplaneCarrierEquivCarrierSuperflats
      (K := K) (F := F) (k := k) a)

/-- The number of carrier hyperplanes containing a codimension-two carrier is independent of `a`. -/
theorem plowDimLemma81SuperHyperplaneCarrier_card_uniform
    (a b : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) =
      Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) b) := by
  classical
  rw [plowDimLemma81SuperHyperplaneCarrier_card_eq_containingSubspaces,
    plowDimLemma81SuperHyperplaneCarrier_card_eq_containingSubspaces]
  exact
    containing_submodule_card_uniform
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).directionSubmodule
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) b).directionSubmodule
      k
      (by
        rw [
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).directionSubmodule_finrank,
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) b).directionSubmodule_finrank])

/-- There are at least two carrier hyperplanes over every codimension-two carrier. -/
theorem plowDimLemma81SuperHyperplaneCarrier_two_le
    (hk : 1 ≤ k) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    2 ≤ Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
  classical
  rw [plowDimLemma81SuperHyperplaneCarrier_card_eq_containingSubspaces]
  exact
    SubfieldAffineFlat.containingSubspaces_codimTwo_hyperplane_card_two_le
      (K := K) (k := k) hk
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).directionSubmodule
      (by
        rw [
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).directionSubmodule_finrank])

/-- Ordered distinct pairs in a finite type have cardinality `N * (N - 1)`. -/
theorem orderedDistinctPairs_card (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {p : α × α // p.1 ≠ p.2} =
      Fintype.card α * (Fintype.card α - 1) := by
  classical
  let e : {p : α × α // p.1 ≠ p.2} ≃ Sigma (fun a : α => {b : α // a ≠ b}) := {
    toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
    invFun p := ⟨(p.1, p.2.1), p.2.2⟩
    left_inv p := by
      rfl
    right_inv p := by
      rfl
  }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber :
      ∀ a : α, Fintype.card {b : α // a ≠ b} = Fintype.card α - 1 := by
    intro a
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter fun b : α => a ≠ b) = Finset.univ.erase a := by
      ext b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, Ne.symm hab]
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ a)]
    rfl
  calc
    (∑ a : α, Fintype.card {b : α // a ≠ b}) =
        ∑ _a : α, (Fintype.card α - 1) := by
          exact Finset.sum_congr rfl (fun a _ha => hfiber a)
    _ = Fintype.card α * (Fintype.card α - 1) := by
          rw [Finset.sum_const, Finset.card_univ]
          exact nsmul_eq_mul (Fintype.card α) (Fintype.card α - 1)

/-- Ordered distinct carrier hyperplane pairs over a fixed codimension-two carrier. -/
structure PlowDimLemma81DistinctSuperHyperplanePairs
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) where
  left : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a
  right : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a
  distinct : left ≠ right

namespace PlowDimLemma81DistinctSuperHyperplanePairs

/-- The structure form is equivalent to the generic ordered-distinct-pair subtype. -/
def equivSubtype (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    PlowDimLemma81DistinctSuperHyperplanePairs (K := K) (F := F) (k := k) a ≃
      {p :
        plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
          plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a //
        p.1 ≠ p.2} where
  toFun p := ⟨(p.left, p.right), p.distinct⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p
    rfl

instance instFintype (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype
      (PlowDimLemma81DistinctSuperHyperplanePairs (K := K) (F := F) (k := k) a) := by
  classical
  exact Fintype.ofEquiv
    {p :
      plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
        plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a //
      p.1 ≠ p.2}
    (equivSubtype (K := K) (F := F) (k := k) a).symm

end PlowDimLemma81DistinctSuperHyperplanePairs

/-- Cardinality of ordered distinct carrier hyperplane pairs over `a`. -/
theorem plowDimLemma81DistinctSuperHyperplanePairs_card
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype.card
        (PlowDimLemma81DistinctSuperHyperplanePairs (K := K) (F := F) (k := k) a) =
      Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) *
        (Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) -
          1) := by
  classical
  let A := plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a
  let e :
      PlowDimLemma81DistinctSuperHyperplanePairs (K := K) (F := F) (k := k) a ≃
        {p : A × A // p.1 ≠ p.2} :=
    PlowDimLemma81DistinctSuperHyperplanePairs.equivSubtype
      (K := K) (F := F) (k := k) a
  rw [Fintype.card_congr e]
  exact orderedDistinctPairs_card A

/--
The paper's `S_a`: ordered distinct hyperplane carriers whose intersection is
the codimension-two carrier `a`.

Both coordinates are carrier vertices, not represented hyperplane indices, for
the same reason as above: Lemma 8.1 counts affine hyperplanes, not their
individual frame presentations.
-/
abbrev plowDimLemma81Sa
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) : Type _ :=
  {p :
    PlowDimFixedCoreSection8CarrierVertex K F k ×
      PlowDimFixedCoreSection8CarrierVertex K F k //
    p.1 ≠ p.2 ∧ p.1.1 ∩ p.2.1 = a.1}

namespace plowDimLemma81Sa

instance instFintype (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype (plowDimLemma81Sa (K := K) (F := F) (k := k) a) := by
  classical
  infer_instance

end plowDimLemma81Sa

/--
Two distinct carrier hyperplanes containing a codimension-two carrier intersect exactly in that
codimension-two carrier.

This is the transverse-intersection step of Lemma 8.1.  On representatives, the two hyperplanes
contain the base point of `a`, so distinct carriers have distinct `K`-direction submodules
(`carrier_eq_of_directionSubmodule_eq_of_common_point`); these meet in the direction of `a`
(`inf_eq_of_distinct_codimTwo_containing_subspaces`), and `inter_carrier_eq_translate_inf`
together with `directionFSubmodule_inf_eq_span_image_directionSubmodule_inf` translates this
back to the affine carrier intersection.
-/
theorem plowDimLemma81_inter_eq_of_distinct_superHyperplanes
    (hk : 1 ≤ k) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (U V : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a)
    (hne : U.1 ≠ V.1) :
    U.1.1 ∩ V.1.1 = a.1 := by
  classical
  let aRep :=
    PlowDimFixedCoreSection8CodimTwoCarrier.representative
      (K := K) (F := F) (k := k) a
  let URep :=
    plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) U.1)
  let VRep :=
    plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) V.1)
  have ha_car : aRep.carrier = a.1 :=
    PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
      (K := K) (F := F) (k := k) a
  have hU_car : URep.carrier = U.1.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) U.1
  have hV_car : VRep.carrier = V.1.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V.1
  have haU : aRep.carrier ⊆ URep.carrier := by
    rw [ha_car, hU_car]
    exact U.2
  have haV : aRep.carrier ⊆ VRep.carrier := by
    rw [ha_car, hV_car]
    exact V.2
  have hzU : aRep.base ∈ URep.carrier := haU aRep.base_mem_carrier
  have hzV : aRep.base ∈ VRep.carrier := haV aRep.base_mem_carrier
  have hdirU : aRep.directionSubmodule ≤ URep.directionSubmodule :=
    SubfieldAffineFlat.directionSubmodule_mono aRep URep haU
  have hdirV : aRep.directionSubmodule ≤ VRep.directionSubmodule :=
    SubfieldAffineFlat.directionSubmodule_mono aRep VRep haV
  have hdir_ne : URep.directionSubmodule ≠ VRep.directionSubmodule := by
    intro hdir_eq
    have hcar_eq : URep.carrier = VRep.carrier :=
      SubfieldAffineFlat.carrier_eq_of_directionSubmodule_eq_of_common_point
        (K := K) (F := F) URep VRep hdir_eq hzU hzV
    have hUV : U.1 = V.1 := by
      apply Subtype.ext
      rw [← hU_car, ← hV_car, hcar_eq]
    exact hne hUV
  have hdir_inf :
      URep.directionSubmodule ⊓ VRep.directionSubmodule = aRep.directionSubmodule :=
    SubfieldAffineFlat.inf_eq_of_distinct_codimTwo_containing_subspaces
      (K := K) (k := k) hk
      aRep.directionSubmodule_finrank
      URep.directionSubmodule_finrank
      VRep.directionSubmodule_finrank
      hdirU hdirV hdir_ne
  have hrep_inter : URep.carrier ∩ VRep.carrier = aRep.carrier := by
    rw [SubfieldAffineFlat.inter_carrier_eq_translate_inf URep VRep hzU hzV]
    rw [
      SubfieldAffineFlat.directionFSubmodule_inf_eq_span_image_directionSubmodule_inf
        URep VRep,
      hdir_inf]
    rw [← SubfieldAffineFlat.directionFSubmodule_eq_span_image_directionSubmodule aRep]
    rw [← SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule aRep]
  rw [← hU_car, ← hV_car, ← ha_car]
  exact hrep_inter

/-- `S_a` is equivalent to ordered distinct carrier hyperplane pairs over `a`. -/
noncomputable def plowDimLemma81SaEquivDistinctSuperHyperplanePairs
    (hk : 1 ≤ k) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    plowDimLemma81Sa (K := K) (F := F) (k := k) a ≃
      PlowDimLemma81DistinctSuperHyperplanePairs (K := K) (F := F) (k := k) a where
  toFun p := by
    refine ⟨⟨p.1.1, ?_⟩, ⟨p.1.2, ?_⟩, ?_⟩
    · intro x hx
      have hxinter : x ∈ p.1.1.1 ∩ p.1.2.1 := by
        rw [p.2.2]
        exact hx
      exact hxinter.1
    · intro x hx
      have hxinter : x ∈ p.1.1.1 ∩ p.1.2.1 := by
        rw [p.2.2]
        exact hx
      exact hxinter.2
    · intro hsame
      exact p.2.1 (congrArg Subtype.val hsame)
  invFun p :=
    ⟨(p.left.1, p.right.1),
      ⟨(fun hsame => p.distinct (Subtype.ext hsame)),
        plowDimLemma81_inter_eq_of_distinct_superHyperplanes
          (K := K) (F := F) (k := k) hk a p.left p.right
          (fun hsame => p.distinct (Subtype.ext hsame))⟩⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p
    rfl

/-- The exact `S_a` count, reduced to the carrier-superhyperplane count. -/
theorem plowDimLemma81Sa_card_eq
    (hk : 1 ≤ k) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a) =
      Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) *
        (Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) -
          1) := by
  rw [Fintype.card_congr
    (plowDimLemma81SaEquivDistinctSuperHyperplanePairs (K := K) (F := F) (k := k) hk a)]
  exact plowDimLemma81DistinctSuperHyperplanePairs_card (K := K) (F := F) (k := k) a

/--
The exact count needed for Lemma 8.1.

`fiberCard_pos` records that every `S_a` is nonempty; `card_eq` records the
paper's constant cardinality, independent of `a`.
-/
structure PlowDimLemma81SaConstantCount (K F : Type*)
    [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    (k : ℕ) where
  flatNonempty : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k)
  fiberCard : ℕ
  fiberCard_pos : 0 < fiberCard
  card_eq :
    ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
      Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a) = fiberCard

/-- The total Lemma 8.1 incidence sample: a flat `a` together with a pair in `S_a`. -/
abbrev PlowDimLemma81PairIncidence
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (k : ℕ) : Type _ :=
  Sigma (fun a : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
    plowDimLemma81Sa (K := K) (F := F) (k := k) a)

/-- Projection from a Lemma 8.1 incidence sample to its codimension-two flat. -/
def plowDimLemma81FlatOfPairIncidence
    (sample : PlowDimLemma81PairIncidence K F k) :
    PlowDimFixedCoreSection8CodimTwoCarrier K F k :=
  sample.1

namespace PlowDimLemma81SaConstantCount

/-- The fiber of `flatOfPairIncidence` over `a` is exactly `S_a`. -/
def flatFiberEquivSa
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    {sample : PlowDimLemma81PairIncidence K F k //
      plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample = a} ≃
      plowDimLemma81Sa (K := K) (F := F) (k := k) a where
  toFun sample := by
    rcases sample with ⟨sample, hsample⟩
    cases hsample
    exact sample.2
  invFun pair := ⟨⟨a, pair⟩, rfl⟩
  left_inv sample := by
    rcases sample with ⟨sample, hsample⟩
    cases hsample
    rfl
  right_inv pair := by
    rfl

/-- Every flat fiber of the incidence projection is nonempty. -/
theorem flatFiberNonempty
    (count : PlowDimLemma81SaConstantCount K F k)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Nonempty
      {sample : PlowDimLemma81PairIncidence K F k //
        plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample = a} := by
  classical
  have hcard_pos :
      0 < Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a) := by
    rw [count.card_eq a]
    exact count.fiberCard_pos
  obtain ⟨pair⟩ :=
    (Fintype.card_pos_iff.mp hcard_pos :
      Nonempty (plowDimLemma81Sa (K := K) (F := F) (k := k) a))
  exact ⟨⟨⟨a, pair⟩, rfl⟩⟩

/-- Each flat fiber of the incidence projection has the paper's constant size. -/
theorem flatFiberCard
    (count : PlowDimLemma81SaConstantCount K F k)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Fintype.card
        {sample : PlowDimLemma81PairIncidence K F k //
          plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample = a} =
      count.fiberCard := by
  classical
  calc
    Fintype.card
        {sample : PlowDimLemma81PairIncidence K F k //
          plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample = a} =
        Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a) := by
          exact
            Fintype.card_congr
              (flatFiberEquivSa (K := K) (F := F) (k := k) a)
    _ = count.fiberCard := count.card_eq a

/--
Uniform-pair-incidence marginalization: under the exact count, sampling
uniformly from the incidence type `(a, (s₁,s₂) ∈ S_a)` gives a uniform
codimension-two flat marginal.

This is the finite Fubini step of the Lemma 8.1 argument.
-/
theorem flat_uniform
    (count : PlowDimLemma81SaConstantCount K F k)
    (E : PlowDimFixedCoreSection8CodimTwoCarrier K F k → Prop) :
    eventProb
        (fun sample : PlowDimLemma81PairIncidence K F k =>
          E (plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample)) =
      eventProb E := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := count.flatNonempty
  have :
      ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
        Nonempty
          {sample : PlowDimLemma81PairIncidence K F k //
            plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k) sample = a} :=
    flatFiberNonempty (K := K) (F := F) (k := k) count
  exact
    eventProb_preimage_eq_eventProb_of_fiber_card_const
      (sample := plowDimLemma81FlatOfPairIncidence (K := K) (F := F) (k := k))
      count.fiberCard
      (flatFiberCard (K := K) (F := F) (k := k) count)
      E

end PlowDimLemma81SaConstantCount

/--
Finite-geometry count of Lemma 8.1 (Moshkovitz–Raz): for `2 ≤ k`, `|S_a|` is a positive
constant independent of the codimension-two affine subspace `a`.

Lemma 8.1 uses this uniformity in its "counting in several manners" argument; `flat_uniform`
turns it into a uniform flat marginal.  The proof writes `|S_a| = N (N - 1)`
(`plowDimLemma81Sa_card_eq`), where `N` is the number of hyperplane carriers containing `a`.
This number does not depend on `a` (`plowDimLemma81SuperHyperplaneCarrier_card_uniform`, from
the carrier-superflat count via Propositions 4.4 and 4.5 in
`PCP.MRLowDegree.Section4.SuperFlatCount`) and is at least two
(`plowDimLemma81SuperHyperplaneCarrier_two_le`), so `N (N - 1) > 0`.
-/
theorem plowDimLemma81Sa_constantCount_exists (hk : 2 ≤ k) :
    Nonempty (PlowDimLemma81SaConstantCount K F k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hflatNonempty : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  let a0 : PlowDimFixedCoreSection8CodimTwoCarrier K F k := Classical.choice hflatNonempty
  let N : ℕ :=
    Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a0)
  have hN_two : 2 ≤ N := by
    dsimp [N]
    exact plowDimLemma81SuperHyperplaneCarrier_two_le (K := K) (F := F) (k := k) hk1 a0
  have hfiber_pos : 0 < N * (N - 1) := by
    have hN_pos : 0 < N := by omega
    have hN_sub_pos : 0 < N - 1 := by omega
    exact Nat.mul_pos hN_pos hN_sub_pos
  refine
    ⟨{
      flatNonempty := hflatNonempty
      fiberCard := N * (N - 1)
      fiberCard_pos := hfiber_pos
      card_eq := ?_
    }⟩
  intro a
  rw [plowDimLemma81Sa_card_eq (K := K) (F := F) (k := k) hk1 a]
  have hcard :
      Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) =
        N := by
    dsimp [N]
    exact plowDimLemma81SuperHyperplaneCarrier_card_uniform
      (K := K) (F := F) (k := k) a a0
  rw [hcard]

end

end
end PCP.MRLowDegree
