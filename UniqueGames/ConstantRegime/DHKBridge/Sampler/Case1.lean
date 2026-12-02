import Probability.Events.SpanningTupleCount
import Probability.Events.TotalProbability
import Probability.Events.QuotientPushforward
import UniqueGames.ConstantRegime.DHKBridge.Sampler.LocalConsistencyDefs
import PCP.DHK.SubspaceAgreement.AffineFunctional

/-!
# §4 Case 1 (`caseT`): the affine-coset local-consistency bound

Standalone proof of the per-subspace Case-1 bound used in
`UniqueGames/ConstantRegime/docs/notes/supported_subspace_bad_event_theorem_proof.md` §4.

Given a forced span `T`, a functional family `dfam` and a target subspace `U`, suppose
`dfam U` is nonzero somewhere on `T` (`hT`).  Then conditioning on `suppSubspace T x = U`
and asking `dfam U x.1 = 0` costs exactly a `1/|F|` factor.

Strategy (note §4 Case 1).  Partition the sample space `H × H × H` by the key
`key x := (x.2.1, x.2.2, mkQ x.1)`.  On each fiber the supported subspace
`suppSubspace T x = T ⊔ span{x.1, x.2.1, x.2.2}` is **constant** (adding a `T`-vector to
`x.1` is absorbed by `T`), so on a fiber where it equals `U`, the event reduces to
`dfam U x.1 = 0` with `x.1` ranging over a `T`-coset, on which `dfam U` is a nonconstant
affine functional (since `dfam U |_T ≠ 0`).  Hence the conditional mass is exactly `1/|F|`,
via `PCP.DHK.HadLintest.affineFunctionalOnCoset_eventProb_of_linear_ne_zero`.
-/

namespace UniqueGames.ConstantRegime
namespace SamplerGeometry
open Probability.SamplerGeometry

open scoped Classical

noncomputable section

variable {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]

local instance instFintypeSubmoduleT : Fintype (Submodule F H) :=
  Fintype.ofInjective (fun W : Submodule F H => (W : Set H)) SetLike.coe_injective

open PCP.DHK.HadLintest

/-- The restriction of a linear functional `ℓ : H →ₗ[F] F` to a submodule `T`. -/
def restrictToT (ℓ : H →ₗ[F] F) (T : Submodule F H) : T →ₗ[F] F :=
  ℓ.comp T.subtype

omit [Fintype F] [Fintype H] in
@[simp] theorem restrictToT_apply (ℓ : H →ₗ[F] F) (T : Submodule F H) (t : T) :
    restrictToT ℓ T t = ℓ t.1 := rfl

omit [Fintype F] [Fintype H] in
/-- If `ℓ` is nonzero somewhere on `T`, its restriction to `T` is a nonzero functional. -/
theorem restrictToT_ne_zero (ℓ : H →ₗ[F] F) (T : Submodule F H)
    (hT : ∃ t ∈ T, ℓ t ≠ 0) : restrictToT ℓ T ≠ 0 := by
  obtain ⟨t, htmem, htne⟩ := hT
  intro hzero
  apply htne
  have : restrictToT ℓ T ⟨t, htmem⟩ = 0 := by rw [hzero]; rfl
  simpa [restrictToT] using this

/-- Equivalence between the quotient-fiber `{y // mkQ y = q}` and the explicit affine coset
`AffineCoset r T` for a chosen representative `r` of `q`. -/
def quotFiberEquivCoset (T : Submodule F H) (q : H ⧸ T)
    (r : H) (hr : Submodule.Quotient.mk r = q) :
    {y : H // Submodule.Quotient.mk y = q} ≃ AffineCoset r T where
  toFun y := ⟨y.1, (Submodule.Quotient.eq T).mp (by rw [y.2, hr])⟩
  invFun y := ⟨y.1, by rw [(Submodule.Quotient.eq T).mpr y.2, hr]⟩
  left_inv y := Subtype.ext rfl
  right_inv y := Subtype.ext rfl

omit [Fintype F] [Fintype H] in
/-- On the affine coset `AffineCoset r T`, the functional `ℓ` agrees with the affine functional
`c + restrictToT ℓ T (·)` where `c = ℓ r`. -/
theorem ell_eq_affineFunctional (ℓ : H →ₗ[F] F) (T : Submodule F H) (r : H)
    (y : AffineCoset r T) :
    ℓ y.1 = affineFunctionalOnCoset r T (ℓ r) (restrictToT ℓ T) y := by
  simp only [affineFunctionalOnCoset, restrictToT, LinearMap.comp_apply,
    Submodule.subtype_apply]
  have : ℓ y.1 = ℓ r + ℓ (y.1 - r) := by rw [map_sub]; abel
  rw [this]

/-- **Core Case-1 coset fact.**  If `ℓ` is nonzero on `T`, then on the quotient-fiber coset
`{y // mkQ y = q}` the event `ℓ y = 0` has probability exactly `1/|F|`. -/
theorem coset_ker_eventProb (ℓ : H →ₗ[F] F) (T : Submodule F H) (q : H ⧸ T)
    (hT : ∃ t ∈ T, ℓ t ≠ 0) :
    Probability.eventProb (fun y : {y : H // Submodule.Quotient.mk y = q} => ℓ y.1 = 0)
      = 1 / (Fintype.card F : ℝ) := by
  classical
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective T q
  -- Transport along the equivalence to the explicit affine coset.
  have heq : Probability.eventProb (fun y : {y : H // Submodule.Quotient.mk y = q} => ℓ y.1 = 0)
      = Probability.eventProb (fun y : AffineCoset r T => ℓ y.1 = 0) := by
    refine Probability.eventProb_equiv (quotFiberEquivCoset T q r hr)
      (fun y : {y : H // Submodule.Quotient.mk y = q} => ℓ y.1 = 0)
      (fun y : AffineCoset r T => ℓ y.1 = 0) ?_
    intro y
    rfl
  rw [heq]
  -- Rewrite `ℓ` as a nonconstant affine functional and apply uniformity.
  have hfun : (fun y : AffineCoset r T => ℓ y.1 = 0)
      = (fun y : AffineCoset r T =>
          affineFunctionalOnCoset r T (ℓ r) (restrictToT ℓ T) y = 0) := by
    funext y
    rw [ell_eq_affineFunctional]
  rw [hfun]
  exact affineFunctionalOnCoset_eventProb_of_linear_ne_zero r T (ℓ r) 0
    (restrictToT_ne_zero ℓ T hT)

omit [Fintype F] [Fintype H] in
/-- **Coset-constancy of the supported subspace.**  `suppSubspace T (y, a, b)` depends on `y`
only through its `T`-coset: if `mkQ y₁ = mkQ y₂` then the supported subspaces agree. -/
theorem suppSubspace_congr_of_mkQ (T : Submodule F H) (a b y₁ y₂ : H)
    (h : Submodule.Quotient.mk y₁ = (Submodule.Quotient.mk y₂ : H ⧸ T)) :
    suppSubspace T (y₁, a, b) = suppSubspace T (y₂, a, b) := by
  have hdiff : y₁ - y₂ ∈ T := (Submodule.Quotient.eq T).mp h
  -- It suffices to show the two `span` parts agree after joining `T`.
  have key : ∀ z₁ z₂ : H, z₁ - z₂ ∈ T →
      suppSubspace T (z₁, a, b) ≤ suppSubspace T (z₂, a, b) := by
    intro z₁ z₂ hz
    unfold suppSubspace
    refine sup_le (le_sup_left) ?_
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv
    · -- v = z₁ = z₂ + (z₁ - z₂); z₂ ∈ span, (z₁-z₂) ∈ T ≤ sup
      have hz1 : v = z₂ + (z₁ - z₂) := by rw [hv]; abel
      rw [hz1]
      apply add_mem
      · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · exact Submodule.mem_sup_left hz
    · rw [hv]; exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    · rw [hv]; exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
  refine le_antisymm (key y₁ y₂ hdiff) (key y₂ y₁ ?_)
  have : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [this]; exact neg_mem hdiff

/-- Bijection between the `H × H × H`-fiber `{x | P x.1 ∧ x.2.1 = a ∧ x.2.2 = b ∧ mkQ x.1 = q}`
and the coset subtype carrying `P`. -/
def fiberEquivCosetSubtype (T : Submodule F H) (P : H → Prop) (a b : H) (q : H ⧸ T) :
    {x : H × H × H //
        P x.1 ∧ x.2.1 = a ∧ x.2.2 = b ∧ Submodule.Quotient.mk x.1 = q}
      ≃ {y : {y : H // Submodule.Quotient.mk y = q} // P y.1} where
  toFun x := ⟨⟨x.1.1, x.2.2.2.2⟩, x.2.1⟩
  invFun y := ⟨(y.1.1, a, b), ⟨y.2, rfl, rfl, y.1.2⟩⟩
  left_inv x := by
    obtain ⟨x, hP, ha, hb, hq⟩ := x
    apply Subtype.ext
    show (x.1, a, b) = x
    rw [← ha, ← hb]
  right_inv y := by
    obtain ⟨⟨y, hy⟩, hP⟩ := y
    rfl

omit [Fintype F] in
/-- **Fiber-to-coset reduction.**  The `H × H × H` fiber probability of an `x.1`-only event,
intersected with the key fiber, equals the coset-subtype probability times a positive constant
`c = #coset / |H|³` that is independent of `P`. -/
theorem fiber_eventProb_eq (T : Submodule F H) (P : H → Prop) (a b : H) (q : H ⧸ T) :
    Probability.eventProb (fun x : H × H × H =>
        P x.1 ∧ x.2.1 = a ∧ x.2.2 = b ∧ Submodule.Quotient.mk x.1 = q)
      = Probability.eventProb (fun y : {y : H // Submodule.Quotient.mk y = q} => P y.1)
          * ((Fintype.card {y : H // Submodule.Quotient.mk y = q} : ℝ)
              / (Fintype.card (H × H × H) : ℝ)) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div]
  -- The H³ filter card equals the coset-subtype-with-P card.
  have hcard :
      (@Finset.filter (H × H × H)
          (fun x : H × H × H =>
            P x.1 ∧ x.2.1 = a ∧ x.2.2 = b ∧ Submodule.Quotient.mk x.1 = q)
          (Classical.decPred _) Finset.univ).card
        = (@Finset.filter {y : H // Submodule.Quotient.mk y = q}
            (fun y => P y.1) (Classical.decPred _) Finset.univ).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (fiberEquivCosetSubtype T P a b q)
  rw [hcard]
  -- Now arithmetic with the denominators.
  set N : ℝ := ((@Finset.filter {y : H // Submodule.Quotient.mk y = q}
      (fun y => P y.1) (Classical.decPred _) Finset.univ).card : ℝ) with hN
  have hcardSub : (Fintype.card {y : H // Submodule.Quotient.mk y = q} : ℝ) ≠ 0 := by
    have : 0 < Fintype.card {y : H // Submodule.Quotient.mk y = q} := by
      rw [Fintype.card_pos_iff]
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective T q
      exact ⟨⟨r, hr⟩⟩
    positivity
  field_simp

omit [Fintype F] [Fintype H] in
/-- Rewrite the key-fiber event so that `suppSubspace T x` is expressed via the fixed points
`a, b` (so the spanning predicate depends on `x.1` only). -/
theorem fiber_event_rewrite (T : Submodule F H)
    (a b : H) (qcls : H ⧸ T) (Q : H → Submodule F H → Prop) :
    (fun x : H × H × H => Q x.1 (suppSubspace T x)
        ∧ (x.2.1, x.2.2, Submodule.Quotient.mk x.1) = (a, b, qcls))
      = (fun x : H × H × H => (Q x.1 (suppSubspace T (x.1, a, b))
          ∧ x.2.1 = a ∧ x.2.2 = b ∧ Submodule.Quotient.mk x.1 = qcls)) := by
  funext x
  apply propext
  constructor
  · rintro ⟨hQ, hkey⟩
    simp only [Prod.mk.injEq] at hkey
    obtain ⟨ha, hb, hq⟩ := hkey
    refine ⟨?_, ha, hb, hq⟩
    have : suppSubspace T x = suppSubspace T (x.1, a, b) := by
      rw [show x = (x.1, x.2.1, x.2.2) from rfl, ha, hb]
    rwa [this] at hQ
  · rintro ⟨hQ, ha, hb, hq⟩
    refine ⟨?_, ?_⟩
    · have : suppSubspace T x = suppSubspace T (x.1, a, b) := by
        rw [show x = (x.1, x.2.1, x.2.2) from rfl, ha, hb]
      rwa [this]
    · simp only [Prod.mk.injEq]; exact ⟨ha, hb, hq⟩

/-- **Per-fiber Case-1 bound.**  For each value `(a, b, qcls)` of the key
`(x.2.1, x.2.2, mkQ x.1)`, the consistency event costs a factor `1/|F|`. -/
theorem caseT_perFiber (T : Submodule F H) (ℓ : H →ₗ[F] F) (U : Submodule F H)
    (hT : ∃ t ∈ T, ℓ t ≠ 0) (a b : H) (qcls : H ⧸ T) :
    Probability.eventProb (fun x : H × H × H =>
        (ℓ x.1 = 0 ∧ suppSubspace T x = U)
          ∧ (x.2.1, x.2.2, Submodule.Quotient.mk x.1) = (a, b, qcls))
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun x : H × H × H =>
            suppSubspace T x = U
              ∧ (x.2.1, x.2.2, Submodule.Quotient.mk x.1) = (a, b, qcls)) := by
  classical
  -- Rewrite both events so the spanning predicate depends only on `x.1`.
  rw [fiber_event_rewrite T a b qcls
        (fun y W => ℓ y = 0 ∧ W = U),
      fiber_event_rewrite T a b qcls (fun _ W => W = U)]
  -- Collapse the `H³` fiber to the coset subtype.
  rw [fiber_eventProb_eq T (fun y => ℓ y = 0 ∧ suppSubspace T (y, a, b) = U) a b qcls,
      fiber_eventProb_eq T (fun y => suppSubspace T (y, a, b) = U) a b qcls]
  set c : ℝ := ((Fintype.card {y : H // Submodule.Quotient.mk y = qcls} : ℝ)
      / (Fintype.card (H × H × H) : ℝ)) with hc
  have hcnonneg : 0 ≤ c := by rw [hc]; positivity
  -- Now decide whether `suppSubspace T (·,a,b) = U` holds on this coset.
  by_cases hB : ∃ y0 : H, Submodule.Quotient.mk y0 = qcls
      ∧ suppSubspace T (y0, a, b) = U
  · -- B holds on the whole coset.
    obtain ⟨y0, hy0q, hy0U⟩ := hB
    have hBconst : ∀ y : {y : H // Submodule.Quotient.mk y = qcls},
        suppSubspace T (y.1, a, b) = U := by
      intro y
      rw [suppSubspace_congr_of_mkQ T a b y.1 y0 (by rw [y.2, hy0q])]
      exact hy0U
    -- B-fiber event is identically `True` on the coset; A-fiber reduces to `ℓ = 0`.
    have hBprob : Probability.eventProb
        (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          suppSubspace T (y.1, a, b) = U) = 1 := by
      have : (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          suppSubspace T (y.1, a, b) = U) = (fun _ => True) := by
        funext y; exact propext ⟨fun _ => trivial, fun _ => hBconst y⟩
      rw [this]
      have : Nonempty {y : H // Submodule.Quotient.mk y = qcls} := ⟨⟨y0, hy0q⟩⟩
      rw [Probability.eventProb_const (Ω := {y : H // Submodule.Quotient.mk y = qcls}) True]
      simp [Probability.propIndicator]
    have hAprob : Probability.eventProb
        (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          ℓ y.1 = 0 ∧ suppSubspace T (y.1, a, b) = U)
          = 1 / (Fintype.card F : ℝ) := by
      have : (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          ℓ y.1 = 0 ∧ suppSubspace T (y.1, a, b) = U)
            = (fun y : {y : H // Submodule.Quotient.mk y = qcls} => ℓ y.1 = 0) := by
        funext y; exact propext ⟨fun h => h.1, fun h => ⟨h, hBconst y⟩⟩
      rw [this]
      exact coset_ker_eventProb ℓ T qcls hT
    rw [hAprob, hBprob, one_mul]
  · -- B fails on the whole coset: both events are empty.
    push Not at hB
    have hAempty : Probability.eventProb
        (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          ℓ y.1 = 0 ∧ suppSubspace T (y.1, a, b) = U) = 0 := by
      have : (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          ℓ y.1 = 0 ∧ suppSubspace T (y.1, a, b) = U) = (fun _ => False) := by
        funext y
        exact propext ⟨fun h => hB y.1 y.2 h.2, fun h => h.elim⟩
      rw [this, Probability.eventProb_false]
    have hBempty : Probability.eventProb
        (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          suppSubspace T (y.1, a, b) = U) = 0 := by
      have : (fun y : {y : H // Submodule.Quotient.mk y = qcls} =>
          suppSubspace T (y.1, a, b) = U) = (fun _ => False) := by
        funext y
        exact propext ⟨fun h => hB y.1 y.2 h, fun h => h.elim⟩
      rw [this, Probability.eventProb_false]
    rw [hAempty, hBempty]
    simp

/-- **§4 Case 1.**  When `dfam U` is nonzero somewhere on the forced span `T`, conditioning on
`suppSubspace T x = U` and asking `dfam U x.1 = 0` costs exactly a `1/|F|` factor. -/
theorem supportedLocalConsistency_perSubspace_caseT
    (T : Submodule F H) (dfam : Submodule F H → (H →ₗ[F] F)) (U : Submodule F H)
    (hT : ∃ t ∈ T, dfam U t ≠ 0) :
    Probability.eventProb (fun x : H × H × H => dfam U x.1 = 0 ∧ suppSubspace T x = U)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun x : H × H × H => suppSubspace T x = U) := by
  classical
  -- Partition by the key `(x.2.1, x.2.2, mkQ x.1)` and apply the per-fiber bound.
  exact eventProb_le_mul_of_fiberwise
    (fun x : H × H × H => (x.2.1, x.2.2, Submodule.Quotient.mk x.1))
    (fun x : H × H × H => dfam U x.1 = 0 ∧ suppSubspace T x = U)
    (fun x : H × H × H => suppSubspace T x = U)
    (fun k => by
      obtain ⟨a, b, qcls⟩ := k
      exact caseT_perFiber T (dfam U) U hT a b qcls)

end

end SamplerGeometry
end UniqueGames.ConstantRegime
