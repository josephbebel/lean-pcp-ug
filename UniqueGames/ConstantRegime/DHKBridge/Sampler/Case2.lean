import Probability.Events.SpanningTupleCount
import Probability.Events.TotalProbability
import Probability.Events.QuotientPushforward
import UniqueGames.ConstantRegime.DHKBridge.Sampler.LocalConsistencyDefs

/-!
# §4 Case 2 (`caseQuot`): the quotient/descent local-consistency bound

Standalone proof of the per-subspace Case-2 bound used in
`UniqueGames/ConstantRegime/docs/notes/supported_subspace_bad_event_theorem_proof.md` §4.

Given a forced span `T`, a functional family `dfam` and a target subspace `U`, suppose
`dfam U` vanishes on `T` (`hT0`) but is nonzero on `U` (`hUne`).  Then conditioning on
`suppSubspace T x = U` and asking `dfam U x.1 = 0` costs a `1/|F|` factor.

Strategy (note §4 Case 2): `dfam U` descends to `dbar : (H ⧸ T) →ₗ[F] F` (via `liftQ`),
`dfam U x.1 = dbar (mkQ x.1)`, and the spanning condition `suppSubspace T x = U` becomes a
spanning condition `span{mkQ x.1, mkQ x.2.1, mkQ x.2.2} = map mkQ U` in the quotient
(`suppSubspace_eq_iff_quot`).  We push the event down through the three-fold quotient pushforward
`eventProb_comp_mkQ3` and reduce to `condSpan_eventProb` (`condSpan_eventProb_triple`).  For the
target `map mkQ U = ⊤` this applies directly; for a proper subspace we pass to `↥(map mkQ U)` as
the ambient via the injective inclusion triple and the image-scaling identity `eventProb_inj_scale`
(`caseQuot_quotientReduction`).  Fully proved: no `sorry`, no `axiom`.
-/

namespace UniqueGames.ConstantRegime
namespace SamplerGeometry
open Probability.SamplerGeometry

open scoped Classical

noncomputable section

/-! ## A uniform pushforward for any equal-fiber map -/

/-- **Equal-fiber pushforward for `eventProb`.**  If `g : Ω → Ω'` between finite uniform
sample spaces has all fibers of the *same* cardinality `m`, then composing an event with `g`
does not change its probability.  (Generalises `eventProb_comp_mkQ`; the common fiber factor
`m` cancels between numerator and denominator.) -/
theorem eventProb_comp_const_fiber {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (g : Ω → Ω') {m : ℕ} (hm : 0 < m)
    (hfib : ∀ w : Ω', Fintype.card {x : Ω // g x = w} = m)
    (P : Ω' → Prop) :
    Probability.eventProb (fun x : Ω => P (g x)) = Probability.eventProb P := by
  classical
  let : DecidablePred P := Classical.decPred P
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div]
  -- numerator factorisation: |{x | P (g x)}| = |{w | P w}| * m
  have hnum :
      (@Finset.filter Ω (fun x : Ω => P (g x)) (Classical.decPred _) Finset.univ).card
        = (@Finset.filter Ω' P (Classical.decPred _) Finset.univ).card * m := by
    rw [Finset.card_eq_sum_card_fiberwise
          (s := @Finset.filter Ω (fun x : Ω => P (g x)) (Classical.decPred _) Finset.univ)
          (f := fun x : Ω => g x) (t := Finset.univ)
          (H := fun x _ => Finset.mem_univ _)]
    have hterm : ∀ w : Ω',
        ((@Finset.filter Ω (fun x : Ω => P (g x)) (Classical.decPred _) Finset.univ).filter
            (fun x : Ω => g x = w)).card = if P w then m else 0 := by
      intro w
      by_cases hPw : P w
      · rw [ite_eq_left hPw]
        rw [show (@Finset.filter Ω (fun x : Ω => P (g x)) (Classical.decPred _) Finset.univ).filter
              (fun x : Ω => g x = w)
            = Finset.univ.filter (fun x : Ω => g x = w) from ?_]
        · rw [← Fintype.card_subtype]; exact hfib w
        · ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rw [h]; exact hPw
      · rw [ite_eq_right hPw, Finset.filter_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        rintro ⟨hP, hf⟩
        rw [hf] at hP; exact hPw hP
    rw [Finset.sum_congr rfl (fun w _ => hterm w), ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul]
  -- denominator factorisation: |Ω| = |Ω'| * m
  have hden : (Fintype.card Ω : ℕ) = Fintype.card Ω' * m := by
    rw [← Finset.card_univ (α := Ω),
      Finset.card_eq_sum_card_fiberwise (f := fun x : Ω => g x) (t := Finset.univ)
        (H := fun x _ => Finset.mem_univ _)]
    have : ∀ w : Ω', (Finset.univ.filter (fun x : Ω => g x = w)).card = m := by
      intro w; rw [← Fintype.card_subtype]; exact hfib w
    rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hnum, hden]
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hΩ' : Fintype.card Ω' = 0
  · have : IsEmpty Ω' := Fintype.card_eq_zero_iff.mp hΩ'
    simp
  · have hQ : (Fintype.card Ω' : ℝ) ≠ 0 := by exact_mod_cast hΩ'
    field_simp

/-- **Injective-image scaling for `eventProb`.**  For an injective map `g : A → B` between finite
uniform sample spaces, the probability of "`b` is in the image of `g` and `P b`" equals the
image-density `|A|/|B|` times the pulled-back probability of `P`.  (Both reduce to
`|{a // P (g a)}| / |B|` after counting the image fibrewise.) -/
theorem eventProb_inj_scale {A B : Type*} [Fintype A] [Fintype B]
    (g : A → B) (hg : Function.Injective g) (P : B → Prop) :
    Probability.eventProb (fun b : B => (∃ a, g a = b) ∧ P b)
      = ((Fintype.card A : ℝ) / (Fintype.card B : ℝ))
          * Probability.eventProb (fun a : A => P (g a)) := by
  classical
  let : DecidablePred P := Classical.decPred P
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div]
  -- numerator equality of cardinalities via the bijection `a ↦ g a` onto the image
  have hcard :
      (@Finset.filter A (fun a : A => P (g a)) (Classical.decPred _) Finset.univ).card
        = (@Finset.filter B (fun b : B => (∃ a, g a = b) ∧ P b) (Classical.decPred _)
            Finset.univ).card := by
    apply Finset.card_bij (fun (a : A) (_ : a ∈ _) => g a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨⟨a, rfl⟩, ha⟩
    · intro a₁ _ a₂ _ h
      exact hg h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨⟨a, rfl⟩, hPb⟩ := hb
      exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hPb, rfl⟩
  rw [← hcard]
  by_cases hB : Fintype.card B = 0
  · have : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
    have hA : IsEmpty A := Function.isEmpty g
    simp
  · have hBR : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hB
    by_cases hA : Fintype.card A = 0
    · have : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
      simp
    · have hAR : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA
      field_simp

variable {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]

local instance instFintypeSubmodule' : Fintype (Submodule F H) :=
  Fintype.ofInjective (fun W : Submodule F H => (W : Set H)) SetLike.coe_injective

omit [Fintype F] in
/-- The fiber of the three-fold quotient map over `(w₁,w₂,w₃)` is the product of the three
single-coordinate quotient fibers, hence has cardinality `|T|³`. -/
theorem mkQ3_fiber_card (T : Submodule F H) (w : (H ⧸ T) × (H ⧸ T) × (H ⧸ T)) :
    Fintype.card {x : H × H × H //
        (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
          Submodule.Quotient.mk x.2.2) = w}
      = (Fintype.card T) ^ 3 := by
  classical
  -- bijection with the product of the three single fibers
  let e : {x : H × H × H //
        (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
          Submodule.Quotient.mk x.2.2) = w}
      ≃ ({a : H // Submodule.Quotient.mk a = w.1} ×
          {b : H // Submodule.Quotient.mk b = w.2.1} ×
          {c : H // Submodule.Quotient.mk c = w.2.2}) :=
    { toFun := fun x =>
        (⟨x.1.1, by have := x.2; exact (Prod.ext_iff.mp this).1⟩,
         ⟨x.1.2.1, by have := x.2; exact (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).1⟩,
         ⟨x.1.2.2, by have := x.2; exact (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1.1, p.2.2.1), by
        ext <;> simp [p.1.2, p.2.1.2, p.2.2.2]⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun p => by rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
    mkFiber_card, mkFiber_card, mkFiber_card]
  ring

omit [Fintype F] in
/-- **Three-fold quotient pushforward.**  Pushing an event on `(H ⧸ T)³` back through the three
coordinatewise quotient maps does not change its probability. -/
theorem eventProb_comp_mkQ3 (T : Submodule F H)
    (P : ((H ⧸ T) × (H ⧸ T) × (H ⧸ T)) → Prop) :
    Probability.eventProb (fun x : H × H × H =>
        P (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
          Submodule.Quotient.mk x.2.2))
      = Probability.eventProb P := by
  refine eventProb_comp_const_fiber
    (fun x : H × H × H =>
      (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
        Submodule.Quotient.mk x.2.2))
    (m := (Fintype.card T) ^ 3) (by positivity) ?_ P
  intro w
  rw [← mkQ3_fiber_card T w]
  congr 1
  apply Subsingleton.elim

omit [Fintype F] [Fintype H] in
/-- **Spanning characterization in the quotient.**  When `T ≤ U`, the supported-subspace event
`suppSubspace T x = U` is equivalent to the quotient spanning event
`span F {mkQ x.1, mkQ x.2.1, mkQ x.2.2} = map mkQ U`.

`map mkQ` is injective on submodules containing `T` (its left inverse is `comap mkQ`, which adds
back `T`), and `map mkQ (T ⊔ span{x}) = ⊥ ⊔ span{mkQ x} = span{mkQ x}`, so the two equalities
match. -/
theorem suppSubspace_eq_iff_quot (T : Submodule F H) (U : Submodule F H) (hTU : T ≤ U)
    (x : H × H × H) :
    suppSubspace T x = U ↔
      Submodule.span F
          {Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
            Submodule.Quotient.mk x.2.2} = Submodule.map T.mkQ U := by
  unfold suppSubspace
  have hmapspan : Submodule.map T.mkQ (Submodule.span F {x.1, x.2.1, x.2.2})
      = Submodule.span F
          {Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
            Submodule.Quotient.mk x.2.2} := by
    rw [Submodule.map_span]
    congr 1
    simp [Set.image_insert_eq, Submodule.mkQ_apply]
  constructor
  · intro h
    rw [← h, Submodule.map_sup, hmapspan]
    simp
  · intro h
    -- map mkQ (T ⊔ span{x}) = span{mkQ x} = map mkQ U
    have hmaps : Submodule.map T.mkQ (T ⊔ Submodule.span F {x.1, x.2.1, x.2.2})
        = Submodule.map T.mkQ U := by
      rw [Submodule.map_sup, hmapspan, h]; simp
    -- comap mkQ recovers each side as `T ⊔ ·`
    have hcomap := congrArg (Submodule.comap T.mkQ) hmaps
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at hcomap
    -- T ⊔ (T ⊔ span) = T ⊔ span,  T ⊔ U = U  (since T ≤ U)
    rw [← sup_assoc, sup_idem] at hcomap
    rwa [sup_of_le_right hTU] at hcomap

/-- **Conditioned-span uniformity, triple form.**  Reindexing `condSpan_eventProb` (with `n = 2`)
from `Fin 3 → W` to `W × W × W`: among triples spanning `⊤`, at most a `1/q` fraction annihilate a
fixed nonzero functional `lam` at the first coordinate. -/
theorem condSpan_eventProb_triple {W : Type*} [AddCommGroup W] [Module F W] [Fintype W]
    [FiniteDimensional F W] {lam : W →ₗ[F] F} (hlam : lam ≠ 0) :
    Probability.eventProb (fun y : W × W × W =>
        Submodule.span F {y.1, y.2.1, y.2.2} = ⊤ ∧ lam y.1 = 0)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun y : W × W × W => Submodule.span F {y.1, y.2.1, y.2.2} = ⊤) := by
  classical
  -- equivalence Fin 3 → W ≃ W × W × W
  let e : (Fin 3 → W) ≃ W × W × W :=
    { toFun := fun Y => (Y 0, Y 1, Y 2)
      invFun := fun y => ![y.1, y.2.1, y.2.2]
      left_inv := fun Y => by
        funext i; fin_cases i <;> rfl
      right_inv := fun y => by rfl }
  have hrange : ∀ Y : Fin 3 → W, Set.range Y = {Y 0, Y 1, Y 2} := by
    intro Y
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hbig := condSpan_eventProb (F := F) (W := W) hlam 2
  rw [Probability.eventProb_equiv e
        (fun Y : Fin 3 → W => Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0)
        (fun y : W × W × W => Submodule.span F {y.1, y.2.1, y.2.2} = ⊤ ∧ lam y.1 = 0)
        (fun Y => by
          simp only [e, hrange Y]
          rfl),
      Probability.eventProb_equiv e
        (fun Y : Fin 3 → W => Submodule.span F (Set.range Y) = ⊤)
        (fun y : W × W × W => Submodule.span F {y.1, y.2.1, y.2.2} = ⊤)
        (fun Y => by
          simp only [e, hrange Y]
          rfl)] at hbig
  exact hbig

omit [Fintype F] in
/-- Spanning relation under the subspace inclusion: a triple of elements of `↥S` spans `↥S`
(i.e. `= ⊤`) iff their images under `S.subtype` span `S` in the ambient. -/
theorem span_subtype_eq_top_iff {W : Type*} [AddCommGroup W] [Module F W]
    (S : Submodule F W) (z : (↥S) × (↥S) × (↥S)) :
    Submodule.span F {z.1, z.2.1, z.2.2} = ⊤ ↔
      Submodule.span F {(S.subtype z.1 : W), S.subtype z.2.1, S.subtype z.2.2} = S := by
  have hmap : Submodule.map S.subtype (Submodule.span F {z.1, z.2.1, z.2.2})
      = Submodule.span F {(S.subtype z.1 : W), S.subtype z.2.1, S.subtype z.2.2} := by
    rw [Submodule.map_span]; congr 1
    simp [Set.image_insert_eq]
  constructor
  · intro h
    rw [← hmap, h, Submodule.map_subtype_top]
  · intro h
    have hinj : Function.Injective (Submodule.map S.subtype) :=
      Submodule.map_injective_of_injective S.injective_subtype
    apply hinj
    rw [hmap, h, Submodule.map_subtype_top]

/--
**Sub-ambient reduction (note §4 Case 2, quotient level).**  After descending to `W = H ⧸ T`,
the Case-2 bound is a statement purely about a finite `F`-vector space `W`, a target subspace
`Ubar` and a functional `lam` that is nonzero on `Ubar`:

`Pr_{y:W³}[lam y.1 = 0 ∧ span{y₁,y₂,y₃} = Ubar] ≤ (1/q)·Pr_{y:W³}[span{y₁,y₂,y₃} = Ubar]`.

* When `Ubar = ⊤` this is exactly `condSpan_eventProb_triple` (the spanning event lives in the full
  ambient and `lam ≠ 0` globally).
* When `Ubar` is a proper subspace the spanning tuples all lie in `Ubar`; we pass to `↥Ubar`
  as the ambient finite vector space (`condSpan_eventProb_triple` over `↥Ubar`, with `lam ∘ subtype`
  nonzero) using the injective inclusion triple `g = subtype × subtype × subtype` and the
  image-scaling identity `eventProb_inj_scale` (the common factor `|Ubar|³/|W|³` cancels between
  numerator and denominator).  Fully proved, no gap. -/
theorem caseQuot_quotientReduction {W : Type*} [AddCommGroup W] [Module F W] [Fintype W]
    {lam : W →ₗ[F] F} {Ubar : Submodule F W} (hlam_ne : lam ≠ 0)
    (hlamU : ∃ s ∈ Ubar, lam s ≠ 0) :
    Probability.eventProb (fun y : W × W × W =>
        lam y.1 = 0 ∧ Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun y : W × W × W =>
            Submodule.span F {y.1, y.2.1, y.2.2} = Ubar) := by
  classical
  have : FiniteDimensional F W := Module.Finite.of_basis (Module.finBasis F W)
  by_cases hTop : Ubar = ⊤
  · -- Full ambient: `condSpan_eventProb_triple` applies verbatim.
    subst hTop
    have h := condSpan_eventProb_triple (F := F) (W := W) hlam_ne
    rw [show (fun y : W × W × W => lam y.1 = 0 ∧ Submodule.span F {y.1, y.2.1, y.2.2} = ⊤)
          = (fun y : W × W × W => Submodule.span F {y.1, y.2.1, y.2.2} = ⊤ ∧ lam y.1 = 0)
        from funext (fun y => propext and_comm)]
    exact h
  · -- Proper subspace: pass to `↥Ubar` as the ambient via the injective inclusion triple.
    -- The restricted functional.
    set lam' : (↥Ubar) →ₗ[F] F := lam.comp Ubar.subtype with hlam'
    have hlam'_ne : lam' ≠ 0 := by
      obtain ⟨s, hsU, hsne⟩ := hlamU
      intro hzero
      apply hsne
      have : lam' ⟨s, hsU⟩ = 0 := by rw [hzero]; rfl
      simpa [hlam', LinearMap.comp_apply] using this
    -- the injective inclusion triple `g`.
    set g : (↥Ubar) × (↥Ubar) × (↥Ubar) → W × W × W :=
      fun z => (Ubar.subtype z.1, Ubar.subtype z.2.1, Ubar.subtype z.2.2) with hg
    have hg_inj : Function.Injective g := by
      intro z₁ z₂ h
      have hi := Ubar.injective_subtype
      simp only [hg, Prod.mk.injEq] at h
      exact Prod.ext (hi h.1) (Prod.ext (hi h.2.1) (hi h.2.2))
    -- The two `W³` events, recast as "in image of g ∧ event" (the spanning event forces this).
    have hin : ∀ y : W × W × W, Submodule.span F {y.1, y.2.1, y.2.2} = Ubar → ∃ z, g z = y := by
      intro y hspan
      have hmem : ∀ w ∈ ({y.1, y.2.1, y.2.2} : Set W), w ∈ Ubar := by
        intro w hw
        rw [← hspan]
        exact Submodule.subset_span hw
      refine ⟨(⟨y.1, hmem y.1 (by simp)⟩, ⟨y.2.1, hmem y.2.1 (by simp)⟩,
        ⟨y.2.2, hmem y.2.2 (by simp)⟩), ?_⟩
      simp [hg]
    -- numerator event ↔ (∃z, gz=y) ∧ (lam y.1=0 ∧ span=Ubar)
    have hnumE : (fun y : W × W × W => lam y.1 = 0 ∧ Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)
        = (fun y : W × W × W =>
            (∃ z, g z = y) ∧ (lam y.1 = 0 ∧ Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)) := by
      funext y; apply propext
      exact ⟨fun h => ⟨hin y h.2, h⟩, fun h => h.2⟩
    have hdenE : (fun y : W × W × W => Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)
        = (fun y : W × W × W =>
            (∃ z, g z = y) ∧ (Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)) := by
      funext y; apply propext
      exact ⟨fun h => ⟨hin y h, h⟩, fun h => h.2⟩
    rw [hnumE, hdenE, eventProb_inj_scale g hg_inj, eventProb_inj_scale g hg_inj]
    -- pulled-back events over `(↥Ubar)³`
    have hpull_num : (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
          lam (g z).1 = 0 ∧ Submodule.span F {(g z).1, (g z).2.1, (g z).2.2} = Ubar)
        = (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
            Submodule.span F {z.1, z.2.1, z.2.2} = ⊤ ∧ lam' z.1 = 0) := by
      funext z; apply propext
      rw [hg]
      simp only
      rw [← span_subtype_eq_top_iff Ubar z]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hpull_den : (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
          Submodule.span F {(g z).1, (g z).2.1, (g z).2.2} = Ubar)
        = (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
            Submodule.span F {z.1, z.2.1, z.2.2} = ⊤) := by
      funext z; apply propext
      rw [hg]
      simp only
      rw [← span_subtype_eq_top_iff Ubar z]
    rw [hpull_num, hpull_den]
    -- apply the conditioned-span bound over `↥Ubar`
    have hcond := condSpan_eventProb_triple (F := F) (W := ↥Ubar) hlam'_ne
    calc
      (Fintype.card (↥Ubar × ↥Ubar × ↥Ubar) : ℝ) / (Fintype.card (W × W × W) : ℝ)
          * Probability.eventProb (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
              Submodule.span F {z.1, z.2.1, z.2.2} = ⊤ ∧ lam' z.1 = 0)
        ≤ (Fintype.card (↥Ubar × ↥Ubar × ↥Ubar) : ℝ) / (Fintype.card (W × W × W) : ℝ)
            * ((1 / (Fintype.card F : ℝ)) *
                Probability.eventProb (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
                  Submodule.span F {z.1, z.2.1, z.2.2} = ⊤)) := by
          apply mul_le_mul_of_nonneg_left hcond
          positivity
      _ = (1 / (Fintype.card F : ℝ)) *
            ((Fintype.card (↥Ubar × ↥Ubar × ↥Ubar) : ℝ) / (Fintype.card (W × W × W) : ℝ)
              * Probability.eventProb (fun z : (↥Ubar) × (↥Ubar) × (↥Ubar) =>
                  Submodule.span F {z.1, z.2.1, z.2.2} = ⊤)) := by ring

set_option maxHeartbeats 800000 in
theorem supportedLocalConsistency_perSubspace_caseQuot
    (T : Submodule F H) (dfam : Submodule F H → (H →ₗ[F] F)) (U : Submodule F H)
    (hT0 : ∀ t ∈ T, dfam U t = 0) (hUne : ∃ s ∈ U, dfam U s ≠ 0) :
    Probability.eventProb (fun x : H × H × H => dfam U x.1 = 0 ∧ suppSubspace T x = U)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun x : H × H × H => suppSubspace T x = U) := by
  classical
  have hq0 : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases hTU : T ≤ U
  · -- `T ≤ U`: descend `dfam U` to the quotient and push the event down.
    -- Descent.
    have hle : T ≤ LinearMap.ker (dfam U) := fun t ht => by
      rw [LinearMap.mem_ker]; exact hT0 t ht
    set dbar : (H ⧸ T) →ₗ[F] F := Submodule.liftQ T (dfam U) hle with hdbar
    have hdbar_app : ∀ x : H, dbar (Submodule.Quotient.mk x) = dfam U x := fun x =>
      Submodule.liftQ_apply (p := T) (f := dfam U) (h := hle) x
    -- `dbar` is nonzero.
    have hdbar_ne : dbar ≠ 0 := by
      obtain ⟨s, _hs, hsne⟩ := hUne
      intro hzero
      apply hsne
      have : dbar (Submodule.Quotient.mk s) = 0 := by rw [hzero]; rfl
      rwa [hdbar_app s] at this
    -- Rewrite both events into quotient form.
    set Ubar : Submodule F (H ⧸ T) := Submodule.map T.mkQ U with hUbar
    have hev1 : (fun x : H × H × H => dfam U x.1 = 0 ∧ suppSubspace T x = U)
        = (fun x : H × H × H =>
            dbar (Submodule.Quotient.mk x.1) = 0 ∧
              Submodule.span F
                {Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
                  Submodule.Quotient.mk x.2.2} = Ubar) := by
      funext x
      apply propext
      rw [suppSubspace_eq_iff_quot T U hTU x, ← hdbar_app x.1]
    have hev2 : (fun x : H × H × H => suppSubspace T x = U)
        = (fun x : H × H × H =>
            Submodule.span F
              {Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2.1,
                Submodule.Quotient.mk x.2.2} = Ubar) := by
      funext x
      apply propext
      rw [suppSubspace_eq_iff_quot T U hTU x]
    rw [hev1, hev2]
    rw [eventProb_comp_mkQ3 T (fun y => dbar y.1 = 0 ∧ Submodule.span F {y.1, y.2.1, y.2.2} = Ubar),
      eventProb_comp_mkQ3 T (fun y => Submodule.span F {y.1, y.2.1, y.2.2} = Ubar)]
    -- `dbar` is nonzero on `Ubar = map mkQ U`.
    have hlamU : ∃ s ∈ Ubar, dbar s ≠ 0 := by
      obtain ⟨s, hsU, hsne⟩ := hUne
      refine ⟨Submodule.Quotient.mk s, ?_, ?_⟩
      · exact Submodule.mem_map_of_mem hsU
      · rw [hdbar_app s]; exact hsne
    -- Now an event over `(H ⧸ T)³`; pass to the sub-ambient `↥Ubar`.
    exact caseQuot_quotientReduction hdbar_ne hlamU
  · -- `¬ T ≤ U`: the conditioning event is empty, so both sides vanish.
    have hempty : ∀ x : H × H × H, ¬ (suppSubspace T x = U) := by
      intro x hx
      apply hTU
      rw [← hx]
      exact le_sup_left
    have hRHS : Probability.eventProb (fun x : H × H × H => suppSubspace T x = U) = 0 := by
      rw [show (fun x : H × H × H => suppSubspace T x = U)
            = (fun _ : H × H × H => False) from
            funext (fun x => propext ⟨fun h => (hempty x h).elim, fun h => h.elim⟩)]
      exact Probability.eventProb_false
    rw [hRHS, mul_zero]
    refine le_trans (Probability.eventProb_mono ?_) (le_of_eq Probability.eventProb_false)
    intro x hx
    exact (hempty x hx.2).elim

end

end SamplerGeometry
end UniqueGames.ConstantRegime
