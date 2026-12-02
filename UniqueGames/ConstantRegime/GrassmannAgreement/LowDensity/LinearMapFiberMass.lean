import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.ExplainerMoments
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Uniform fibers of finite surjective linear maps

The explainer-moment identities need the finite count that a uniform global linear functional
restricts to any fixed local functional with probability `1 / |local functionals|`.  This file
first proves the general finite linear-map fiber statement, then specializes it to Grassmann
restriction maps.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/-- Uniform fiber mass for a surjective finite linear map. -/
theorem avg_linearMap_eq_value_of_surjective
    {K V W : Type*}
    [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (w : W) :
    Probability.avg (fun v : V => if f v = w then (1 : ℝ) else 0) =
      1 / (Fintype.card W : ℝ) := by
  classical
  have : Nonempty V := ⟨0⟩
  have : Nonempty W := ⟨0⟩
  rcases hf w with ⟨a, ha⟩
  let fiberEquivKer : {v : V // f v = w} ≃ LinearMap.ker f :=
  {
    toFun v :=
      ⟨v.1 - a, by
        rw [LinearMap.mem_ker, map_sub, v.2, ha, sub_self]⟩
    invFun u :=
      ⟨u.1 + a, by
        have hu : f u.1 = 0 := by
          exact LinearMap.mem_ker.mp u.2
        rw [map_add, hu, ha, zero_add]⟩
    left_inv v := by
      ext
      simp
    right_inv u := by
      ext
      simp
  }
  have hfilter :
      ((Finset.univ : Finset V).filter (fun v : V => f v = w)).card =
        Fintype.card (LinearMap.ker f) := by
    rw [← Fintype.card_subtype (p := fun v : V => f v = w)]
    exact Fintype.card_congr fiberEquivKer
  have hquot :
      Nat.card (V ⧸ LinearMap.ker f) = Fintype.card W := by
    calc
      Nat.card (V ⧸ LinearMap.ker f)
          = Nat.card W := Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
      _ = Fintype.card W := Nat.card_eq_fintype_card (α := W)
  have hcard :
      Fintype.card V = Fintype.card (LinearMap.ker f) * Fintype.card W := by
    have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
    rw [Nat.card_eq_fintype_card (α := V),
      Nat.card_eq_fintype_card (α := LinearMap.ker f), hquot] at h
    exact h
  have hW_ne : (Fintype.card W : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card W ≠ 0)
  have hker_ne : (Fintype.card (LinearMap.ker f) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LinearMap.ker f) ≠ 0)
  have : Nonempty {v : V // f v = 0} := ⟨⟨0, by simp⟩⟩
  have hfiber_ne : (Fintype.card {v : V // f v = 0} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card {v : V // f v = 0} ≠ 0)
  rw [Probability.avg_dite_indicator (P := fun v : V => f v = w), hfilter]
  rw [hcard]
  norm_num [Nat.cast_mul]
  field_simp [hW_ne, hker_ne, hfiber_ne]

/--
A uniform global functional restricts to any fixed local functional on a Grassmann patch with
mass `1 / |local functionals|`.
-/
theorem grassmann_globalRestrict_fiberMass_eq_inv_card
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [Fintype V] [Fintype 𝔽]
    {k : ℕ} (P : GrassmannSubspace 𝔽 V k)
    [DecidableEq (GrassmannFunctional 𝔽 V P)]
    (φ : GrassmannFunctional 𝔽 V P) :
    Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
      if GrassmannFunctional.globalRestrict ell P = φ then (1 : ℝ) else 0) =
        1 / (Fintype.card (GrassmannFunctional 𝔽 V P) : ℝ) := by
  classical
  let restrictMap : (V →ₗ[𝔽] 𝔽) →ₗ[𝔽] GrassmannFunctional 𝔽 V P :=
    (P : Submodule 𝔽 V).dualRestrict
  have hsurj : Function.Surjective restrictMap :=
    Subspace.dualRestrict_surjective (W := (P : Submodule 𝔽 V))
  have hbase :=
    avg_linearMap_eq_value_of_surjective restrictMap hsurj φ
  have hrestrict :
      ∀ ell : V →ₗ[𝔽] 𝔽,
        restrictMap ell = GrassmannFunctional.globalRestrict ell P := by
    intro ell
    ext x
    rw [Submodule.dualRestrict_apply]
    rfl
  calc
    Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
        if GrassmannFunctional.globalRestrict ell P = φ then (1 : ℝ) else 0)
        = Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
            if restrictMap ell = φ then (1 : ℝ) else 0) := by
          apply Probability.avg_eq_of_const
          intro ell
          rw [hrestrict ell]
    _ = 1 / (Fintype.card (GrassmannFunctional 𝔽 V P) : ℝ) := hbase

/-- Restricting a global functional to a smaller face agrees with direct global restriction. -/
theorem grassmann_restrict_globalRestrict
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ} {S : GrassmannSubspace 𝔽 V r} {P : GrassmannSubspace 𝔽 V k}
    (hSP : GrassmannContains 𝔽 V S P) (ell : V →ₗ[𝔽] 𝔽) :
    GrassmannFunctional.restrict hSP (GrassmannFunctional.globalRestrict ell P) =
      GrassmannFunctional.globalRestrict ell S := by
  ext x
  rfl

/-- A global functional explains a patch when its restriction equals the patch label. -/
def grassmannGlobalExplainsPatch
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {k : ℕ}
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    (ell : V →ₗ[𝔽] 𝔽) (P : GrassmannSubspace 𝔽 V k) : Prop :=
  GrassmannFunctional.globalRestrict ell P = f P

/-- Uniform patch mass explained by one global functional. -/
def grassmannGlobalExplainerPatchMass
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {k : ℕ} [Fintype (GrassmannSubspace 𝔽 V k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)]
    (ell : V →ₗ[𝔽] 𝔽) : ℝ :=
  by
    classical
    exact finitePredicateMass (fun P : GrassmannSubspace 𝔽 V k =>
      grassmannGlobalExplainsPatch f ell P)

/--
First concrete explainer moment.  Once the local functional space cardinal is known uniformly in
`P`, the average patch mass explained by a uniform global functional is that inverse cardinal.
-/
theorem grassmann_avg_globalExplainerPatchMass_eq_of_localCard
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [Fintype V] [Fintype 𝔽]
    {k : ℕ} [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    (q : ℝ)
    (hcard :
      ∀ P : GrassmannSubspace 𝔽 V k,
        1 / (Fintype.card (GrassmannFunctional 𝔽 V P) : ℝ) = q) :
    Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 => grassmannGlobalExplainerPatchMass f ell) = q := by
  classical
  have : Nonempty (V →ₗ[𝔽] 𝔽) := ⟨0⟩
  let Explained : (V →ₗ[𝔽] 𝔽) → GrassmannSubspace 𝔽 V k → Prop :=
    fun ell P => grassmannGlobalExplainsPatch f ell P
  have hpoint :
      ∀ P : GrassmannSubspace 𝔽 V k,
        Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
          if Explained ell P then (1 : ℝ) else 0) = q := by
    intro P
    have hfiber := grassmann_globalRestrict_fiberMass_eq_inv_card P (f P)
    calc
      Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
          if Explained ell P then (1 : ℝ) else 0)
          = Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
              if GrassmannFunctional.globalRestrict ell P = f P then (1 : ℝ) else 0) := by
            apply Probability.avg_eq_of_const
            intro ell
            by_cases h : GrassmannFunctional.globalRestrict ell P = f P
            · simp [Explained, grassmannGlobalExplainsPatch, h]
            · simp [Explained, grassmannGlobalExplainsPatch, h]
      _ = q := hfiber.trans (hcard P)
  have hmoment :=
    avg_labelExplainedMass_eq_of_pointwise_label_avg
      (Label := V →ₗ[𝔽] 𝔽) (Ω := GrassmannSubspace 𝔽 V k)
      Explained q hpoint
  simpa [grassmannGlobalExplainerPatchMass, labelExplainedMass, Explained] using hmoment

/-- A global functional explains both endpoints of a concrete adjacent pair. -/
def grassmannGlobalExplainsAdjacentPair
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (ell : V →ₗ[𝔽] 𝔽) (a : GrassmannAdjacentPair 𝔽 V r k) : Prop :=
  GrassmannFunctional.globalRestrict ell a.left = g a.left ∧
    GrassmannFunctional.globalRestrict ell a.right = g a.right

/-- Uniform global-label mass explaining both endpoints of one adjacent pair. -/
def grassmannAdjacentPairExplainerMass
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ} [Fintype (V →ₗ[𝔽] 𝔽)]
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (a : GrassmannAdjacentPair 𝔽 V r k)
    [DecidableEq (GrassmannFunctional 𝔽 V a.left)]
    [DecidableEq (GrassmannFunctional 𝔽 V a.right)] : ℝ :=
  by
    classical
    exact Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
      if grassmannGlobalExplainsAdjacentPair g ell a then (1 : ℝ) else 0)

/--
Pointwise edge explainer count.  If the two endpoint labels of an adjacent pair are restrictions
of one functional on the span, then the mass of global labels explaining both endpoints is the
inverse number of span functionals.
-/
theorem grassmann_adjacentPairExplainerMass_eq_spanFiberMass
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [Fintype V] [Fintype 𝔽]
    {r k : ℕ}
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (a : GrassmannAdjacentPair 𝔽 V r k)
    [DecidableEq (GrassmannFunctional 𝔽 V a.left)]
    [DecidableEq (GrassmannFunctional 𝔽 V a.right)]
    [DecidableEq (GrassmannFunctional 𝔽 V a.span)]
    (φ : GrassmannFunctional 𝔽 V a.span)
    (hleft : GrassmannFunctional.restrict a.left_le_span φ = g a.left)
    (hright : GrassmannFunctional.restrict a.right_le_span φ = g a.right) :
    grassmannAdjacentPairExplainerMass g a =
      1 / (Fintype.card (GrassmannFunctional 𝔽 V a.span) : ℝ) := by
  classical
  unfold grassmannAdjacentPairExplainerMass
  have hfiber := grassmann_globalRestrict_fiberMass_eq_inv_card a.span φ
  have hindicator :
      Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
        if grassmannGlobalExplainsAdjacentPair g ell a then (1 : ℝ) else 0) =
        Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
          if GrassmannFunctional.globalRestrict ell a.span = φ then (1 : ℝ) else 0) := by
    apply Probability.avg_eq_of_const
    intro ell
    by_cases hspan : GrassmannFunctional.globalRestrict ell a.span = φ
    · have hL :
          GrassmannFunctional.globalRestrict ell a.left = g a.left := by
        rw [← hleft, ← hspan]
        rw [grassmann_restrict_globalRestrict]
      have hR :
          GrassmannFunctional.globalRestrict ell a.right = g a.right := by
        rw [← hright, ← hspan]
        rw [grassmann_restrict_globalRestrict]
      simp [grassmannGlobalExplainsAdjacentPair, hspan, hL, hR]
    · have hpair_not : ¬ grassmannGlobalExplainsAdjacentPair g ell a := by
        intro hpair
        have hS :
            GrassmannFunctional.restrict a.left_le_span φ =
              GrassmannFunctional.globalRestrict ell a.left :=
          hleft.trans hpair.1.symm
        have hT :
            GrassmannFunctional.restrict a.right_le_span φ =
              GrassmannFunctional.globalRestrict ell a.right :=
          hright.trans hpair.2.symm
        have hφ :
            φ = GrassmannFunctional.globalRestrict ell a.span :=
          GrassmannFunctional.eq_globalRestrict_of_eq_on_sup
            a.left_le_span a.right_le_span a.span_eq_sup φ ell hS hT
        exact hspan hφ.symm
      by_cases hpair : grassmannGlobalExplainsAdjacentPair g ell a
      · exact False.elim (hpair_not hpair)
      · simp [hspan, hpair]
  exact hindicator.trans hfiber

/-- An adjacent pair is span-compatible if its two endpoint labels come from one span label. -/
def grassmannAdjacentPairSpanCompatible
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (a : GrassmannAdjacentPair 𝔽 V r k) : Prop :=
  ∃ φ : GrassmannFunctional 𝔽 V a.span,
    GrassmannFunctional.restrict a.left_le_span φ = g a.left ∧
      GrassmannFunctional.restrict a.right_le_span φ = g a.right

/-- Uniform adjacent-pair mass of the span-compatible event. -/
def grassmannAdjacentPairSpanCompatibleMass
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ} [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S) : ℝ :=
  by
    classical
    exact finitePredicateMass (fun a : GrassmannAdjacentPair 𝔽 V r k =>
      grassmannAdjacentPairSpanCompatible g a)

/-- Uniform adjacent-pair mass explained by one global functional. -/
def grassmannGlobalExplainerAdjacentPairMass
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ} [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (ell : V →ₗ[𝔽] 𝔽) : ℝ :=
  by
    classical
    exact finitePredicateMass (fun a : GrassmannAdjacentPair 𝔽 V r k =>
      grassmannGlobalExplainsAdjacentPair g ell a)

/--
Second concrete explainer moment, in cardinal-parameter form.  If every adjacent pair has the
same inverse span-functional cardinal `q`, then the average over global labels of their
adjacent-pair explanation mass is `q` times the mass of span-compatible pairs.
-/
theorem grassmann_avg_globalExplainerAdjacentPairMass_eq_spanCompatibleMass_mul
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [Fintype V] [Fintype 𝔽]
    {r k : ℕ}
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidableEq (GrassmannFunctional 𝔽 V a.left)]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidableEq (GrassmannFunctional 𝔽 V a.right)]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidableEq (GrassmannFunctional 𝔽 V a.span)]
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (q : ℝ)
    (hcard :
      ∀ a : GrassmannAdjacentPair 𝔽 V r k,
        1 / (Fintype.card (GrassmannFunctional 𝔽 V a.span) : ℝ) = q) :
    Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
        grassmannGlobalExplainerAdjacentPairMass (k := k) g ell) =
      q * grassmannAdjacentPairSpanCompatibleMass (k := k) g := by
  classical
  have : Nonempty (V →ₗ[𝔽] 𝔽) := ⟨0⟩
  let AdjPair := GrassmannAdjacentPair 𝔽 V r k
  let Explained : (V →ₗ[𝔽] 𝔽) → AdjPair → Prop :=
    fun ell a => grassmannGlobalExplainsAdjacentPair g ell a
  let Good : AdjPair → Prop :=
    fun a => grassmannAdjacentPairSpanCompatible g a
  have hpoint :
      ∀ a : AdjPair, Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
        if Explained ell a then (1 : ℝ) else 0) =
          if Good a then q else 0 := by
    intro a
    by_cases hgood : Good a
    · have hgood_prop : Good a := hgood
      rcases hgood with ⟨φ, hleft, hright⟩
      have hmass :=
        grassmann_adjacentPairExplainerMass_eq_spanFiberMass g a φ hleft hright
      calc
        Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
            if Explained ell a then (1 : ℝ) else 0)
            = grassmannAdjacentPairExplainerMass g a := by
              unfold grassmannAdjacentPairExplainerMass
              apply Probability.avg_eq_of_const
              intro ell
              by_cases h : Explained ell a
              · simp [Explained, h]
              · simp [Explained, h]
        _ = q := hmass.trans (hcard a)
        _ = if Good a then q else 0 := by simp [hgood_prop]
    · have hnone : ∀ ell : V →ₗ[𝔽] 𝔽, ¬ Explained ell a := by
        intro ell hpair
        apply hgood
        refine ⟨GrassmannFunctional.globalRestrict ell a.span, ?_, ?_⟩
        · rw [grassmann_restrict_globalRestrict]
          exact hpair.1
        · rw [grassmann_restrict_globalRestrict]
          exact hpair.2
      calc
        Probability.avg (fun ell : V →ₗ[𝔽] 𝔽 =>
            if Explained ell a then (1 : ℝ) else 0)
            = Probability.avg (fun _ell : V →ₗ[𝔽] 𝔽 => (0 : ℝ)) := by
              apply Probability.avg_eq_of_const
              intro ell
              simp [hnone ell]
        _ = 0 := Probability.avg_const 0
        _ = if Good a then q else 0 := by simp [hgood]
  have hmoment :=
    avg_labelExplainedMass_eq_weighted_eventMass_of_pointwise_label_avg
      (Label := V →ₗ[𝔽] 𝔽) (Ω := AdjPair)
      Explained Good q hpoint
  simpa [grassmannGlobalExplainerAdjacentPairMass, grassmannAdjacentPairSpanCompatibleMass,
    labelExplainedMass, finitePredicateMass, Explained, Good]
    using hmoment

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
