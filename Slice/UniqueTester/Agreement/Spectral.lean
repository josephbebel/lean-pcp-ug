import Mathlib.Tactic
import Probability.Average.Basic
import Probability.Average.OnFinset
open Finset

/-!
# Spectral agreement decoding (finite-type Poincaré interface)

This file isolates the core “spectral forcing” step behind the agreement/decoding
route that bypasses the `SB ⇒ quadratic bump` bottleneck.

We work on a finite state space `X` with a chosen edge sampler `E : Finset (X × X)`
(think: a constant-gap slice-noise kernel, or a fixed-intersection Johnson relation),
and assume a **Poincaré inequality** for `E`.

From a label-valued function `a : X → Label`, if the **edge disagreement**
`Pr_{(x,y)∼E}[a x ≠ a y]` is small, Poincaré implies the label distribution is
concentrated on a single label. This yields a canonical decoder by taking the
most frequent label.

This file is intentionally abstract: it is the interface needed to plug in a
constant-gap slice kernel later, without invoking bump/junta technology.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]

/-! ## Basic averages and quadratic forms -/

/-- The uniform mass of a label `a : X → Label` at value `lab`. -/
def labelMass (a : X → Label) (lab : Label) : ℝ :=
  avg (fun x : X => if a x = lab then (1 : ℝ) else 0)

/-- The uniform “variance” functional `Var(f) = E[f^2] - (E[f])^2`. -/
def var (f : X → ℝ) : ℝ :=
  avg (fun x : X => (f x) ^ 2) - (avg f) ^ 2

/-- The (uniform) edge average with respect to a finset of directed edges. -/
def edgeAvg (E : Finset (X × X)) (g : X × X → ℝ) : ℝ :=
  avgOn E g

/-- Dirichlet form induced by a directed edge sampler `E`, using the quadratic energy. -/
def dirichlet_energy (E : Finset (X × X)) (f : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * edgeAvg (X := X) E (fun xy => (f xy.1 - f xy.2) ^ 2)

/-- Edge disagreement probability for a label function, under uniform sampling from `E`. -/
def edgeDisagree (E : Finset (X × X)) (a : X → Label) : ℝ :=
  edgeAvg (X := X) E (fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1)

omit [DecidableEq X] [Fintype Label] [Nonempty Label] in
lemma labelMass_nonneg (a : X → Label) (lab : Label) : 0 ≤ labelMass (X := X) a lab := by
  classical
  dsimp [labelMass]
  exact avg_nonneg (α := X) (f := fun x : X => if a x = lab then (1 : ℝ) else 0) (by
    intro x
    by_cases h : a x = lab <;> simp [h])

omit [DecidableEq X] [Nonempty Label] in
lemma sum_labelMass_eq_one (a : X → Label) :
    (∑ lab : Label, labelMass (X := X) a lab) = 1 := by
  classical
  -- Swap the order of summation; for each `x`, exactly one label contributes.
  unfold labelMass Probability.avg
  have h_inner : ∀ x : X,
      (∑ lab : Label, (if a x = lab then (1 : ℝ) else 0)) = 1 := by
    intro x
    have :
        (∑ lab : Label, (if a x = lab then (1 : ℝ) else 0))
          =
        (Finset.card ((Finset.univ : Finset Label).filter (fun lab => a x = lab)) : ℝ) := by
      simpa using
        (Finset.sum_boole (s := (Finset.univ : Finset Label)) (p := fun lab : Label => a x = lab))
    -- The filter is `{a x}`.
    have hfilter :
        (Finset.univ.filter (fun lab : Label => a x = lab)) = ({a x} : Finset Label) := by
      ext lab
      by_cases h : a x = lab <;> simp [h, eq_comm]
    simp [this, hfilter]
  calc
    (∑ lab : Label, (Finset.univ.sum fun x : X => if a x = lab then (1 : ℝ) else 0) / (Fintype.card X : ℝ))
        = ((∑ lab : Label, Finset.univ.sum fun x : X => if a x = lab then (1 : ℝ) else 0)
              / (Fintype.card X : ℝ)) := by
            simp [div_eq_mul_inv, Finset.sum_mul]
    _ = ((Finset.univ.sum fun x : X => ∑ lab : Label, (if a x = lab then (1 : ℝ) else 0))
              / (Fintype.card X : ℝ)) := by
            have hswap :
                (∑ lab : Label, Finset.univ.sum fun x : X => if a x = lab then (1 : ℝ) else 0)
                  =
                (Finset.univ.sum fun x : X => ∑ lab : Label, (if a x = lab then (1 : ℝ) else 0)) := by
              simpa using
                (Finset.sum_comm (s := (Finset.univ : Finset Label)) (t := (Finset.univ : Finset X))
                  (f := fun lab x => (if a x = lab then (1 : ℝ) else 0)))
            exact congrArg (fun z => z / (Fintype.card X : ℝ)) hswap
    _ = ((Finset.univ.sum fun _x : X => (1 : ℝ)) / (Fintype.card X : ℝ)) := by
            apply congrArg (fun z => z / (Fintype.card X : ℝ))
            apply Finset.sum_congr rfl
            intro x _hx
            simp [h_inner x]
    _ = 1 := by
            -- `∑ 1 = |X|` so `|X|/|X| = 1`.
            have hcard : (Fintype.card X : ℝ) ≠ 0 := by
              have : 0 < Fintype.card X := Fintype.card_pos
              exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
            simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-! ## Argmax decoder for `labelMass` -/

noncomputable def argmaxLabelMass (a : X → Label) : Label :=
  Classical.choose <|
    Finset.exists_max_image
      (s := (Finset.univ : Finset Label))
      (f := fun lab => labelMass (X := X) a lab)
      (by simp)

omit [DecidableEq X] [Nonempty X] in
lemma labelMass_le_argmaxLabelMass (a : X → Label) (lab : Label) :
    labelMass (X := X) a lab ≤ labelMass (X := X) a (argmaxLabelMass (X := X) a) := by
  classical
  obtain ⟨_hmem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ : Finset Label))
        (f := fun lab => labelMass (X := X) a lab)
        (by simp)
  have hlab : lab ∈ (Finset.univ : Finset Label) := by simp
  exact hmax lab hlab

/-! ## Indicator algebra on edges -/

omit [Fintype X] [Nonempty X] [Nonempty Label] in
lemma energy_indicator_sum_eq_edgeDisagree
    (E : Finset (X × X)) (a : X → Label) :
    (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0))
      =
    edgeDisagree (X := X) E a := by
  classical
  -- Pointwise identity: sum of squared differences of label-indicators is `0` (agree) or `2` (disagree).
  have hpoint :
      ∀ xy : X × X,
        (∑ lab : Label,
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2)
          =
        (if a xy.1 = a xy.2 then (0 : ℝ) else 2) := by
    intro xy
    by_cases h : a xy.1 = a xy.2
    · -- rewrite so both sides use the same label, then simplify.
      rw [h]
      simp
    · -- If the labels differ, exactly two summands contribute.
      have hterm :
          ∀ lab : Label,
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2
              =
            (if lab = a xy.1 then (1 : ℝ) else 0) + (if lab = a xy.2 then (1 : ℝ) else 0) := by
        intro lab
        by_cases hlab1 : lab = a xy.1
        · subst hlab1
          have h21 : a xy.2 ≠ a xy.1 := by simpa [eq_comm] using h
          simp [h, h21]
        · by_cases hlab2 : lab = a xy.2
          · subst hlab2
            have h12 : a xy.1 ≠ a xy.2 := h
            have h21 : a xy.2 ≠ a xy.1 := by simpa [eq_comm] using h
            simp [h12, h21]
          · have h1 : a xy.1 ≠ lab := by simpa [eq_comm] using hlab1
            have h2 : a xy.2 ≠ lab := by simpa [eq_comm] using hlab2
            simp [h1, h2, hlab1, hlab2]
      have hsum_singleton : ∀ (t : Label),
          (∑ lab : Label, (if lab = t then (1 : ℝ) else 0)) = 1 := by
        intro t
        have :
            (∑ lab : Label, (if lab = t then (1 : ℝ) else 0))
              =
            (Finset.card ((Finset.univ : Finset Label).filter (fun lab : Label => lab = t)) : ℝ) := by
          simpa using
            (Finset.sum_boole (s := (Finset.univ : Finset Label)) (p := fun lab : Label => lab = t))
        have hfilter :
            (Finset.univ.filter (fun lab : Label => lab = t)) = ({t} : Finset Label) := by
          ext lab
          by_cases hlab : lab = t <;> simp [hlab]
        simp [this, hfilter]
      calc
        (∑ lab : Label,
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2)
            =
            ∑ lab : Label, ((if lab = a xy.1 then (1 : ℝ) else 0) + (if lab = a xy.2 then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro lab _hlab
              simp [hterm lab]
        _ = (∑ lab : Label, (if lab = a xy.1 then (1 : ℝ) else 0))
              + (∑ lab : Label, (if lab = a xy.2 then (1 : ℝ) else 0)) := by
              simp [Finset.sum_add_distrib]
        _ = 2 := by
              have : (1 : ℝ) + 1 = (2 : ℝ) := by norm_num
              simp [hsum_singleton, this]
        _ = (if a xy.1 = a xy.2 then (0 : ℝ) else 2) := by
              simp [h]

  by_cases hE0 : E.card = 0
  · -- both sides are `0` by the `avgOn` empty convention.
    simp [dirichlet_energy, edgeDisagree, edgeAvg, Probability.avgOn, hE0]
  · have hE : E.card ≠ 0 := by exact hE0
    have hE' : (E.card : ℝ) ≠ 0 := by exact_mod_cast hE
    -- Expand both sides as `sum / card` and use finite Fubini with the pointwise identity.
    unfold dirichlet_energy edgeDisagree edgeAvg
    have hswap :
        (∑ lab : Label,
            E.sum (fun xy =>
              ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2))
          =
        E.sum (fun xy =>
          ∑ lab : Label,
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2) := by
      simpa using
        (Finset.sum_comm (s := (Finset.univ : Finset Label)) (t := E)
          (f := fun lab xy =>
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2))
    calc
      (∑ lab : Label,
          (1 / 2 : ℝ) * avgOn E (fun xy =>
            ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2))
          =
        (1 / 2 : ℝ) * (∑ lab : Label, avgOn E (fun xy =>
          ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2)) := by
            -- factor out the constant `1/2`
            simp [Finset.mul_sum]
      _ = (1 / 2 : ℝ) *
          ((∑ lab : Label,
              E.sum (fun xy =>
                ((if a xy.1 = lab then (1 : ℝ) else 0) - (if a xy.2 = lab then (1 : ℝ) else 0)) ^ 2))
            / (E.card : ℝ)) := by
            -- rewrite each `avgOn` as `sum/card`, then factor out the common denominator
            simp [avgOn_eq_sum_div (s := E) (hs := hE), div_eq_mul_inv, Finset.sum_mul]
      _ = (1 / 2 : ℝ) *
          (E.sum (fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 2) / (E.card : ℝ)) := by
            -- swap sums and apply the pointwise identity
            simp [hswap, hpoint]
      _ = (E.sum (fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1) / (E.card : ℝ)) := by
            -- expand the scalar and simplify pointwise (`(1/2) * 2 = 1`)
            let g : X × X → ℝ := fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 2
            let m : X × X → ℝ := fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1
            have hmul :
                ((1 / 2 : ℝ) * E.sum g) / (E.card : ℝ) = (E.sum (fun xy => (1 / 2 : ℝ) * g xy)) / (E.card : ℝ) := by
              -- move scalar inside `sum`
              refine congrArg (fun t => t / (E.card : ℝ)) ?_
              simpa using (Finset.mul_sum (s := E) (f := g) (1 / 2 : ℝ))
            have hsimp :
                E.sum (fun xy => (1 / 2 : ℝ) * g xy) = E.sum m := by
              refine Finset.sum_congr rfl ?_
              intro xy _hxy
              by_cases hxy : a xy.1 = a xy.2 <;> simp [g, m, hxy]
            calc
              (1 / 2 : ℝ) * (E.sum g / (E.card : ℝ))
                  = ((1 / 2 : ℝ) * E.sum g) / (E.card : ℝ) := by
                      simp [mul_div_assoc]
              _ = (E.sum (fun xy => (1 / 2 : ℝ) * g xy)) / (E.card : ℝ) := by
                      exact hmul
              _ = (E.sum m) / (E.card : ℝ) := by
                      simpa using congrArg (fun t => t / (E.card : ℝ)) hsimp
              _ = (E.sum (fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1)) / (E.card : ℝ) := by
                      rfl
      _ = avgOn E (fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1) := by
            symm
            simp [avgOn_eq_sum_div (s := E) (f := fun xy => if a xy.1 = a xy.2 then (0 : ℝ) else 1) hE]

/-! ## The spectral forcing lemma (assumes a Poincaré inequality) -/

/-- A Poincaré inequality for a directed edge sampler `E`. -/
def Poincare (E : Finset (X × X)) (γ : ℝ) : Prop :=
  ∀ f : X → ℝ, dirichlet_energy (X := X) E f ≥ γ * var (X := X) f

lemma one_sub_mass_le_edgeDisagree_div_poincare
    {E : Finset (X × X)} {γ : ℝ} (hγ : 0 < γ)
    (hP : Poincare (X := X) E γ)
    (a : X → Label) :
    1 - labelMass (X := X) a (argmaxLabelMass (X := X) a)
      ≤
    edgeDisagree (X := X) E a / γ := by
  classical
  -- Let `p_lab` be the mass of label `lab`.
  let p : Label → ℝ := fun lab => labelMass (X := X) a lab
  have hp_nonneg : ∀ lab, 0 ≤ p lab := by
    intro lab
    simpa [p] using labelMass_nonneg (X := X) (Label := Label) a lab
  have hp_sum : (∑ lab : Label, p lab) = 1 := by
    simpa [p] using sum_labelMass_eq_one (X := X) (Label := Label) a

  -- Edge disagreement dominates the sum of Dirichlet energies of the label indicators.
  have hE :
      edgeDisagree (X := X) E a
        =
      (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0)) := by
    symm
    simpa using (energy_indicator_sum_eq_edgeDisagree (X := X) (Label := Label) E a)

  -- Apply Poincaré to each indicator and sum.
  have hsum_energy :
      (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0))
        ≥
      γ * (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0)) := by
    -- Sum `γ * var ≤ energy` termwise.
    have hsum_le :
        (∑ lab : Label, γ * var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
          ≤
        (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum ?_
      intro lab _hlab
      -- `hP` gives `energy ≥ γ * var`, i.e. `γ * var ≤ energy`.
      simpa [Poincare] using hP (fun x => if a x = lab then (1 : ℝ) else 0)
    have hmul :
        (∑ lab : Label, γ * var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
          =
        γ * (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0)) := by
      -- `γ * (∑ var) = ∑ (γ * var)`.
      simpa using
        (Finset.mul_sum (s := (Finset.univ : Finset Label))
          (f := fun lab : Label => var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
          γ).symm
    -- Repackage.
    have : γ * (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
        ≤ (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0)) := by
      simpa [hmul] using hsum_le
    linarith

  -- Compute the sum of variances in terms of the masses `p lab`.
  have hvar_indicator :
      ∀ lab : Label,
        var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0) = p lab - (p lab) ^ 2 := by
    intro lab
    -- `E[h^2] = E[h]` since `h ∈ {0,1}`.
    have hsquare :
        (avg fun x : X => ((if a x = lab then (1 : ℝ) else 0) : ℝ) ^ 2)
          =
        avg (fun x : X => if a x = lab then (1 : ℝ) else 0) := by
      refine congrArg (fun z => avg (α := X) z) ?_
      funext x
      by_cases h : a x = lab <;> simp [h]
    unfold var
    rw [hsquare]
    simp [p, labelMass, sub_eq_add_neg, pow_two]

  have hsum_var :
      (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
        =
      1 - (∑ lab : Label, (p lab) ^ 2) := by
    calc
      (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
          = ∑ lab : Label, (p lab - (p lab) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro lab _hlab
              simp [hvar_indicator lab]
      _ = (∑ lab : Label, p lab) - (∑ lab : Label, (p lab) ^ 2) := by
              simp [Finset.sum_sub_distrib]
      _ = 1 - (∑ lab : Label, (p lab) ^ 2) := by
              simp [hp_sum]

  -- Now: `edgeDisagree ≥ γ * (1 - ∑ p^2)`, hence `1 - p_max ≤ edgeDisagree/γ`.
  have hgap :
      1 - (∑ lab : Label, (p lab) ^ 2) ≤ edgeDisagree (X := X) E a / γ := by
    have hγsum :
        γ * (∑ lab : Label, var (X := X) (fun x => if a x = lab then (1 : ℝ) else 0))
          ≤
        (∑ lab : Label, dirichlet_energy (X := X) E (fun x => if a x = lab then (1 : ℝ) else 0)) := by
      linarith [hsum_energy]
    have hmain : γ * (1 - (∑ lab : Label, (p lab) ^ 2)) ≤ edgeDisagree (X := X) E a := by
      simpa [hE, hsum_var] using hγsum
    -- Divide by `γ > 0`.
    exact (le_div_iff₀ hγ).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

  -- Finally, compare `p_max` against `∑ p^2`.
  have hsum_sq_le_max :
      (∑ lab : Label, (p lab) ^ 2) ≤ p (argmaxLabelMass (X := X) a) := by
    -- Pointwise: `p_lab^2 ≤ p_lab * p_max` since `p_lab ≤ p_max` and `p_lab ≥ 0`.
    have hterm :
        ∀ lab : Label, (p lab) ^ 2 ≤ p lab * p (argmaxLabelMass (X := X) a) := by
      intro lab
      have hle : p lab ≤ p (argmaxLabelMass (X := X) a) := by
        simpa [p] using labelMass_le_argmaxLabelMass (X := X) (Label := Label) a lab
      have hnonneg : 0 ≤ p lab := hp_nonneg lab
      have hmul := mul_le_mul_of_nonneg_left hle hnonneg
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hsum_le :
        (∑ lab : Label, (p lab) ^ 2)
          ≤
        ∑ lab : Label, p lab * p (argmaxLabelMass (X := X) a) := by
      refine Finset.sum_le_sum ?_
      intro lab _hlab
      exact hterm lab
    have hfactor :
        (∑ lab : Label, p lab * p (argmaxLabelMass (X := X) a))
          =
        (∑ lab : Label, p lab) * p (argmaxLabelMass (X := X) a) := by
      simpa using
        (Finset.sum_mul (s := (Finset.univ : Finset Label)) (f := p) (p (argmaxLabelMass (X := X) a))).symm
    calc
      (∑ lab : Label, (p lab) ^ 2)
          ≤ ∑ lab : Label, p lab * p (argmaxLabelMass (X := X) a) := hsum_le
      _ = (∑ lab : Label, p lab) * p (argmaxLabelMass (X := X) a) := hfactor
      _ = p (argmaxLabelMass (X := X) a) := by simp [hp_sum]

  have hmax :
      1 - p (argmaxLabelMass (X := X) a) ≤ 1 - (∑ lab : Label, (p lab) ^ 2) := by
    have := sub_le_sub_left hsum_sq_le_max 1
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

  -- Combine.
  simpa [p] using le_trans hmax hgap

end

end

end Slice.UniqueTester
