import UniqueGames.LongCode.CosetAveraging
import UniqueGames.Walk.EqualityTest
import Mathlib.Tactic.Ring
import Probability.Average.Lemmas

/-!
# Coset rounding lemma

This file proves the standard rounding-on-cosets inequality used in decoding arguments.

For a labeling `F : G → S` and a subgroup `R ≤ G`, we choose for each coset `q : G ⧸ R` a label
`g q : S` maximizing the fiber density on that coset. Then

`Pr[F(x) ≠ g(x mod R)] ≤ ∑ a, ‖f_a - P_R f_a‖₂²`,

where `f_a` is the fiber indicator and `P_R` is conditional expectation onto `R`-cosets.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section

variable {G S : Type*} [AddCommGroup G] [Fintype G]
variable [Fintype S] [DecidableEq S]
variable (R : AddSubgroup G) (F : G → S)

local notation "Q" => G ⧸ R

-- Instances on `R` as a subtype.
local instance : DecidablePred (fun x : G => x ∈ R) := Classical.decPred _
local instance : Fintype R := by
  classical
  infer_instance

/-- Conditional expectation onto `R`-cosets: `(P_R f)(x) = E_{z∈R} f(x+z)`. -/
noncomputable def P_R (f : G → ℝ) (x : G) : ℝ :=
  avg (fun z : R => f (x + z))

/-- The density `p_{q,a}` of the fiber `F⁻¹(a)` on the coset `q`, computed as an average over the
translates `repr q + z`, `z ∈ R`, of the chosen representative `repr q`. -/
noncomputable def cosetProb (q : Q) (a : S) : ℝ :=
  avg (fun z : R => fiberIndicator F a (repr (R := R) q + z))

/-- `g` picks on each coset `q` a value `g q` of maximal fiber density `p_{q,a}`. -/
def IsArgmaxOnCoset (g : Q → S) : Prop :=
  ∀ q a, cosetProb (R := R) (F := F) q a ≤ cosetProb (R := R) (F := F) q (g q)

omit [Fintype S] in
lemma P_R_fiberIndicator_eq_cosetProb (q : Q) (a : S) (z₀ : R) :
    P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z₀)
      =
    cosetProb (R := R) (F := F) q a := by
  classical
  unfold P_R cosetProb
  simp [Boolean.avg]
  -- Translate the `z`-average on `R` by `z ↦ z₀ + z`.
  let X : R → ℝ := fun z : R => fiberIndicator F a (repr (R := R) q + z)
  have htrans : Probability.avg (fun z : R => X (z₀ + z)) = Probability.avg X := by
    have h := (UST.avg_equiv (e := Equiv.addLeft z₀) (f := X))
    simpa using h.symm
  -- After coercions, `repr q + z₀ + z = repr q + (z₀ + z)`.
  simpa [X, add_assoc] using htrans

lemma cosetProb_sum (q : Q) :
    (∑ a : S, cosetProb (R := R) (F := F) q a) = 1 := by
  classical
  -- Turn the sum of averages into the average of the sum.
  have hswap :
      (∑ a : S, cosetProb (R := R) (F := F) q a)
        =
      avg (fun z : R => ∑ a : S, fiberIndicator F a (repr (R := R) q + z)) := by
    have :=
      (avg_sum (α := R) (β := S)
        (g := fun z a => fiberIndicator F a (repr (R := R) q + z)))
    symm
    simpa [cosetProb, Boolean.avg] using this
  -- The inner sum is identically `1`.
  rw [hswap]
  have : (fun z : R => ∑ a : S, fiberIndicator F a (repr (R := R) q + z)) = fun _ : R => (1 : ℝ) := by
    funext z
    simpa using (sum_fiberIndicator (F := F) (x := repr (R := R) q + z))
  simp only [avg, Probability.avg, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ne_eq,
    Nat.cast_eq_zero, Fintype.card_ne_zero, not_false_eq_true, div_self]

omit [Fintype S] in
lemma avg_cosetProb_eq_P_R_fiberIndicator (q : Q) (a : S) :
    avg (fun z : R => fiberIndicator F a (repr (R := R) q + z))
      =
    cosetProb (R := R) (F := F) q a := by
  rfl

lemma avg_sq_indicator_sub_avg {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) (hXX : ∀ x, X x * X x = X x) :
    let p : ℝ := Probability.avg X
    Probability.avg (fun x : α => (X x - p) * (X x - p)) = p - p ^ 2 := by
  classical
  set p : ℝ := Probability.avg X
  have hpoint :
      (fun x : α => (X x - p) * (X x - p))
        =
      (fun x : α => X x - (2 * p) * X x + p ^ 2) := by
    funext x
    have : (X x - p) * (X x - p) = (X x * X x) - (2 * p) * X x + p ^ 2 := by
      ring
    simpa [hXX x, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
      mul_comm] using this
  have hp : Probability.avg X = p := by simp [p]
  calc
    Probability.avg (fun x : α => (X x - p) * (X x - p))
        =
      Probability.avg (fun x : α => X x - (2 * p) * X x + p ^ 2) := by
        simp [hpoint]
    _ =
      Probability.avg (fun x : α => X x - (2 * p) * X x) + Probability.avg (fun _ : α => p ^ 2) := by
        simpa [sub_eq_add_neg, add_assoc] using
          (Probability.avg_add (f := fun x : α => X x - (2 * p) * X x) (g := fun _ : α => p ^ 2))
    _ =
      (Probability.avg X - Probability.avg (fun x : α => (2 * p) * X x)) + p ^ 2 := by
        rw [Probability.avg_sub (f := X) (g := fun x : α => (2 * p) * X x)]
        simp [Probability.avg_const]
    _ =
      (Probability.avg X - (2 * p) * Probability.avg X) + p ^ 2 := by
        rw [Probability.avg_mul_left (α := α) (c := 2 * p) (f := X)]
    _ = p - p ^ 2 := by
        simp [hp]
        ring

omit [Fintype S] in
lemma avg_sq_fiberIndicator_sub_cosetProb (q : Q) (a : S) :
    avg (fun z : R =>
      (fiberIndicator F a (repr (R := R) q + z) - cosetProb (R := R) (F := F) q a) *
        (fiberIndicator F a (repr (R := R) q + z) - cosetProb (R := R) (F := F) q a))
      =
    cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2 := by
  classical
  have hXX : ∀ z : R,
      fiberIndicator F a (repr (R := R) q + z) * fiberIndicator F a (repr (R := R) q + z)
        =
      fiberIndicator F a (repr (R := R) q + z) := by
    intro z
    simpa using fiberIndicator_mul_self (F := F) a (repr (R := R) q + z)
  -- `cosetProb` is exactly the average of this indicator function.
  simpa [cosetProb, Boolean.avg, sub_eq_add_neg, pow_two, mul_assoc, mul_left_comm, mul_comm] using
    (avg_sq_indicator_sub_avg
      (X := fun z : R => fiberIndicator F a (repr (R := R) q + z)) hXX)

omit [Fintype S] in
lemma l2sq_fiberIndicator_sub_P_R (a : S) :
    l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x)
      =
    avg (fun q : Q =>
      cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2) := by
  classical
  unfold l2sq ip Boolean.avg
  -- Decompose the `x`-average into cosets.
  rw [avg_eq_avg_coset (R := R)
    (h := fun x : G =>
      (fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x) *
        (fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x))]
  -- Compute the inner average on each coset.
  refine congrArg Probability.avg ?_
  funext q
  -- Rewrite `P_R` as the coset probability, then apply `avg_sq_fiberIndicator_sub_cosetProb`.
  have hPR : ∀ z : R,
      P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z)
        =
      cosetProb (R := R) (F := F) q a := by
    intro z
    simpa using (P_R_fiberIndicator_eq_cosetProb (R := R) (F := F) q a z)
  have hrewrite :
      Probability.avg (fun z : R =>
        (fiberIndicator F a (repr (R := R) q + z) - P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z)) *
          (fiberIndicator F a (repr (R := R) q + z) - P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z)))
        =
      Probability.avg (fun z : R =>
        (fiberIndicator F a (repr (R := R) q + z) - cosetProb (R := R) (F := F) q a) *
          (fiberIndicator F a (repr (R := R) q + z) - cosetProb (R := R) (F := F) q a)) := by
    refine congrArg Probability.avg ?_
    funext z
    simp [hPR z]
  simpa [Boolean.avg, hrewrite] using (avg_sq_fiberIndicator_sub_cosetProb (R := R) (F := F) q a)

lemma sum_l2sq_fiberIndicator_sub_P_R :
    (∑ a : S, l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x))
      =
    avg (fun q : Q =>
      (1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
  classical
  have hterm : ∀ a : S,
      l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x)
        =
      avg (fun q : Q =>
        cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2) :=
    fun a => l2sq_fiberIndicator_sub_P_R (R := R) (F := F) a
  -- Swap sum and average over `q`.
  have hswap :
      (∑ a : S, avg (fun q : Q =>
        cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2))
        =
      avg (fun q : Q =>
        ∑ a : S,
          (cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2)) := by
    have :=
      (avg_sum (α := Q) (β := S)
        (g := fun q a =>
          (cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2)))
    symm
    simpa [Boolean.avg] using this
  -- Use `cosetProb_sum` to simplify `∑ (p - p^2)`.
  calc
    (∑ a : S, l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x))
        =
      ∑ a : S, avg (fun q : Q =>
        cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          simp only [hterm a]
    _ =
      avg (fun q : Q =>
        ∑ a : S,
          (cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2)) := hswap
    _ =
      avg (fun q : Q =>
        (1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
      refine congrArg avg ?_
      funext q
      -- Expand the sum and use `∑ p_a = 1`.
      have hsumP : (∑ a : S, cosetProb (R := R) (F := F) q a) = 1 := cosetProb_sum (R := R) (F := F) q
      -- `∑ (p - p^2) = (∑ p) - (∑ p^2)`.
      have :
          (∑ a : S, (cosetProb (R := R) (F := F) q a - (cosetProb (R := R) (F := F) q a) ^ 2))
            =
          (∑ a : S, cosetProb (R := R) (F := F) q a) -
            (∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
        classical
        simp only [Finset.sum_sub_distrib]
      simp only [this, hsumP]

/-- The disagreement probability `Pr_x[F x ≠ g (x mod R)]` of the coset labeling `g`. -/
noncomputable def cosetDisagreeProb (g : Q → S) : ℝ :=
  avg (fun x : G => if F x = g (QuotientAddGroup.mk x) then (0 : ℝ) else 1)

omit [Fintype S] in
lemma cosetDisagreeProb_eq_avg_coset (g : Q → S) :
    cosetDisagreeProb (R := R) (F := F) g
      =
    avg (fun q : Q => (1 : ℝ) - cosetProb (R := R) (F := F) q (g q)) := by
  classical
  -- Decompose the `x`-average into cosets.
  unfold cosetDisagreeProb
  have hdecomp :=
    (avg_eq_avg_coset (R := R)
      (h := fun x : G => if F x = g (QuotientAddGroup.mk x) then (0 : ℝ) else 1))
  -- On each coset, `1[F ≠ g q] = 1 - 1[F = g q]`; average over the coset.
  have hcoset :
      (fun q : Q =>
          Probability.avg (fun z : R =>
            if F (repr (R := R) q + z) = g q then (0 : ℝ) else 1))
        =
      (fun q : Q => (1 : ℝ) - cosetProb (R := R) (F := F) q (g q)) := by
    funext q
    have hpoint :
        (fun z : R => if F (repr (R := R) q + z) = g q then (0 : ℝ) else 1)
          =
        (fun z : R => (1 : ℝ) - fiberIndicator F (g q) (repr (R := R) q + z)) := by
      funext z
      by_cases h : F (repr (R := R) q + z) = g q <;> simp [fiberIndicator, h]
    -- `avg (1 - f) = 1 - avg f`.
    have hconst : Probability.avg (fun _ : R => (1 : ℝ)) = 1 := by
      classical
      unfold Probability.avg
      have hcard0 : (Fintype.card R : ℝ) ≠ 0 := by
        have : Fintype.card R ≠ 0 := Fintype.card_ne_zero (α := R)
        exact_mod_cast this
      simp [Finset.sum_const, hcard0]
    calc
      Probability.avg (fun z : R => if F (repr (R := R) q + z) = g q then (0 : ℝ) else 1)
          =
        Probability.avg (fun z : R => (1 : ℝ) - fiberIndicator F (g q) (repr (R := R) q + z)) := by
          simp [hpoint]
      _ =
        Probability.avg (fun _ : R => (1 : ℝ)) -
          Probability.avg (fun z : R => fiberIndicator F (g q) (repr (R := R) q + z)) := by
          simpa using
            (Probability.avg_sub (f := fun _ : R => (1 : ℝ))
              (g := fun z : R => fiberIndicator F (g q) (repr (R := R) q + z)))
      _ =
        (1 : ℝ) - cosetProb (R := R) (F := F) q (g q) := by
          simp [hconst, cosetProb, Boolean.avg]
  simpa [Boolean.avg, hcoset] using hdecomp

/-- Coset rounding: if `g` picks a value of maximal fiber density on every coset, then
`Pr[F x ≠ g (x mod R)] ≤ ∑_a ‖1_{F = a} - P_R 1_{F = a}‖₂²`. -/
theorem coset_rounding_of_argmax (g : Q → S) (hg : IsArgmaxOnCoset (R := R) (F := F) g) :
    cosetDisagreeProb (R := R) (F := F) g
      ≤
    ∑ a : S, l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x) := by
  classical
  -- Rewrite both sides as averages over cosets, then compare pointwise.
  have hL := cosetDisagreeProb_eq_avg_coset (R := R) (F := F) g
  have hR := sum_l2sq_fiberIndicator_sub_P_R (R := R) (F := F)
  -- Use the per-coset inequality `1 - p_g ≤ 1 - ∑ p_a^2`.
  -- Indeed, `∑ p_a^2 ≤ p_g * ∑ p_a = p_g`.
  have hpoint : ∀ q : Q,
      (1 : ℝ) - cosetProb (R := R) (F := F) q (g q)
        ≤
      (1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2 := by
    intro q
    have hsumP : (∑ a : S, cosetProb (R := R) (F := F) q a) = 1 := cosetProb_sum (R := R) (F := F) q
    have hle : (∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2)
        ≤ cosetProb (R := R) (F := F) q (g q) := by
      -- `p_a ≤ p_g` for all `a`, so `p_a^2 ≤ p_g * p_a`. Summing gives the claim.
      have hle' : ∀ a : S,
          (cosetProb (R := R) (F := F) q a) ^ 2
            ≤
          cosetProb (R := R) (F := F) q (g q) * cosetProb (R := R) (F := F) q a := by
        intro a
        have ha : cosetProb (R := R) (F := F) q a ≤ cosetProb (R := R) (F := F) q (g q) := hg q a
        -- `p_a ≥ 0`, since coset probabilities are averages of indicators.
        have hnonneg : 0 ≤ cosetProb (R := R) (F := F) q a := by
          have h0 : ∀ z : R, 0 ≤ fiberIndicator F a (repr (R := R) q + z) := by
            intro z
            by_cases h : F (repr (R := R) q + z) = a <;> simp [fiberIndicator, h]
          have := Probability.avg_nonneg (α := R) (f := fun z : R => fiberIndicator F a (repr (R := R) q + z)) h0
          simpa [cosetProb, Boolean.avg] using this
        -- `p_a^2 = p_a * p_a ≤ p_a * p_g = p_g * p_a`.
        have : cosetProb (R := R) (F := F) q a * cosetProb (R := R) (F := F) q a
            ≤
          cosetProb (R := R) (F := F) q a * cosetProb (R := R) (F := F) q (g q) := by
          exact mul_le_mul_of_nonneg_left ha hnonneg
        simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using this
      have hsum :
          (∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2)
            ≤
          ∑ a : S, cosetProb (R := R) (F := F) q (g q) * cosetProb (R := R) (F := F) q a := by
        exact Finset.sum_le_sum (fun a _ha => hle' a)
      -- The RHS is `p_g * (∑ p_a) = p_g`.
      have :
          (∑ a : S, cosetProb (R := R) (F := F) q (g q) * cosetProb (R := R) (F := F) q a)
            =
          cosetProb (R := R) (F := F) q (g q) * (∑ a : S, cosetProb (R := R) (F := F) q a) := by
        simp only [Finset.mul_sum]
      calc
        (∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2)
            ≤
          ∑ a : S, cosetProb (R := R) (F := F) q (g q) * cosetProb (R := R) (F := F) q a := hsum
        _ =
          cosetProb (R := R) (F := F) q (g q) * (∑ a : S, cosetProb (R := R) (F := F) q a) := this
        _ = cosetProb (R := R) (F := F) q (g q) := by
          simp [hsumP]
    linarith
  -- Convert the pointwise inequality into an inequality of averages.
  have havg :
      avg (fun q : Q => (1 : ℝ) - cosetProb (R := R) (F := F) q (g q))
        ≤
      avg (fun q : Q => (1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
    classical
    unfold Boolean.avg Probability.avg
    have hsumle :
        (∑ q : Q, ((1 : ℝ) - cosetProb (R := R) (F := F) q (g q)))
          ≤
        ∑ q : Q, ((1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
      exact Finset.sum_le_sum (fun q _hq => hpoint q)
    have hcard0 : (Fintype.card Q : ℝ) ≠ 0 := by
      have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero (α := Q)
      exact_mod_cast this
    exact (div_le_div_of_nonneg_right hsumle (by exact Nat.cast_nonneg _))
  have := havg
  simpa [hL, hR, Boolean.avg] using this

/-- A coset labeling of maximal fiber density exists when `S` is nonempty. -/
theorem exists_argmaxOnCoset [Nonempty S] :
    ∃ g : Q → S, IsArgmaxOnCoset (R := R) (F := F) g := by
  classical
  -- For each coset, pick a maximizer among the finite set `S`.
  let s : Finset S := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let g : Q → S := fun q =>
    Classical.choose (Finset.exists_mem_eq_sup' (s := s) hs (fun a => cosetProb (R := R) (F := F) q a))
  refine ⟨g, ?_⟩
  intro q a
  have hchoose :
      s.sup' hs (fun a => cosetProb (R := R) (F := F) q a)
        =
      cosetProb (R := R) (F := F) q (g q) := by
    have := Classical.choose_spec
      (Finset.exists_mem_eq_sup' (s := s) hs (fun a => cosetProb (R := R) (F := F) q a))
    simpa [g] using this.2
  have hsup_le :
      s.sup' hs (fun a => cosetProb (R := R) (F := F) q a)
        ≤
      cosetProb (R := R) (F := F) q (g q) := by
    simp only [hchoose, Std.le_refl]
  have hforall :
      ∀ b ∈ s, cosetProb (R := R) (F := F) q b ≤ cosetProb (R := R) (F := F) q (g q) :=
    (Finset.sup'_le_iff (s := s) (H := hs) (f := fun a => cosetProb (R := R) (F := F) q a)).1 hsup_le
  exact hforall a (by simp only [Finset.mem_univ, s])

/-- Some coset labeling `g` satisfies
`Pr[F x ≠ g (x mod R)] ≤ ∑_a ‖1_{F = a} - P_R 1_{F = a}‖₂²`. -/
theorem exists_coset_rounding [Nonempty S] :
    ∃ g : Q → S,
      cosetDisagreeProb (R := R) (F := F) g
        ≤
      ∑ a : S, l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x) := by
  classical
  rcases exists_argmaxOnCoset (R := R) (F := F) with ⟨g, hg⟩
  exact ⟨g, coset_rounding_of_argmax (R := R) (F := F) g hg⟩

end

end

end
end UniqueGames
