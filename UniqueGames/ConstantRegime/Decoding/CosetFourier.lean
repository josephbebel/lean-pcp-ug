import UniqueGames.LongCode.CosetRounding
import UniqueGames.ConstantRegime.Pinning.Near1.Pigeonhole
import Mathlib.Tactic.Abel

/-!
# ConstantRegime: `P_R` as a Fourier projection

This file connects the coset-averaging operator `P_R` (conditional expectation onto cosets of an
additive subgroup `R`) with Fourier coefficients on finite `F₂`-vector spaces.

Main takeaways:

* The Fourier transform of `P_R f` is the Fourier transform of `f` restricted to the annihilator
  `Ann(R) := { r : G | ∀ z ∈ R, B r z = 0 }`.
* Consequently, `‖P_R f‖₂²` is the Fourier mass of `f` on `Ann(R)`.
* For fiber indicators `f_a`, we get

  `∑ a ‖f_a - P_R f_a‖₂² = 1 - fiberFourierMass (P := Ann(R))`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable [Fintype S] [DecidableEq S]

variable (B : Pairing G)
variable (R : AddSubgroup G)
variable (F : G → S)

local notation "Q" => G ⧸ R

-- Instances on `R` as a subtype.
local instance : DecidablePred (fun x : G => x ∈ R) := Classical.decPred _
local instance : Fintype R := by
  classical
  infer_instance

/-- The annihilator predicate `Ann(R)` with respect to the pairing `B`. -/
def ann (r : G) : Prop :=
  ∀ z : R, B r z = 0

local instance : DecidablePred (ann (B := B) (R := R)) := by
  classical
  infer_instance

omit [Fintype G] [DecidableEq G] in
lemma chi_eq_one_of_ann {r : G} (hr : ann (B := B) (R := R) r) (z : R) :
    chi B r z = 1 := by
  have : B r z = 0 := hr z
  simp [chi, this]

omit [Fintype G] [DecidableEq G] in
lemma exists_chi_eq_neg_of_not_ann {r : G} (hr : ¬ ann (B := B) (R := R) r) :
    ∃ z : R, chi B r z = (-1 : ℝ) := by
  classical
  -- Unfold negation of `∀ z, ...`.
  have : ∃ z : R, B r z ≠ 0 := by
    simpa [ann] using not_forall.1 hr
  rcases this with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  simp [chi, hz]

omit [DecidableEq G] in
lemma avg_chi_eq_ite (r : G) :
    avg (fun z : R => chi B r z) = (if ann (B := B) (R := R) r then (1 : ℝ) else 0) := by
  classical
  by_cases hr : ann (B := B) (R := R) r
  · -- Character is identically `1` on `R`.
    have : (fun z : R => chi B r z) = fun _ : R => (1 : ℝ) := by
      funext z
      exact chi_eq_one_of_ann (B := B) (R := R) hr z
    -- `avg` of a constant is the constant (and `R` is nonempty).
    have : Nonempty R := ⟨⟨0, R.zero_mem⟩⟩
    unfold Boolean.avg Probability.avg
    have hsum : (∑ z : R, chi B r z) = (Fintype.card R : ℝ) := by
      -- avoid `simp` getting stuck on coercions; prove by `sum_congr`.
      have : (∑ z : R, chi B r z) = ∑ _z : R, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        simpa using chi_eq_one_of_ann (B := B) (R := R) hr z
      simpa [Finset.sum_const] using this
    have hcard0 : (Fintype.card R : ℝ) ≠ 0 := by
      have : Fintype.card R ≠ 0 := Fintype.card_ne_zero (α := R)
      exact_mod_cast this
    simp [hsum, hr, hcard0]
  · -- Pick `z₀` with `chi r z₀ = -1` and use translation invariance to show the average is `0`.
    rcases exists_chi_eq_neg_of_not_ann (B := B) (R := R) (r := r) hr with ⟨z₀, hz₀⟩
    -- Let `S = ∑_{z∈R} χ_r(z)`.
    let S : ℝ := ∑ z : R, chi B r z
    have hshift : S = ∑ z : R, chi B r (z₀ + z) := by
      -- Reindex the sum along translation by `z₀`.
      have := (Equiv.sum_comp (Equiv.addLeft z₀) (g := fun z : R => chi B r z)).symm
      simpa [S] using this
    have hmul :
        (∑ z : R, chi B r (z₀ + z))
          =
        (chi B r z₀) * (∑ z : R, chi B r z) := by
      -- Pointwise: `χ(z₀+z) = χ(z₀)χ(z)`.
      have hpoint : (fun z : R => chi B r (z₀ + z)) = fun z : R => chi B r z₀ * chi B r z := by
        funext z
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (chi_add_right (B := B) (r := r) (x := (z₀ : G)) (y := (z : G)))
      calc
        (∑ z : R, chi B r (z₀ + z))
            =
          ∑ z : R, chi B r z₀ * chi B r z := by
            simp [hpoint]
        _ =
          chi B r z₀ * (∑ z : R, chi B r z) := by
            simpa using
              (Finset.mul_sum (s := (Finset.univ : Finset R))
                (f := fun z : R => chi B r z) (a := chi B r z₀)).symm
    have : S = (chi B r z₀) * S := by
      simpa [S] using (hshift.trans hmul)
    -- Since `chi B r z₀ = -1`, this forces `S = 0`.
    have hneg : S = -S := by
      -- `S = (-1) * S`.
      simpa [hz₀, one_mul] using this
    have hS0 : S = 0 := by
      -- `S = -S` implies `S = 0` over `ℝ`.
      linarith
    -- Convert `S = 0` into `avg = 0`.
    unfold Boolean.avg Probability.avg
    simp [hr, hS0, S]

omit [Fintype G] [DecidableEq G] in
lemma chi_mul_self (r : G) (x : G) : chi B r x * chi B r x = 1 := by
  by_cases h : B r x = 0 <;> simp [chi, h]

omit [Fintype G] [DecidableEq G] in
lemma chi_eq_chi_add_mul (r x : G) (z : G) :
    chi B r x = chi B r (x + z) * chi B r z := by
  -- From `χ(x+z) = χ(x)χ(z)` and `χ(z)^2 = 1`.
  have hadd := chi_add_right (B := B) (r := r) (x := x) (y := z)
  -- Multiply both sides by `χ(z)`.
  have := congrArg (fun t : ℝ => t * chi B r z) hadd
  -- Simplify using `χ(z)^2 = 1`.
  simpa [mul_assoc, chi_mul_self (B := B) (r := r) (x := z), mul_left_comm, mul_comm] using this.symm

omit [DecidableEq G] in
lemma fourierCoeff_P_R (f : G → ℝ) (r : G) :
    fourierCoeff (B := B) (P_R (R := R) f) r
      =
    avg (fun z : R => chi B r z) * fourierCoeff (B := B) f r := by
  classical
  -- Expand definitions.
  unfold fourierCoeff P_R
  -- First, turn `(avg_z f(x+z)) * χ(x)` into `avg_z (f(x+z) * χ(x))`.
  have hiter :
      avg (fun x : G => (avg (fun z : R => f (x + z))) * chi B r x)
        =
      avg (fun x : G => avg (fun z : R => f (x + z) * chi B r x)) := by
    refine congrArg avg ?_
    funext x
    have := (Boolean.avg_mul_const (G := R) (c := chi B r x) (f := fun z : R => f (x + z)))
    -- commute multiplication inside the average
    simpa [Boolean.avg, mul_comm, mul_left_comm, mul_assoc] using this.symm

  -- Swap `x` and `z` averages.
  let g : G → R → ℝ := fun x z => f (x + z) * chi B r x
  have hswap :
      avg (fun x : G => avg (fun z : R => g x z))
        =
      avg (fun z : R => avg (fun x : G => g x z)) := by
    have h1 :
        avg (fun x : G => avg (fun z : R => g x z))
          =
        avg (fun p : G × R => g p.1 p.2) := by
      simpa [Boolean.avg] using (UniqueGames.UST.avg_prod (f := fun p : G × R => g p.1 p.2)).symm
    have h2 :
        avg (fun z : R => avg (fun x : G => g x z))
          =
        avg (fun p : R × G => g p.2 p.1) := by
      simpa [Boolean.avg] using (UniqueGames.UST.avg_prod (f := fun p : R × G => g p.2 p.1)).symm
    have hswap' :
        avg (fun p : G × R => g p.1 p.2)
          =
        avg (fun p : R × G => g p.2 p.1) := by
      have :=
        (UniqueGames.UST.avg_equiv (e := Equiv.prodComm G R) (f := fun p : R × G => g p.2 p.1))
      simpa [Boolean.avg] using this.symm
    exact h1.trans (hswap'.trans h2.symm)

  -- Evaluate the inner `x`-average for fixed `z`.
  have hin : ∀ z : R,
      avg (fun x : G => g x z) = (chi B r z) * fourierCoeff (B := B) f r := by
    intro z
    -- rewrite `χ(x)` as `χ(x+z)χ(z)` and reindex `x ↦ x+z`.
    have hx :
        (fun x : G => g x z)
          =
        fun x : G => (chi B r z) * (f (x + z) * chi B r (x + z)) := by
      funext x
      have hχ := chi_eq_chi_add_mul (B := B) (r := r) (x := x) (z := (z : G))
      simp [g, hχ, mul_left_comm, mul_comm]
    calc
      avg (fun x : G => g x z)
          =
        avg (fun x : G => (chi B r z) * (f (x + z) * chi B r (x + z))) := by
            simp [hx]
      _ =
        (chi B r z) * avg (fun x : G => f (x + z) * chi B r (x + z)) := by
            simpa using (Boolean.avg_mul_const (G := G) (c := chi B r z)
              (f := fun x : G => f (x + z) * chi B r (x + z)))
      _ =
        (chi B r z) * avg (fun x : G => f x * chi B r x) := by
            -- translation by `z` on `G` is an equivalence
            have hreindex :
                avg (fun x : G => f (x + z) * chi B r (x + z))
                  =
                avg (fun x : G => f x * chi B r x) := by
              simpa [Boolean.avg] using
                (UniqueGames.UST.avg_equiv (e := Equiv.addRight (z : G))
                  (f := fun x : G => f x * chi B r x)).symm
            simp [hreindex]
      _ = (chi B r z) * fourierCoeff (B := B) f r := rfl

  -- Put everything together and pull out `fourierCoeff f r`.
  calc
    avg (fun x : G => (avg (fun z : R => f (x + z))) * chi B r x)
        =
      avg (fun x : G => avg (fun z : R => g x z)) := by
        simpa [g] using hiter
    _ =
      avg (fun z : R => avg (fun x : G => g x z)) := hswap
    _ =
      avg (fun z : R => (chi B r z) * fourierCoeff (B := B) f r) := by
        refine congrArg avg ?_
        funext z
        simp [hin z]
    _ =
      (avg (fun z : R => chi B r z)) * fourierCoeff (B := B) f r := by
        -- pull out the constant `fourierCoeff f r`
        have := (Boolean.avg_mul_const (G := R) (c := fourierCoeff (B := B) f r) (f := fun z : R => chi B r z))
        -- commute multiplication
        simpa [Boolean.avg, mul_comm, mul_left_comm, mul_assoc] using this

omit [DecidableEq G] in
lemma fourierCoeff_P_R_eq_filter (f : G → ℝ) (r : G) :
    fourierCoeff (B := B) (P_R (R := R) f) r
      =
    (if ann (B := B) (R := R) r then fourierCoeff (B := B) f r else 0) := by
  classical
  -- Use the factorization and compute the scalar `avg_z χ_r(z)`.
  have hfac := fourierCoeff_P_R (B := B) (R := R) (f := f) r
  -- rewrite `avg χ` as an `ite`.
  have havg := avg_chi_eq_ite (B := B) (R := R) r
  -- combine
  by_cases hr : ann (B := B) (R := R) r
  · simp [hfac, havg, hr]
  · simp [hfac, havg, hr]

theorem l2sq_P_R_eq_fiberFourierMass (hB : B.flip.Nondegenerate) :
    ∑ a : S, l2sq (P_R (R := R) (fiberIndicator F a))
      =
    fiberFourierMass (B := B) (F := F) (ann (B := B) (R := R)) := by
  classical
  -- Expand `fiberFourierMass` and use Parseval on `P_R f_a`.
  unfold fiberFourierMass
  -- `fiberFourierMass` uses a filtered sum over `P`.
  -- Convert the filter to an `ite` using `sum_filter`, then use `fourierCoeff_P_R_eq_filter`.
  -- Finally apply Parseval for `P_R f_a`.
  -- (We keep it as a `calc` per fiber and sum over `a`.)
  refine Finset.sum_congr rfl ?_
  intro a _ha
  -- Parseval for `P_R f_a`.
  have hparseval :
      l2sq (P_R (R := R) (fiberIndicator F a))
        =
      ∑ r : G, (fourierCoeff (B := B) (P_R (R := R) (fiberIndicator F a)) r) ^ 2 := by
    simpa using (parseval (B := B) hB (P_R (R := R) (fiberIndicator F a)))
  -- Use the filter description of the Fourier coefficients.
  -- `∑_{r | ann r} f̂(r)^2` is exactly the filtered sum we want.
  -- First rewrite `∑ r, (f̂(P_R f_a)(r))^2` using the filter formula.
  have hfilter :
      (∑ r : G, (fourierCoeff (B := B) (P_R (R := R) (fiberIndicator F a)) r) ^ 2)
        =
      ∑ r ∈ (Finset.univ : Finset G) with ann (B := B) (R := R) r,
        (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2 := by
    -- Rewrite as unconditional sum with `ite`, then simplify.
    -- Note: `fiberFourierMass` uses `Finset.filter` on `Finset.univ`.
    have :
        (∑ r : G, (fourierCoeff (B := B) (P_R (R := R) (fiberIndicator F a)) r) ^ 2)
          =
        ∑ r : G, (if ann (B := B) (R := R) r then
          (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro r _hr
      -- simplify using `fourierCoeff_P_R_eq_filter`
      by_cases harr : ann (B := B) (R := R) r <;>
        simp [fourierCoeff_P_R_eq_filter (B := B) (R := R) (f := fiberIndicator F a) r, harr]
    -- Now convert the `ite` sum into a filtered sum.
    -- `∑ r, if P r then g r else 0 = ∑ r in univ.filter P, g r`.
    -- This is exactly `Finset.sum_filter`.
    simpa using (this.trans (by
      -- `sum_filter` gives the equivalence for `Finset.univ`.
      symm
      simpa using (Finset.sum_filter (s := (Finset.univ : Finset G)) (p := ann (B := B) (R := R))
        (f := fun r : G => (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2))))
  -- Conclude.
  -- `fiberFourierMass` contributes exactly this filtered sum.
  -- Keep the RHS in `fiberFourierMass` normal form.
  simp [hparseval, hfilter]

theorem sum_l2sq_fiberIndicator_sub_P_R_eq_one_sub_fiberFourierMass
    (hB : B.flip.Nondegenerate) :
    (∑ a : S, l2sq (fun x : G =>
        fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x))
      =
    1 - fiberFourierMass (B := B) (F := F) (ann (B := B) (R := R)) := by
  classical
  -- Use the explicit coset formula from `CosetRounding`, and identify the `∑ p^2` term with
  -- `∑ ‖P_R f_a‖² = fiberFourierMass Ann`.
  have hErr :=
    sum_l2sq_fiberIndicator_sub_P_R (R := R) (F := F)
  -- `hErr` gives the LHS equals `avg_q (1 - ∑_a cosetProb(q,a)^2)`.
  -- Rewrite `avg_q (1 - s(q))` as `1 - avg_q s(q)`.
  -- Then identify `avg_q s(q)` with `∑_a ‖P_R f_a‖²`.
  -- Finally use `l2sq_P_R_eq_fiberFourierMass`.
  -- First: rewrite `∑_a ‖P_R f_a‖²` as `avg_q ∑_a p_q(a)^2`.
  have hPR :
      (∑ a : S, l2sq (P_R (R := R) (fiberIndicator F a)))
        =
      avg (fun q : Q => ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
    -- Expand `l2sq` and use `avg_eq_avg_coset` plus `P_R_fiberIndicator_eq_cosetProb`.
    -- On a coset `q`, the function `P_R f_a` is constant with value `cosetProb q a`.
    unfold l2sq ip
    -- swap sum over `a` with `avg`.
    have hswap :
        (∑ a : S, avg (fun x : G =>
            P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x))
          =
        avg (fun x : G =>
          ∑ a : S, P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x) := by
      symm
      simpa [Boolean.avg] using
        (avg_sum (α := G) (β := S)
          (g := fun x a => P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x))
    -- Now decompose the `x`-average into cosets and simplify.
    -- We work with the RHS `avg_x ...`.
    have hdecomp :=
      (avg_eq_avg_coset (R := R)
        (h := fun x : G =>
          ∑ a : S, P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x))
    -- On each coset, `P_R f_a` is constant.
    -- So the inner `z`-average is that constant squared, giving the desired `∑_a p^2`.
    have hcoset :
        (fun q : Q =>
            avg (fun z : R =>
              ∑ a : S,
                P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z) *
                  P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z)))
          =
        (fun q : Q => ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
      funext q
      -- Each `P_R f_a (repr q + z)` is `cosetProb q a`.
      have hPRa : ∀ a : S, ∀ z : R,
          P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z)
            =
          cosetProb (R := R) (F := F) q a := by
        intro a z
        simpa using (P_R_fiberIndicator_eq_cosetProb (R := R) (F := F) (q := q) (a := a) z)
      -- So the inner average is average of a constant.
      have : Nonempty R := ⟨⟨0, R.zero_mem⟩⟩
      simp [Boolean.avg, Probability.avg, hPRa, Finset.sum_const,
        Fintype.card_ne_zero, pow_two]
    -- Put the pieces together.
    -- Start from the LHS, use `hswap` and `hdecomp`, then simplify via `hcoset`.
    calc
      (∑ a : S, l2sq (P_R (R := R) (fiberIndicator F a)))
          =
        ∑ a : S, avg (fun x : G =>
          P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x) := by
            rfl
      _ =
        avg (fun x : G =>
          ∑ a : S, P_R (R := R) (fiberIndicator F a) x * P_R (R := R) (fiberIndicator F a) x) := hswap
      _ =
        avg (fun q : Q =>
          avg (fun z : R =>
            ∑ a : S,
              P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z) *
                P_R (R := R) (fiberIndicator F a) (repr (R := R) q + z))) := by
          simpa [Boolean.avg] using hdecomp
      _ =
        avg (fun q : Q => ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
          simp [hcoset]
  -- Now rewrite `avg (fun q => 1 - s(q))` and substitute `hPR` and `l2sq_P_R_eq_fiberFourierMass`.
  have hPRmass := l2sq_P_R_eq_fiberFourierMass (B := B) (R := R) (F := F) hB
  -- Finish with simple algebra.
  -- We avoid adding a generic `avg_sub` lemma by unfolding `avg` and using `ring`.
  -- Start from `hErr`.
  calc
    (∑ a : S, l2sq (fun x : G => fiberIndicator F a x - P_R (R := R) (fiberIndicator F a) x))
        =
      avg (fun q : Q => (1 : ℝ) - ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := hErr
    _ =
      1 - avg (fun q : Q => ∑ a : S, (cosetProb (R := R) (F := F) q a) ^ 2) := by
      classical
      -- Unfold `avg` and use `(a - b) / c = a / c - b / c`.
      unfold Boolean.avg Probability.avg
      have hcard0 : (Fintype.card Q : ℝ) ≠ 0 := by
        have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero (α := Q)
        exact_mod_cast this
      -- `∑ (1 - s q) = (∑ 1) - (∑ s q)`.
      -- Then `(∑ 1) / card = 1`.
      simp [Finset.sum_sub_distrib, sub_div, hcard0]
    _ =
      1 - (∑ a : S, l2sq (P_R (R := R) (fiberIndicator F a))) := by
      simp [hPR]
    _ =
      1 - fiberFourierMass (B := B) (F := F) (ann (B := B) (R := R)) := by
      simp [hPRmass]

end

end

end UniqueGames.ConstantRegime
