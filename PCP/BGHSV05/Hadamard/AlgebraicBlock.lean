import PCP.BGHSV05.Hadamard.QuadraticGF2
import Codes.Hadamard.Soundness

/-!
# Algebraic facts for the Hadamard PCPP's proof tests

Two algebraic facts used in the analysis of the Hadamard-based PCP of proximity (PCPP) for circuit
satisfiability, alongside `PCP.BGHSV05.Hadamard.IndexedBLR` (the Blum–Luby–Rubinfeld linearity test
over an arbitrary index type, with self-correction), `PCP.BGHSV05.Hadamard.TensorConsistency` (the
`3/4` bound for the multiplication test over `GF(2)`) and `PCP.BGHSV05.Hadamard.QuadraticGF2` (the
circuit's quadratic constraints over `GF(2)` in coefficient form).

* **Linear functionals are Hadamard words.** The linearity test yields a linear map
  `L : (ι → GF(2)) →ₗ[GF(2)] GF(2)`, whereas the multiplication-test bound
  `PCP.BGHSV05.linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard` is
  stated for a *word* `w` through `Codes.Hadamard.hadamard w`.
  `PCP.BGHSV05.exists_hadamard_eq_of_linear` identifies the two.
* **A random `GF(2)` combination of constraints, one of which is violated, is violated with
  probability exactly `1/2`.** This lets the verifier test the whole system of `1 + gates`
  equations with a *single* quadratic-Hadamard query: it draws a uniform
  `c : constraints → GF(2)`, forms the combined constraint (again a coefficient triple,
  `PCP.BGHSV05.combineConstraints`) and queries it once.
  `PCP.BGHSV05.eventProb_combineConstraints_holds_eq_half_of_exists_violated` is the soundness of
  that step; `PCP.BGHSV05.combineConstraints_holds_of_gf2FullySat` is its completeness.

The combination uses `1 + gates` uniform random bits and gives exactly `1/2`. Unlike
`PCP.HPS.GapAmplification`, no `ε`-biased set is needed, because the Hadamard verifier can afford
`1 + gates` random bits.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## Linear functionals over `GF(2)` are Hadamard words -/

/-- The expansion of a vector in the standard basis. -/
theorem eq_sum_smul_basisVector {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    x = ∑ i : ι, x i • Codes.Hadamard.basisVector (K := ZMod 2) i := by
  classical
  funext j
  rw [Finset.sum_apply]
  unfold Codes.Hadamard.basisVector
  simp

/-- **Every `GF(2)`-linear functional is the Hadamard evaluation of a word**: for every linear
`L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2` there is `w` with `L x = Codes.Hadamard.hadamard w x` for all
`x`. This converts the linear map produced by
`PCP.BGHSV05.exists_linear_selfCorrect_of_blrAcceptProb` into the word that
`PCP.BGHSV05.linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard`
takes. -/
theorem exists_hadamard_eq_of_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ w : ι → ZMod 2, ∀ x : ι → ZMod 2, L x = Codes.Hadamard.hadamard w x := by
  classical
  refine ⟨fun i => L (Codes.Hadamard.basisVector (K := ZMod 2) i), fun x => ?_⟩
  conv_lhs => rw [eq_sum_smul_basisVector x]
  rw [map_sum]
  unfold Codes.Hadamard.hadamard
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul]
  simp [smul_eq_mul]

/-! ## Combining constraints -/

/-- The `GF(2)` linear combination `∑ₖ c k • cs k` of quadratic constraints, again a coefficient
triple.

The verifier's random-linear-combination test forms this and queries it once; since the
combination is again one coefficient triple, the test costs a constant number of proof queries
however many equations the circuit has. -/
def combineConstraints {ι κ : Type*} [Fintype κ] (cs : κ → GF2Constraint ι) (c : κ → ZMod 2) :
    GF2Constraint ι :=
  { const := ∑ k : κ, c k * (cs k).const
    lin := fun i => ∑ k : κ, c k * (cs k).lin i
    quad := fun ij => ∑ k : κ, c k * (cs k).quad ij }

/-- Pulling a coefficient-indexed sum out of a weighted sum. -/
theorem sum_sum_mul_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ZMod 2) (g : κ → ι → ZMod 2) (h : ι → ZMod 2) :
    (∑ i : ι, (∑ k : κ, c k * g k i) * h i) = ∑ k : κ, c k * ∑ i : ι, g k i * h i := by
  classical
  calc (∑ i : ι, (∑ k : κ, c k * g k i) * h i)
      = ∑ i : ι, ∑ k : κ, c k * g k i * h i :=
        Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    _ = ∑ k : κ, ∑ i : ι, c k * g k i * h i := Finset.sum_comm
    _ = ∑ k : κ, c k * ∑ i : ι, g k i * h i :=
        Finset.sum_congr rfl (fun k _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring))

/-- **The combined constraint evaluates to the combination of the evaluations**: constraint
evaluation is linear in the coefficient triple. -/
theorem eval_combineConstraints {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cs : κ → GF2Constraint ι) (c : κ → ZMod 2) (a : ι → ZMod 2) :
    (combineConstraints cs c).eval a = ∑ k : κ, c k * (cs k).eval a := by
  classical
  show Codes.Hadamard.quadraticPolynomialEval (∑ k : κ, c k * (cs k).const)
      (fun i => ∑ k : κ, c k * (cs k).lin i)
      (fun ij => ∑ k : κ, c k * (cs k).quad ij) a
    = ∑ k : κ, c k * (cs k).eval a
  unfold Codes.Hadamard.quadraticPolynomialEval
  rw [sum_sum_mul_comm c (fun k i => (cs k).lin i) a,
    sum_sum_mul_comm c (fun k ij => (cs k).quad ij) (fun ij : ι × ι => a ij.1 * a ij.2)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show c k * (cs k).const + c k * (∑ i : ι, (cs k).lin i * a i)
      + c k * (∑ ij : ι × ι, (cs k).quad ij * (a ij.1 * a ij.2))
    = c k * (cs k).eval a
  unfold GF2Constraint.eval Codes.Hadamard.quadraticPolynomialEval
  ring

/-! ## Completeness and soundness of the random-linear-combination test -/

/-- **Completeness.** An assignment satisfying every constraint satisfies every combination. -/
theorem combineConstraints_holds_of_forall_holds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cs : κ → GF2Constraint ι) (a : ι → ZMod 2) (h : ∀ k, (cs k).holds a) (c : κ → ZMod 2) :
    (combineConstraints cs c).holds a := by
  show (combineConstraints cs c).eval a = 0
  rw [eval_combineConstraints]
  exact Finset.sum_eq_zero (fun k _ => by rw [show (cs k).eval a = 0 from h k, mul_zero])

/-- **Completeness for a circuit's system.** The honest assignment satisfies every combination of
the circuit's arithmetized constraints. -/
theorem combineConstraints_holds_of_gf2FullySat {n : ℕ} (C : PCP.Circuit n)
    {a : Fin C.numVars → ZMod 2} (h : GF2FullySat C a) (c : Option (Fin (C.numVars - n)) → ZMod 2) :
    (combineConstraints (gf2Constraint C) c).holds a :=
  combineConstraints_holds_of_forall_holds _ a h c

/-- **Soundness: a violated system survives a random `GF(2)` combination with probability exactly
`1/2`.**

If some constraint is violated at `a`, then the vector of evaluations is nonzero, so
`c ↦ ∑ₖ cₖ · evalₖ` is a nonzero linear functional of the random combination vector `c` and its
fibre over `0` has density exactly `1/2`. This is why the constraint block costs one query and
`|constraints|` random bits, rather than a query per equation. -/
theorem eventProb_combineConstraints_holds_eq_half_of_exists_violated {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (cs : κ → GF2Constraint ι) (a : ι → ZMod 2)
    {k0 : κ} (hk0 : ¬ (cs k0).holds a) :
    Probability.eventProb (fun c : κ → ZMod 2 => (combineConstraints cs c).holds a) = 1 / 2 := by
  classical
  have hev : (fun c : κ → ZMod 2 => (combineConstraints cs c).holds a)
      = (fun c : κ → ZMod 2 =>
        Codes.Hadamard.hadamard (fun k : κ => (cs k).eval a) c = 0) := by
    funext c
    show ((combineConstraints cs c).eval a = 0) = _
    rw [eval_combineConstraints]
    rfl
  rw [hev]
  have hne : (fun k : κ => (cs k).eval a) k0 ≠ 0 := hk0
  rw [Codes.Hadamard.linearFiber_eventProb (c := fun k : κ => (cs k).eval a) (i := k0) hne 0]
  norm_num

end

end
end PCP.BGHSV05
