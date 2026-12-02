import PCP.GoldreichSudan.PCPComposition

/-!
# Iterating the circuit-certified MIP composition

An application of Lemma 4.13 adds three provers, increases randomness by a
logarithmic term, and reduces answer length to a power of a logarithm.
The composed cube certificates allow the same construction to repeat.
-/

namespace PCP.GoldreichSudan

open PCP.HarshaSudan.AroraSudan
open scoped BigOperators

/-- One composition step's bounds on randomness and answer length. -/
def MIPResourceStep (r a r' a' : ℕ → ℕ) : Prop :=
  ∃ C A d : ℝ, 0 < C ∧ 0 < A ∧ 0 < d ∧
    (∀ n : ℕ, (r' n : ℝ) ≤ (r n : ℝ) + C * Real.log ((a n : ℝ) + 2)) ∧
    (∀ n : ℕ, (a' n : ℝ) ≤ A * (Real.log ((a n : ℝ) + 2)) ^ d)

/-- The resources at each of the first `k + 1` verifier stages, including
the initial and final budgets. -/
def MIPResourceChain (k : ℕ) (r₀ a₀ r a : ℕ → ℕ) : Prop :=
  ∃ R A : ℕ → ℕ → ℕ, R 0 = r₀ ∧ A 0 = a₀ ∧ R k = r ∧ A k = a ∧
    ∀ i < k, MIPResourceStep (R i) (A i) (R (i + 1)) (A (i + 1))

theorem MIPResourceChain.snoc {k : ℕ} {r₀ a₀ r a r' a' : ℕ → ℕ}
    (h : MIPResourceChain k r₀ a₀ r a) (hstep : MIPResourceStep r a r' a') :
    MIPResourceChain (k + 1) r₀ a₀ r' a' := by
  obtain ⟨R, A, hR₀, hA₀, hR, hA, hsteps⟩ := h
  let R' := Function.update R (k + 1) r'
  let A' := Function.update A (k + 1) a'
  refine ⟨R', A', ?_, ?_, by simp [R'], by simp [A'], ?_⟩
  · simpa [R', show 0 ≠ k + 1 by omega] using hR₀
  · simpa [A', show 0 ≠ k + 1 by omega] using hA₀
  · intro i hi
    by_cases hik : i < k
    · simpa only [R', A', Function.update_of_ne (show i ≠ k + 1 by omega),
        Function.update_of_ne (show i + 1 ≠ k + 1 by omega)]
        using hsteps i hik
    · have heq : i = k := by omega
      subst i
      simpa [R', A', hR, hA, show k ≠ k + 1 by omega] using hstep

/-- The total increase in random bits is bounded by the sum of the per-stage
logarithmic costs. -/
theorem MIPResourceChain.exists_randomnessBound {k : ℕ} {r₀ a₀ r a : ℕ → ℕ}
    (h : MIPResourceChain k r₀ a₀ r a) :
    ∃ (A : ℕ → ℕ → ℕ) (C : ℕ → ℝ), A 0 = a₀ ∧ A k = a ∧ (∀ i < k, 0 < C i) ∧
      ∀ n : ℕ, (r n : ℝ) ≤ (r₀ n : ℝ) +
        ∑ i ∈ Finset.range k, C i * Real.log ((A i n : ℝ) + 2) := by
  classical
  obtain ⟨R, A, hR₀, hA₀, hR, hA, hsteps⟩ := h
  have hcost (i : ℕ) : ∃ C : ℝ, i < k → 0 < C ∧
      ∀ n, (R (i + 1) n : ℝ) ≤ (R i n : ℝ) + C * Real.log ((A i n : ℝ) + 2) := by
    by_cases hi : i < k
    · obtain ⟨C, _, _, hC, _, _, hR, _⟩ := hsteps i hi
      exact ⟨C, fun _ => ⟨hC, hR⟩⟩
    · exact ⟨1, fun hi' => (hi hi').elim⟩
  choose C hC using hcost
  refine ⟨A, C, hA₀, hA, fun i hi => (hC i hi).1, fun n => ?_⟩
  have hsum (j : ℕ) (hj : j ≤ k) : (R j n : ℝ) ≤ (r₀ n : ℝ) +
      ∑ i ∈ Finset.range j, C i * Real.log ((A i n : ℝ) + 2) := by
    induction j with
    | zero => simp [hR₀]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hnext := (hC j (Nat.lt_of_succ_le hj)).2 n
      linarith [ih (Nat.le_of_succ_le hj)]
  simpa only [hR] using hsum k le_rfl

/-- Iterating Lemma 4.13 adds three provers per round. The theorem selects the
starting soundness before the instance family and preserves its promise
predicates. Each stage's resource inequalities and the terminal cube
certificates are available to subsequent constructions. -/
theorem exists_iteratedMIPComposition (p k : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
        (r₀ a₀ size₀ : ℕ → ℕ),
        Nonempty (MIP p 1 μ₀ r₀ a₀ Instance Valid Invalid) →
        (∀ η : ℝ, μ₀ < η →
          Nonempty (MIPMembershipCube.{0} p (Lemma413PromiseStmt Instance Valid Invalid)
            lemma413PromiseValid η r₀ a₀ size₀)) →
        ∃ r a size : ℕ → ℕ, MIPResourceChain k r₀ a₀ r a ∧
          Nonempty (MIP (p + 3 * k) 1 μ r a Instance Valid Invalid) ∧
          ∀ η : ℝ, μ < η →
            Nonempty (MIPMembershipCube.{0} (p + 3 * k)
              (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid η r a size) := by
  induction k generalizing μ with
  | zero =>
    refine ⟨μ, hμ, ?_⟩
    intro Instance Valid Invalid r₀ a₀ size₀ hM hC
    refine ⟨r₀, a₀, size₀, ?_, ?_, ?_⟩
    · exact ⟨fun _ => r₀, fun _ => a₀, rfl, rfl, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · simpa using hM
    · simpa using hC
  | succ k ih =>
    obtain ⟨μmid, ηmid, hμmid, hmargin, _, hcompose⟩ := lemma413 μ hμ (p + 3 * k)
    obtain ⟨μ₀, hμ₀, hiter⟩ := ih μmid hμmid
    refine ⟨μ₀, hμ₀, ?_⟩
    intro Instance Valid Invalid r₀ a₀ size₀ hM hC
    obtain ⟨r, a, size, hchain, hMmid, hCmid⟩ := hiter Instance Valid Invalid r₀ a₀ size₀ hM hC
    obtain ⟨C, A, d, hC, hA, hd, r', a', hr', ha', hM', size', hC'⟩ :=
      hcompose r a size Instance Valid Invalid hMmid (hCmid ηmid hmargin)
    refine ⟨r', a', size', hchain.snoc ⟨C, A, d, hC, hA, hd, hr', ha'⟩, ?_, ?_⟩
    · simpa only [Nat.mul_succ, Nat.add_assoc] using hM'
    · intro η hη
      simpa only [Nat.mul_succ, Nat.add_assoc] using hC' η hη.le

/-- Iterate the Corollary 4.6 system while retaining its reduction and its
starting resource bounds. Taking two rounds gives the nine-prover system
used in the first part of Theorem 4.15. -/
theorem corollary46_iteratedMIP (μ : ℝ) (hμ : 0 < μ) (k : ℕ)
    (p : ℕ → ℕ) (hp : ∀ n, 1 ≤ p n)
    (hpPoly : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ, (p n : ℝ) ≤ C * ((n : ℝ) + 2) ^ d) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (r₀ a₀ r a size ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (r₀ n : ℝ)
        ≤ (2 + C / (p (logLogNat n) : ℝ)) * PCP.logInputSize n) ∧
      (∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in Filter.atTop, (a₀ n : ℝ)
        ≤ (2 : ℝ) ^ (C * (Real.log (Real.log n) + 2) ^ d)) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (ell n : ℝ) ≤ (n : ℝ) ^ (2 + 1 / (p (logLogNat n) : ℝ))) ∧
      MIPResourceChain k r₀ a₀ r a ∧
      Nonempty (MIP (3 + 3 * k) 1 μ r a Instance Valid Invalid) ∧
      (∀ η : ℝ, μ < η → Nonempty (MIPMembershipCube.{0} (3 + 3 * k)
        (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid η r a size)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid instanceLength ell) := by
  obtain ⟨μ₀, hμ₀, hiter⟩ := exists_iteratedMIPComposition 3 k μ hμ
  obtain ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, ell, hr₀, ha₀, hell,
    ⟨M, hpos, hCircuit⟩, hRed⟩ := corollary46 μ₀ hμ₀ p hp hpPoly
  obtain ⟨r, a, size, hchain, hM, hCert⟩ :=
    hiter Instance Valid Invalid r₀ a₀ (fun n => 1000 * (a₀ n) ^ 6) ⟨M⟩
      (fun _ hmargin => mipMembershipCube_of_frontierDecision M hmargin
        (fun n => ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (hpos n))⟩) 16
        (fun n => threeProverDecisionSize_le (a₀ n)) hCircuit)
  exact ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, r, a, size, ell,
    hr₀, ha₀, hell, hchain, hM, hCert, hRed⟩

/-- Iterate the Corollary 4.7 system with its corrected length exponent and
its reduction. Three rounds give the twelve-prover system used in the
second part of Theorem 4.15. -/
theorem corollary47_iteratedMIP (μ : ℝ) (hμ : 0 < μ) (k : ℕ) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (r₀ a₀ r a size ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (r₀ n : ℝ)
        ≤ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n) * PCP.logInputSize n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (a₀ n : ℝ)
        ≤ (2 : ℝ) ^ (C * PCP.BSVW03.sqrtLog n * Real.log (Real.log n))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (ell n : ℝ)
        ≤ (n : ℝ) ^ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n)) ∧
      MIPResourceChain k r₀ a₀ r a ∧
      Nonempty (MIP (3 + 3 * k) 1 μ r a Instance Valid Invalid) ∧
      (∀ η : ℝ, μ < η → Nonempty (MIPMembershipCube.{0} (3 + 3 * k)
        (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid η r a size)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid instanceLength ell) := by
  obtain ⟨μ₀, hμ₀, hiter⟩ := exists_iteratedMIPComposition 3 k μ hμ
  obtain ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, ell, hr₀, ha₀, hell,
    ⟨M, hpos, hCircuit⟩, hRed⟩ := corollary47 μ₀ hμ₀
  obtain ⟨r, a, size, hchain, hM, hCert⟩ :=
    hiter Instance Valid Invalid r₀ a₀ (fun n => 1000 * (a₀ n) ^ 6) ⟨M⟩
      (fun _ hmargin => mipMembershipCube_of_frontierDecision M hmargin
        (fun n => ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (hpos n))⟩) 16
        (fun n => threeProverDecisionSize_le (a₀ n)) hCircuit)
  exact ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, r, a, size, ell,
    hr₀, ha₀, hell, hchain, hM, hCert, hRed⟩

end PCP.GoldreichSudan
