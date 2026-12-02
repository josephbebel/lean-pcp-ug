import PCP.BGHSV05.Arithmetization

namespace PCP.HarshaSudan

/-! ### Algebraic circuit substitution -/

/-- Substitute an algebraic circuit for each free input wire.  A `letIn`-bound wire remains
fresh, while every substituted circuit is lifted into the old portion of the extended scope. -/
def algCircuitSubstitute {K : Type*} {n m : ℕ}
    (env : Fin n → PCP.BGHSV05.AlgCircuit K m) :
    PCP.BGHSV05.AlgCircuit K n → PCP.BGHSV05.AlgCircuit K m
  | .var i => env i
  | .const x => .const x
  | .add a b => .add (algCircuitSubstitute env a) (algCircuitSubstitute env b)
  | .mul a b => .mul (algCircuitSubstitute env a) (algCircuitSubstitute env b)
  | .letIn e b =>
      let env' : Fin (n + 1) → PCP.BGHSV05.AlgCircuit K (m + 1) :=
        Fin.lastCases (.var (Fin.last m))
          (fun i => (env i).mapVar Fin.castSucc)
      .letIn (algCircuitSubstitute env e) (algCircuitSubstitute env' b)

/-- Circuit substitution evaluates by first evaluating every substituted input circuit. -/
theorem algCircuitSubstitute_eval
    {K : Type*} [CommRing K] {n m : ℕ}
    (env : Fin n → PCP.BGHSV05.AlgCircuit K m)
    (C : PCP.BGHSV05.AlgCircuit K n) (values : Fin m → K) :
    (algCircuitSubstitute env C).eval values =
      C.eval (fun i => (env i).eval values) := by
  induction C generalizing m with
  | var i => rfl
  | const x => rfl
  | add a b iha ihb => simp [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.eval, iha, ihb]
  | mul a b iha ihb => simp [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.eval, iha, ihb]
  | letIn e b ihe ihb =>
      simp only [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.eval]
      rw [ihb]
      have he : (algCircuitSubstitute env e).eval values =
          e.eval (fun i => (env i).eval values) := ihe env values
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [PCP.BGHSV05.AlgCircuit.eval, he]
      · intro j
        simp [PCP.BGHSV05.AlgCircuit.eval_mapVar]

/-- Substitution grows algebraic size by at most the maximum substituted-input size. -/
theorem algCircuitSubstitute_size_le
    {K : Type*} [CommRing K] {n m : ℕ}
    (env : Fin n → PCP.BGHSV05.AlgCircuit K m)
    (C : PCP.BGHSV05.AlgCircuit K n) (S : ℕ) (hS : 1 ≤ S)
    (henv : ∀ i, (env i).size ≤ S) :
    (algCircuitSubstitute env C).size ≤ C.size * S := by
  induction C generalizing m with
  | var i =>
      simpa [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.size] using henv i
  | const x =>
      simp [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.size]
      omega
  | add a b iha ihb =>
      have ha := iha env henv
      have hb := ihb env henv
      simp only [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.size]
      have hstep :
          (algCircuitSubstitute env a).size + (algCircuitSubstitute env b).size + 1 ≤
            a.size * S + b.size * S + 1 := by omega
      have halg : a.size * S + b.size * S + 1 ≤
          (a.size + b.size + 1) * S := by
        rw [Nat.add_mul, Nat.add_mul]
        omega
      exact hstep.trans halg
  | mul a b iha ihb =>
      have ha := iha env henv
      have hb := ihb env henv
      simp only [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.size]
      have hstep :
          (algCircuitSubstitute env a).size + (algCircuitSubstitute env b).size + 1 ≤
            a.size * S + b.size * S + 1 := by omega
      have halg : a.size * S + b.size * S + 1 ≤
          (a.size + b.size + 1) * S := by
        rw [Nat.add_mul, Nat.add_mul]
        omega
      exact hstep.trans halg
  | letIn e b ihe ihb =>
      let env' : Fin (_ + 1) → PCP.BGHSV05.AlgCircuit K (m + 1) :=
        Fin.lastCases (.var (Fin.last m))
          (fun i => (env i).mapVar Fin.castSucc)
      have he := ihe env henv
      have henv' : ∀ i, (env' i).size ≤ S := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [env', PCP.BGHSV05.AlgCircuit.size]
          omega
        · intro j
          simp [env']
          exact henv j
      have hb := ihb env' henv'
      simp only [algCircuitSubstitute, PCP.BGHSV05.AlgCircuit.size]
      have hstep :
          (algCircuitSubstitute env e).size + (algCircuitSubstitute env' b).size ≤
            e.size * S + b.size * S := by omega
      have halg : e.size * S + b.size * S = (e.size + b.size) * S := by
        rw [Nat.add_mul]
      exact hstep.trans_eq halg

end PCP.HarshaSudan
