import PCP.BGHSV04.Basic
import PCP.HPS.CircuitOfPredicate

/-!
# An arbitrary predicate on `K` bits, presented as a Circuit Value instance

`PCP.HPS.exists_circuit_of_predicate_numVars` realizes any Boolean predicate on `K ≥ 1` bits by a
straight-line circuit of any prescribed size at least `2^K·(K+2)+K+3`. This file restates that in
the pair-language form used by `PCP.BGHSV04.exists_mainConstruct`: for every predicate `Q` on
implicit inputs of length `K` there is a `PCP.BGHSV04.CircuitValueInput n` whose Circuit Value
membership is exactly `Q`, provided the size parameter `n` is at least `2^K·(K+2)+K+3`
(`exists_circuitValueInput_of_predicate`).

This presents an arbitrary pair language on `K` bits as Circuit Value, one of the inputs of
`PCP.BGHSV05.exists_theorem26_basicIngredients`.
-/

namespace PCP.BGHSV04

section

noncomputable section

/-- The Boolean encoding `circuitValueLanguage` puts on an implicit input is a round trip. -/
theorem binEncode_decode (v : Fin 2) :
    (if (decide (v = 1) : Bool) = true then (1 : Fin 2) else 0) = v := by
  fin_cases v <;> simp

/-- **Every predicate on implicit inputs of length `K` is a Circuit Value instance.**

If `0 < K ≤ n` and `2^K·(K+2)+K+3 ≤ n`, there is a circuit `C` on `K + n` variables such that an
implicit input `y` of length `n` is in `circuitValueLanguage n` at `(K, C)` iff `Q` holds on the
first `K` bits of `y`. The circuit comes from `PCP.HPS.exists_circuit_of_predicate_numVars`. -/
theorem exists_circuitValueInput_of_predicate {K n : ℕ} (hK : 0 < K) (hKn : K ≤ n)
    (hn : 2 ^ K * (K + 2) + K + 3 ≤ n) (Q : (Fin K → Fin 2) → Prop) :
    ∃ (C : PCP.Circuit K) (hnum : C.numVars = K + n),
      ∀ y : ImplicitInput n 1,
        circuitValueLanguage n ⟨⟨K, hKn⟩, ⟨C, hnum⟩⟩ y ↔ Q (fun i => y (Fin.castLE hKn i)) := by
  classical
  obtain ⟨C, hnum, hC⟩ :=
    PCP.HPS.exists_circuit_of_predicate_numVars (N := n) hK hn
      (fun b => decide (Q (fun i => if b i then (1 : Fin 2) else 0)))
  refine ⟨C, hnum, fun y => ?_⟩
  have hfun : (fun i => if (decide (y (Fin.castLE hKn i) = 1) : Bool) = true then (1 : Fin 2)
      else 0) = fun i => y (Fin.castLE hKn i) := by
    funext i
    exact binEncode_decode _
  show C.satByInput (fun i => decide (y (Fin.castLE hKn i) = 1)) ↔ _
  rw [hC, decide_eq_true_eq, hfun]

end

end

end PCP.BGHSV04
