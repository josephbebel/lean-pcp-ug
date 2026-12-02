import PCP.DHK.Machine.Circuit.Eval

/-!
# Fuel for the circuit evaluator

Every successful call of `evalAlgCircuitAux` consumes input, so any fuel above the input
length gives the same result (`evalAlgCircuitAux_fuel_stable`).
-/

namespace PCP.DHK.Encoding

open PCP.HPS.QuadEq (readUnary readUnary_eq_some_iff unaryBits)

/-- Every successful recursive evaluation consumes a nonempty prefix of its input. -/
theorem evalAlgCircuitAux_consumes {fuel p fieldBits n : ℕ} {env : Fin n → ℕ}
    {bits tail : List Bool} {value : ℕ}
    (h : evalAlgCircuitAux fuel p fieldBits n env bits = some (value, tail)) :
    ∃ consumed, consumed ++ tail = bits ∧ 0 < consumed.length := by
  induction fuel generalizing n env bits value tail with
  | zero => simp [evalAlgCircuitAux] at h
  | succ fuel ih =>
      rw [evalAlgCircuitAux] at h
      simp only [bind] at h
      obtain ⟨⟨tag, rest⟩, htag, h⟩ := Option.bind_eq_some_iff.mp h
      have heq := (readUnary_eq_some_iff bits tag rest).mp htag
      have hlen : 0 < (unaryBits tag).length := by simp [unaryBits]
      suffices ∃ consumed, consumed ++ tail = rest from by
        obtain ⟨consumed, hp⟩ := this
        refine ⟨unaryBits tag ++ consumed, ?_, ?_⟩
        · rw [List.append_assoc, hp, ← heq]
        · simp only [List.length_append]
          omega
      split at h
      · obtain ⟨⟨i, rest'⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
          exact ⟨unaryBits i, ((readUnary_eq_some_iff rest i rest').mp hi).symm⟩
        · contradiction
      · split at h
        · cases h
          exact ⟨rest.take fieldBits, List.take_append_drop fieldBits rest⟩
        · contradiction
      · obtain ⟨⟨a, rest'⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b, tail'⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨pa, hpa, _⟩ := ih ha
        obtain ⟨pb, hpb, _⟩ := ih hb
        exact ⟨pa ++ pb, by rw [List.append_assoc, hpb, hpa]⟩
      · obtain ⟨⟨a, rest'⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b, tail'⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨pa, hpa, _⟩ := ih ha
        obtain ⟨pb, hpb, _⟩ := ih hb
        exact ⟨pa ++ pb, by rw [List.append_assoc, hpb, hpa]⟩
      · obtain ⟨⟨a, rest'⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨pa, hpa, _⟩ := ih ha
        obtain ⟨pb, hpb, _⟩ := ih h
        exact ⟨pa ++ pb, by rw [List.append_assoc, hpb, hpa]⟩
      · contradiction

/-- Any two fuels strictly above the input length give the same result, also when the input is
malformed and evaluation fails. -/
theorem evalAlgCircuitAux_fuel_stable (fuel other p fieldBits n : ℕ) (env : Fin n → ℕ)
    (bits : List Bool) (hf : bits.length < fuel) (ho : bits.length < other) :
    evalAlgCircuitAux fuel p fieldBits n env bits =
      evalAlgCircuitAux other p fieldBits n env bits := by
  induction fuel generalizing other n env bits with
  | zero => omega
  | succ fuel ih =>
      cases other with
      | zero => omega
      | succ other =>
          cases hd : readUnary bits with
          | none => simp [evalAlgCircuitAux, hd]
          | some decoded =>
              obtain ⟨tag, rest⟩ := decoded
              have heq := (readUnary_eq_some_iff bits tag rest).mp hd
              have hlen : rest.length < bits.length := by
                rw [heq]
                simp [unaryBits]
                omega
              have hfirst := ih other n env rest (by omega) (by omega)
              simp only [evalAlgCircuitAux, hd, bind, Option.bind_some]
              split
              · rfl
              · rfl
              · rw [hfirst]
                cases ha : evalAlgCircuitAux other p fieldBits n env rest with
                | none => rfl
                | some result =>
                    obtain ⟨a, tail⟩ := result
                    obtain ⟨consumed, hc, hpos⟩ := evalAlgCircuitAux_consumes ha
                    have htail : tail.length < rest.length := by
                      rw [← hc, List.length_append]
                      omega
                    simp only [Option.bind_some]
                    rw [ih other n env tail (by omega) (by omega)]
              · rw [hfirst]
                cases ha : evalAlgCircuitAux other p fieldBits n env rest with
                | none => rfl
                | some result =>
                    obtain ⟨a, tail⟩ := result
                    obtain ⟨consumed, hc, hpos⟩ := evalAlgCircuitAux_consumes ha
                    have htail : tail.length < rest.length := by
                      rw [← hc, List.length_append]
                      omega
                    simp only [Option.bind_some]
                    rw [ih other n env tail (by omega) (by omega)]
              · rw [hfirst]
                cases ha : evalAlgCircuitAux other p fieldBits n env rest with
                | none => rfl
                | some result =>
                    obtain ⟨a, tail⟩ := result
                    obtain ⟨consumed, hc, hpos⟩ := evalAlgCircuitAux_consumes ha
                    have htail : tail.length < rest.length := by
                      rw [← hc, List.length_append]
                      omega
                    simp only [Option.bind_some]
                    exact ih other (n + 1) (Fin.snoc env a) tail (by omega) (by omega)
              · rfl

end PCP.DHK.Encoding
