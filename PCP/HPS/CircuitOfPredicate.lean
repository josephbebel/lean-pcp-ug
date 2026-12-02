import PCP.HPS.DnfLayout

/-!
# Every Boolean predicate on `k ≥ 1` bits is computed by a `PCP.Circuit k`

This file proves the semantics of the DNF layout of `PCP.HPS.DnfLayout` and concludes

* `PCP.HPS.exists_circuit_of_predicate` — for every `P : (Fin k → Bool) → Bool` with `k ≥ 1`
  there is a `PCP.Circuit k` accepting exactly the inputs `P` accepts, with
  `numVars = k + (2^k·(k+2)+k+3)`;
* `PCP.HPS.exists_circuit_of_predicate_numVars` — the same at any prescribed `numVars = k + N`
  above that size, which is the shape `PCP.BGHSV04.CircuitValueInput` asks for.

The hypothesis `k ≥ 1` is needed: `PCP.Circuit 0` is empty
(`PCP.HPS.not_nonempty_circuit_zero`), because its first gate would have to reference a variable
with index `< 0`.
-/

namespace PCP.HPS

namespace DnfCircuit

noncomputable section

variable {k : ℕ}

/-- Row `a` and the input agree on all coordinates `< m`. -/
def agree (k a : ℕ) (inp : Fin k → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => agree k a inp m && (bitOf (row k a) m == bitOf inp m)

/-- Some row `b < m` equals the input and is accepted by `P`. -/
def hit (k : ℕ) (P : (Fin k → Bool) → Bool) (inp : Fin k → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => hit k P inp m || (P (row k m) && agree k m inp k)

theorem rowVar_eq (k a j : ℕ) : rowBase k a + j = k + (k + 2 + (a * (k + 2) + j)) := by
  unfold rowBase; ring

theorem rowGateIdx_lt {a j : ℕ} (ha : a < 2 ^ k) (hj : j < k + 2) :
    k + 2 + (a * (k + 2) + j) < gateCount k := by
  have := rowOffset_lt ha hj
  unfold gateCount
  omega

theorem rowGate_chain_zero (hk : 0 < k) (P : (Fin k → Bool) → Bool) (a v : ℕ) :
    rowGate k P a 0 v = .and (2 * k + 1) (litIdx k a 0) := by
  simp [rowGate, hk]

theorem rowGate_chain_succ (P : (Fin k → Bool) → Bool) (a j v : ℕ) (hj : j + 1 < k) :
    rowGate k P a (j + 1) v = .and (v - 1) (litIdx k a (j + 1)) := by
  simp [rowGate, hj]

theorem rowGate_select (P : (Fin k → Bool) → Bool) (a v : ℕ) :
    rowGate k P a k v = .not (if P (row k a) then v - 1 else 2 * k) := by
  simp [rowGate]

theorem rowGate_acc (P : (Fin k → Bool) → Bool) (a v : ℕ) :
    rowGate k P a (k + 1) v = .and (if a = 0 then 2 * k + 1 else v - (k + 2)) (v - 1) := by
  simp [rowGate]

variable (hk : 0 < k) (P : (Fin k → Bool) → Bool) (inp : Fin k → Bool)

theorem val_neg {i : ℕ} (hi : i < k) : (prog hk P).val inp (k + i) = !(bitOf inp i) := by
  have ht : i < gateCount k := by unfold gateCount; omega
  rw [(prog hk P).val_not inp ht (gateAt_neg P hi), (prog hk P).val_input inp hi]
  unfold bitOf
  simp [hi]

theorem val_false : (prog hk P).val inp (2 * k) = false := by
  have ht : k < gateCount k := by unfold gateCount; omega
  have h2 : 2 * k = k + k := by ring
  have hkk : (prog hk P).val inp k = !(bitOf inp 0) := by
    simpa using val_neg hk P inp (show (0 : ℕ) < k from hk)
  rw [h2, (prog hk P).val_and inp ht (gateAt_false P hk), (prog hk P).val_input inp hk, hkk]
  unfold bitOf
  simp [hk]

theorem val_true : (prog hk P).val inp (2 * k + 1) = true := by
  have ht : k + 1 < gateCount k := by unfold gateCount; omega
  have h2 : 2 * k + 1 = k + (k + 1) := by ring
  rw [h2, (prog hk P).val_not inp ht (gateAt_true P hk), val_false hk P inp]
  rfl

theorem val_lit (a : ℕ) {j : ℕ} (hj : j < k) :
    (prog hk P).val inp (litIdx k a j) = (bitOf (row k a) j == bitOf inp j) := by
  cases hb : bitOf (row k a) j with
  | true =>
      rw [show litIdx k a j = j by simp [litIdx, hb], (prog hk P).val_input inp hj]
      simp [bitOf, hj]
  | false =>
      rw [show litIdx k a j = k + j by simp [litIdx, hb], val_neg hk P inp hj]
      simp

/-- The chain of conjunctions in the block for row `a` accumulates coordinatewise agreement. -/
theorem val_chain (a : ℕ) (ha : a < 2 ^ k) :
    ∀ j, j < k → (prog hk P).val inp (rowBase k a + j) = agree k a inp (j + 1) := by
  intro j
  induction j with
  | zero =>
      intro _
      have ht : k + 2 + (a * (k + 2) + 0) < gateCount k := rowGateIdx_lt ha (by omega)
      rw [rowVar_eq, (prog hk P).val_and inp ht
          ((gateAt_row P ha (by omega)).trans (rowGate_chain_zero hk P a _)),
        val_true hk P inp, val_lit hk P inp a hk]
      simp [agree]
  | succ j ih =>
      intro hj
      have ht : k + 2 + (a * (k + 2) + (j + 1)) < gateCount k := rowGateIdx_lt ha (by omega)
      rw [rowVar_eq, (prog hk P).val_and inp ht
          ((gateAt_row P ha (by omega)).trans (rowGate_chain_succ P a j _ hj)),
        show rowBase k a + (j + 1) - 1 = rowBase k a + j by omega, ih (by omega),
        val_lit hk P inp a hj]
      rfl

/-- The negation gate of the block for row `a` reports that row `a` is *not* a witness. -/
theorem val_select (a : ℕ) (ha : a < 2 ^ k) :
    (prog hk P).val inp (rowBase k a + k) = !(P (row k a) && agree k a inp k) := by
  have ht : k + 2 + (a * (k + 2) + k) < gateCount k := rowGateIdx_lt ha (by omega)
  rw [rowVar_eq, (prog hk P).val_not inp ht
      ((gateAt_row P ha (by omega)).trans (rowGate_select P a _))]
  cases hP : P (row k a) with
  | true =>
      rw [show (if true = true then rowBase k a + k - 1 else 2 * k) = rowBase k a + (k - 1) by
            simp; omega,
        val_chain hk P inp a ha (k - 1) (by omega), show k - 1 + 1 = k by omega]
      simp
  | false =>
      rw [show (if false = true then rowBase k a + k - 1 else 2 * k) = 2 * k by simp,
        val_false hk P inp]
      simp

/-- The last gate of the block for row `a` accumulates the negated disjunction over rows `≤ a`. -/
theorem val_acc : ∀ a, a < 2 ^ k →
    (prog hk P).val inp (rowBase k a + (k + 1)) = !(hit k P inp (a + 1)) := by
  intro a
  induction a with
  | zero =>
      intro ha
      have ht : k + 2 + (0 * (k + 2) + (k + 1)) < gateCount k := rowGateIdx_lt ha (by omega)
      rw [rowVar_eq, (prog hk P).val_and inp ht
          ((gateAt_row P ha (by omega)).trans (rowGate_acc P 0 _)),
        show (if (0 : ℕ) = 0 then 2 * k + 1 else rowBase k 0 + (k + 1) - (k + 2))
            = 2 * k + 1 by simp,
        show rowBase k 0 + (k + 1) - 1 = rowBase k 0 + k by omega,
        val_true hk P inp, val_select hk P inp 0 ha]
      simp [hit]
  | succ a ih =>
      intro ha
      have hne : ¬((a + 1 : ℕ) = 0) := by omega
      have ht : k + 2 + ((a + 1) * (k + 2) + (k + 1)) < gateCount k := rowGateIdx_lt ha (by omega)
      rw [rowVar_eq, (prog hk P).val_and inp ht
          ((gateAt_row P ha (by omega)).trans (rowGate_acc P (a + 1) _)),
        show (if (a + 1 : ℕ) = 0 then 2 * k + 1 else rowBase k (a + 1) + (k + 1) - (k + 2))
            = rowBase k a + (k + 1) by
          simp only [hne, ↓reduceIte, rowBase_succ]; omega,
        show rowBase k (a + 1) + (k + 1) - 1 = rowBase k (a + 1) + k by omega,
        ih (by omega), val_select hk P inp (a + 1) ha]
      simp [hit]

theorem val_out : (prog hk P).val inp (rowBase k (2 ^ k)) = hit k P inp (2 ^ k) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have ht : k + 2 + rowGateCount k < gateCount k := by unfold gateCount; omega
  have hvar : rowBase k (2 ^ k) = k + (k + 2 + rowGateCount k) := by
    unfold rowBase rowGateCount; ring
  have hb : rowBase k (2 ^ k) - 1 = rowBase k (2 ^ k - 1) + (k + 1) := by
    have h1 : rowBase k (2 ^ k - 1 + 1) = rowBase k (2 ^ k - 1) + (k + 2) := rowBase_succ k _
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega] at h1
    omega
  rw [hvar, (prog hk P).val_not inp ht (gateAt_output P hk), hb,
    val_acc hk P inp (2 ^ k - 1) (by omega), show 2 ^ k - 1 + 1 = 2 ^ k by omega]
  simp

/-! ### Reading off the truth table -/

theorem agree_eq_true_iff (a : ℕ) :
    ∀ m, agree k a inp m = true ↔ ∀ i : Fin k, (i : ℕ) < m → row k a i = inp i := by
  intro m
  induction m with
  | zero => simp [agree]
  | succ m ih =>
      constructor
      · intro h i hi
        rw [agree, Bool.and_eq_true] at h
        rcases Nat.lt_or_ge (i : ℕ) m with hlt | hge
        · exact ih.1 h.1 i hlt
        · have him : (i : ℕ) = m := by omega
          have hmk : m < k := him ▸ i.2
          have hb := h.2
          rw [beq_iff_eq] at hb
          simp only [bitOf, hmk, ↓reduceDIte] at hb
          rwa [show (⟨m, hmk⟩ : Fin k) = i from Fin.ext him.symm] at hb
      · intro h
        rw [agree, Bool.and_eq_true]
        refine ⟨ih.2 fun i hi => h i (by omega), ?_⟩
        rw [beq_iff_eq]
        by_cases hm : m < k
        · simpa [bitOf, hm] using h ⟨m, hm⟩ (Nat.lt_succ_self m)
        · simp [bitOf, hm]

theorem agree_full_iff (a : ℕ) : agree k a inp k = true ↔ row k a = inp := by
  rw [agree_eq_true_iff]
  exact ⟨fun h => funext fun i => h i i.2, fun h i _ => by rw [h]⟩

theorem hit_eq_true_iff :
    ∀ m, hit k P inp m = true ↔ ∃ b, b < m ∧ P (row k b) = true ∧ row k b = inp := by
  intro m
  induction m with
  | zero => simp [hit]
  | succ m ih =>
      rw [hit, Bool.or_eq_true, ih, Bool.and_eq_true, agree_full_iff]
      constructor
      · rintro (⟨b, hb, hP, hr⟩ | ⟨hP, hr⟩)
        · exact ⟨b, by omega, hP, hr⟩
        · exact ⟨m, by omega, hP, hr⟩
      · rintro ⟨b, hb, hP, hr⟩
        rcases Nat.lt_or_ge b m with hlt | hge
        · exact Or.inl ⟨b, hlt, hP, hr⟩
        · have : b = m := by omega
          subst this
          exact Or.inr ⟨hP, hr⟩

theorem row_symm_apply (x : Fin k → Bool) : row k ((rowEquiv k).symm x : Fin (2 ^ k)) = x := by
  have hlt : (((rowEquiv k).symm x : Fin (2 ^ k)) : ℕ) < 2 ^ k := Fin.is_lt _
  rw [row]
  simp only [hlt, ↓reduceDIte]
  simp

theorem hit_pow_eq : hit k P inp (2 ^ k) = P inp := by
  rw [Bool.eq_iff_iff, hit_eq_true_iff]
  constructor
  · rintro ⟨b, _, hP, hr⟩
    rwa [hr] at hP
  · intro hP
    refine ⟨(((rowEquiv k).symm inp : Fin (2 ^ k)) : ℕ), Fin.is_lt _, ?_, row_symm_apply inp⟩
    rw [row_symm_apply inp]
    exact hP

/-- The DNF program computes `P`. -/
theorem satByInput_prog_iff : (prog hk P).toCircuit.satByInput inp ↔ P inp = true := by
  rw [RawProgram.satByInput_toCircuit]
  change (prog hk P).val inp (rowBase k (2 ^ k)) = true ↔ _
  rw [val_out hk P inp, hit_pow_eq]

end

end DnfCircuit

/-- `PCP.Circuit 0` is empty: its first gate would have to reference a variable of index `< 0`. -/
theorem not_nonempty_circuit_zero (C : Circuit 0) : False := by
  have hpos : 0 < C.numVars := Nat.lt_of_le_of_lt (Nat.zero_le _) C.output.2
  have ht : (0 : ℕ) < C.numVars - 0 := by omega
  exact Nat.not_lt_zero _ (C.wf ⟨0, ht⟩)

/-- **Every Boolean predicate on `k ≥ 1` bits is computed by a straight-line circuit.**

The circuit is the disjunctive normal form of `P`: it has `2 ^ k * (k + 2) + k + 3` gates, hence
`numVars = k + (2 ^ k * (k + 2) + k + 3)`. -/
theorem exists_circuit_of_predicate {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) :
    ∃ C : Circuit k, C.numVars = k + (2 ^ k * (k + 2) + k + 3) ∧
      ∀ x : Fin k → Bool, (C.satByInput x ↔ P x = true) := by
  refine ⟨(DnfCircuit.prog hk P).toCircuit, ?_, fun x => DnfCircuit.satByInput_prog_iff hk P x⟩
  show k + DnfCircuit.gateCount k = _
  unfold DnfCircuit.gateCount DnfCircuit.rowGateCount
  omega

/-- The same at any prescribed variable count `k + N` above the DNF size — the shape
`PCP.BGHSV04.CircuitValueInput n` asks for, at `N = n`. -/
theorem exists_circuit_of_predicate_numVars {k N : ℕ} (hk : 0 < k)
    (hN : 2 ^ k * (k + 2) + k + 3 ≤ N) (P : (Fin k → Bool) → Bool) :
    ∃ C : Circuit k, C.numVars = k + N ∧ ∀ x : Fin k → Bool, (C.satByInput x ↔ P x = true) := by
  have hle : (DnfCircuit.prog hk P).numGates ≤ N := by
    show DnfCircuit.gateCount k ≤ N
    unfold DnfCircuit.gateCount DnfCircuit.rowGateCount
    omega
  refine ⟨((DnfCircuit.prog hk P).pad hk N hle).toCircuit, rfl, fun x => ?_⟩
  rw [RawProgram.satByInput_toCircuit, ← DnfCircuit.satByInput_prog_iff hk P x,
    RawProgram.satByInput_toCircuit]
  rw [(DnfCircuit.prog hk P).pad_out hk N hle,
    (DnfCircuit.prog hk P).pad_val hk N hle x _ (DnfCircuit.prog hk P).out_lt]

end PCP.HPS
