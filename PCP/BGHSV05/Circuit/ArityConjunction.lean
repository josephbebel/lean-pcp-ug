import PCP.BGHSV05.Circuit.ArityProgram

/-!
# One step of the conjunction chain

The straight-line program `conjProgram` of `PCP.BGHSV05.Circuit.ArityPresentation` evaluates checks
`Q 0, …, Q (m-1)` of arity `k`, each read at an injective tuple of coordinates, and conjoins their
verdicts. This file builds one step of it: `checkSplice` splices the DNF program of one check into
an accumulator program `p` at the coordinates the check reads, and `conjStep` then folds the
check's output into `p`'s output with one `and` gate, adding `2 ^ k * (k + 2) + k + 4` gates
(`conjStep_numGates`) and computing the conjunction (`conjStep_val_out`).

Since the per-check cost does not depend on the number of checks, the whole chain has size linear
in `m` at fixed arity `k`.
-/

namespace PCP.BGHSV05
section
open PCP.HPS

noncomputable section

variable {K k : ℕ}

/-! ## One check -/

/-- The program `p` with the DNF program of `P` spliced in at the coordinates `s`. -/
def checkSplice (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) : RawProgram K :=
  splice p (DnfCircuit.prog hk P) (wireOf s)
    (fun _ hv => lt_of_lt_of_le (wireOf_lt s hv) (Nat.le_add_right _ _)) (wireOf_injOn hs)

theorem checkSplice_numGates (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) :
    (checkSplice hk p P hs).numGates = p.numGates + (2 ^ k * (k + 2) + k + 3) := by
  show p.numGates + (DnfCircuit.prog hk P).numGates = _
  rw [prog_numGates]

theorem checkSplice_out_ge (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) :
    K + p.numGates ≤ (checkSplice hk p P hs).out :=
  splice_out_ge _ _ _ _ _ (prog_out_ge hk P)

theorem checkSplice_val_lt (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) (inp : Fin K → Bool) {v : ℕ}
    (hv : v < K + p.numGates) : (checkSplice hk p P hs).val inp v = p.val inp v :=
  splice_val_outer _ _ _ _ _ inp v hv

theorem checkSplice_val_out (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) (inp : Fin K → Bool) :
    (checkSplice hk p P hs).val inp (checkSplice hk p P hs).out
      = P fun i => p.val inp (s i) := by
  rw [checkSplice, splice_val_out, prog_val_out]
  congr 1
  funext i
  simp [wireOf, i.2]

/-! ## Folding the check into the accumulator -/

theorem conjStep_hw (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) :
    ∀ v, v < 2 → (if v = 0 then p.out else (checkSplice hk p P hs).out)
      < K + (checkSplice hk p P hs).numGates := by
  intro v _
  by_cases h : v = 0
  · simp only [h, ↓reduceIte]
    have h1 := p.out_lt
    have h2 := checkSplice_numGates hk p P hs
    omega
  · simp only [h, ↓reduceIte]
    exact (checkSplice hk p P hs).out_lt

theorem conjStep_hinj (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) :
    ∀ u v, u < 2 → v < 2 → u ≠ v →
      (if u = 0 then p.out else (checkSplice hk p P hs).out)
        ≠ (if v = 0 then p.out else (checkSplice hk p P hs).out) := by
  have hne : p.out ≠ (checkSplice hk p P hs).out := by
    have h1 := p.out_lt
    have h2 := checkSplice_out_ge hk p P hs
    omega
  intro u v hu hv huv
  rcases (by omega : u = 0 ∨ u = 1) with h | h <;>
    rcases (by omega : v = 0 ∨ v = 1) with h' | h' <;> subst h <;> subst h' <;>
      simp_all [Ne.symm hne]

/-- The accumulator `p` with the check `P`, read at the coordinates `s`, conjoined in. -/
def conjStep (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) : RawProgram K :=
  splice (checkSplice hk p P hs) andGadget
    (fun v => if v = 0 then p.out else (checkSplice hk p P hs).out)
    (conjStep_hw hk p P hs) (conjStep_hinj hk p P hs)

theorem conjStep_numGates (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) :
    (conjStep hk p P hs).numGates = p.numGates + (2 ^ k * (k + 2) + k + 4) := by
  show (checkSplice hk p P hs).numGates + andGadget.numGates = _
  rw [checkSplice_numGates]
  show p.numGates + (2 ^ k * (k + 2) + k + 3) + 1 = _
  omega

theorem conjStep_val_out (hk : 0 < k) (p : RawProgram K) (P : (Fin k → Bool) → Bool)
    {s : Fin k → Fin K} (hs : Function.Injective s) (inp : Fin K → Bool) :
    (conjStep hk p P hs).val inp (conjStep hk p P hs).out
      = (p.val inp p.out && P fun i => inp (s i)) := by
  rw [conjStep, splice_val_out, andGadget_val]
  have hzero : ((0 : Fin 2) : ℕ) = 0 := rfl
  have hone : ((1 : Fin 2) : ℕ) = 1 := rfl
  simp only [hzero, hone, ↓reduceIte, one_ne_zero]
  rw [checkSplice_val_lt hk p P hs inp p.out_lt, checkSplice_val_out]
  congr 2
  funext i
  exact p.val_input inp (s i).2

end

end
end PCP.BGHSV05
