import PCP.BGHSV05.CSP.GuardedCarrier
import PCP.BGHSV05.MultiTape.Coloring
import PCP.BGHSV05.MultiTape.FrontierControl

/-!
# Guarded algebraic CSPs for native multitape machines

The local bounded-halting construction and input-guarded arithmetization apply directly to a CSLib
machine. The field slack and width constants depend only on the machine's coloring alphabet.
-/

namespace PCP.BGHSV05

open Turing

/-- A native machine that halts on all length-`K` inputs within `B` steps has a guarded
univariate algebraic CSP at every scale covering the run and its input setup. -/
theorem exists_frontierGuardedUniAlgCSP {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ∃ cBits cW : ℕ, 0 < cBits ∧ 0 < cW ∧
      ∀ (K u B : ℕ) (hK : K < 2 ^ u), 2 * K + 3 + B ≤ 2 * 2 ^ u →
        (∀ w : Fin K → Bool, (tm.runFrom (tm.initCfg (List.ofFn w)) B).state = none) →
        ∃ P : UniAlgCSP u 18,
          (∀ w : Fin K → Bool,
            (tm.runFrom (tm.initCfg (List.ofFn w)) B).output = [true] ↔
              P.Accepts' K hK.le w) ∧
          P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽 ∧
          Module.finrank P.𝔹 P.𝔽 ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
          (∀ i : Fin 18, P.slope i ≠ 0) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
            ∃ z, P.inputConsistency K hK.le z (fun x => A.eval x)) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
            (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) := by
  classical
  let : NeZero (k + 2) := ⟨by omega⟩
  let M := frontierBHMachine tm
  let C := multiL47Coloring M
  refine ⟨3 * Fintype.card C.Color + 1, 6 * Fintype.card C.Color + 22, by omega, by omega, ?_⟩
  intro K u B hK hB hhalt
  obtain ⟨P, -, hEquiv, hslopes, hslack, hwidth, hinput, hdegree⟩ :=
    exists_inputGuardedUniAlgCSP_width C hK
  refine ⟨P, ?_, hslack, hwidth, hslopes, hinput, hdegree⟩
  intro w
  exact (frontierBH_accepts_iff tm w u B hK hB (hhalt w)).symm.trans
    ((multiAccepts_iff_multiAccepts' M u K w hK).trans (hEquiv w))

end PCP.BGHSV05
