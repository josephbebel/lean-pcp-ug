import PCP.HarshaSudan.AroraSafra.FrontierTseitinCNF
import PCP.HarshaSudan.AnswerEncoding

namespace PCP.HarshaSudan.AroraSudan

open AroraSafra
open Cslib.Circuits.Boolean

/-- A bounded 3CNF certificate for the decision function fed to a composition step. -/
def CubeDecisionCertificate {n : ℕ} (g : Answer n → Bool) (s : ℕ) : Prop :=
  ∃ (W : ℕ) (Φ : ThreeCNF (Fin W)) (_ : Nonempty Φ.Clause) (inp : Fin n → Fin W),
    W ≤ tseitinBound n s ∧ Fintype.card Φ.Clause ≤ tseitinBound n s ∧
    Function.Injective inp ∧
    (∀ α, Φ.Sat α → g (fun i => α (inp i)) = true) ∧
    (∀ x, g x = true → ∃ α, (∀ i, α (inp i) = x i) ∧ Φ.Sat α)

theorem cubeDecisionCertificate_of_frontier {n : ℕ} [NeZero n]
    {g : Answer n → Bool} {s : ℕ}
    (c : Cslib.Circuits.Circuit signature n 1) (hsize : c.size ≤ s)
    (heval : ∀ x, c.eval interpretation x 0 = g x) :
    CubeDecisionCertificate g s := by
  rw [← funext heval]
  exact exists_threeCNF_of_frontierCircuit c s hsize

theorem CubeDecisionCertificate.mono {n : ℕ} {g : Answer n → Bool} {s t : ℕ}
    (h : CubeDecisionCertificate g s) (hst : s ≤ t) : CubeDecisionCertificate g t := by
  obtain ⟨W, Φ, hne, inp, hW, hκ, hinp, hsound, hcomplete⟩ := h
  have hbound : tseitinBound n s ≤ tseitinBound n t := by
    unfold tseitinBound
    omega
  exact ⟨W, Φ, hne, inp, hW.trans hbound, hκ.trans hbound, hinp, hsound, hcomplete⟩

/-- An MIP with the bounded decision certificates required by the cube composition. -/
structure MIPMembershipCube.{u} (p : ℕ) (Stmt : ℕ → Type) (Lang : ∀ n, Stmt n → Prop)
    (ε : ℝ) (r a size : ℕ → ℕ) where
  membership : MIPMembership.{u} p Stmt Lang 1 ε r a
  answerNeZero : ∀ n, NeZero (p * a n)
  sizeExponent : ℕ
  size_le : ∀ n, size n ≤ (a n + 2) ^ sizeExponent
  decision : ∀ n φ R, CubeDecisionCertificate ((membership.verifier n).decisionFunction φ R)
    (size n)

end PCP.HarshaSudan.AroraSudan
