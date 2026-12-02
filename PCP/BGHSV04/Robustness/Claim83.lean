import PCP.RobustLTC.CBound
import PCP.Composition.PaperSoundness

/-!
# §8.1 Edge-Consistency robustness

This file formalizes the local-distance part of Claim 8.3 of the paper. The five-symbol view
consists of the two components of `P_{i,0}` and the three values read from the adjacent
assignment tables, and the accepting code enforces both edge identities. A violating view is at
least one coordinate away from that code, and a union bound combines the five events that a table
differs from its corrected (polynomial) table with the event that the corrected view satisfies
the edge identities.

The polynomial-identity estimate for the corrected view is the explicit hypothesis `η` of
`edgeConsistency_expectedDistance_ge`; this file proves the Hamming-distance step that uses it.
-/

namespace PCP.BGHSV04
section


open PCP.RobustLTC

noncomputable section

set_option linter.style.haveILetI false

/-- The five-symbol accepting local views for the two edge equations at a point `x`. -/
def edgeConsistencyCode {F Ω : Type*} [Zero F]
    (ψ₀ ψ₁ : Ω → F → F → F → F) (x : Ω) : Set (Fin 5 → F) :=
  {w | w 0 = ψ₀ x (w 2) (w 3) (w 4) ∧
    w 1 = ψ₁ x (w 2) (w 3) (w 4)}

/-- The five-symbol local view: two output components followed by the three edge inputs. -/
def edgeConsistencyView {F Ω : Type*} [Zero F]
    (p₀ p₁ a b₀ b₁ : Ω → F) (x : Ω) : Fin 5 → F :=
  ![p₀ x, p₁ x, a x, b₀ x, b₁ x]

/-- Exact relative distance of an Edge-Consistency view from its accepting local code. -/
def edgeConsistencyDistance {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ₀ ψ₁ : Ω → F → F → F → F) (p₀ p₁ a b₀ b₁ : Ω → F) (x : Ω) : ℝ :=
  distanceToCode (edgeConsistencyCode ψ₀ ψ₁ x)
    (edgeConsistencyView p₀ p₁ a b₀ b₁ x)

/-- The two edge equations always have an accepting five-symbol view. -/
theorem edgeConsistencyCode_nonempty
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ₀ ψ₁ : Ω → F → F → F → F) (x : Ω) :
    (edgeConsistencyCode ψ₀ ψ₁ x).Nonempty := by
  let w : Fin 5 → F := ![ψ₀ x 0 0 0, ψ₁ x 0 0 0, 0, 0, 0]
  refine ⟨w, ?_⟩
  change w 0 = ψ₀ x (w 2) (w 3) (w 4) ∧
    w 1 = ψ₁ x (w 2) (w 3) (w 4)
  simp [w]

/-- A violating five-symbol view is at least `1/5` away from every accepting view. -/
theorem edgeConsistencyDistance_ge_inv_five_of_violation
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ₀ ψ₁ : Ω → F → F → F → F) (p₀ p₁ a b₀ b₁ : Ω → F) (x : Ω)
    (h : ¬ edgeConsistencyView p₀ p₁ a b₀ b₁ x ∈ edgeConsistencyCode ψ₀ ψ₁ x) :
    1 / 5 ≤ edgeConsistencyDistance ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x := by
  have hbound := CBound.distanceToCode_ge_inv_card_of_not_mem
    (edgeConsistencyCode_nonempty ψ₀ ψ₁ x) h
  simpa only [Fintype.card_fin, Nat.cast_ofNat, edgeConsistencyDistance] using hbound

/-- **Claim 8.3, local-distance assembly.**

If each of the five tables differs from its corrected table on at most an `ε` fraction of points,
and the corrected five-symbol view lies in the edge code on at most an `η` fraction, then the
expected distance of the given view from the five-symbol edge code is at least
`(1 - η - 5ε)/5`. -/
theorem edgeConsistency_expectedDistance_ge
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω] [Nonempty Ω]
    (ψ₀ ψ₁ : Ω → F → F → F → F)
    (p₀ p₁ a b₀ b₁ p₀' p₁' a' b₀' b₁' : Ω → F)
    {ε η : ℝ}
    (hclose₀ : Probability.eventProb (fun x => p₀ x ≠ p₀' x) ≤ ε)
    (hclose₁ : Probability.eventProb (fun x => p₁ x ≠ p₁' x) ≤ ε)
    (hclose₂ : Probability.eventProb (fun x => a x ≠ a' x) ≤ ε)
    (hclose₃ : Probability.eventProb (fun x => b₀ x ≠ b₀' x) ≤ ε)
    (hclose₄ : Probability.eventProb (fun x => b₁ x ≠ b₁' x) ≤ ε)
    (hidentity : Probability.eventProb (fun x =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈ edgeConsistencyCode ψ₀ ψ₁ x) ≤ η) :
    (1 - η - 5 * ε) / 5 ≤
      Probability.avg (fun x => edgeConsistencyDistance ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x) := by
  classical
  have hbad : ∀ x,
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∉ edgeConsistencyCode ψ₀ ψ₁ x →
        edgeConsistencyView p₀ p₁ a b₀ b₁ x ∉ edgeConsistencyCode ψ₀ ψ₁ x ∨
          p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
            b₀ x ≠ b₀' x ∨ b₁ x ≠ b₁' x := by
    intro x htarget
    by_contra hne
    push Not at hne
    rcases hne with ⟨hactual, hp₀, hp₁, ha, hb₀, hb₁⟩
    apply htarget
    have hview : edgeConsistencyView p₀' p₁' a' b₀' b₁' x =
        edgeConsistencyView p₀ p₁ a b₀ b₁ x := by
      funext i
      fin_cases i <;> simp [edgeConsistencyView, hp₀, hp₁, ha, hb₀, hb₁]
    rw [hview]
    exact hactual
  have hbadProb : Probability.eventProb (fun x =>
      edgeConsistencyView p₀ p₁ a b₀ b₁ x ∉ edgeConsistencyCode ψ₀ ψ₁ x) ≥
      1 - η - 5 * ε := by
    let T : Ω → Prop := fun x =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∉ edgeConsistencyCode ψ₀ ψ₁ x
    let B : Ω → Prop := fun x =>
      edgeConsistencyView p₀ p₁ a b₀ b₁ x ∉ edgeConsistencyCode ψ₀ ψ₁ x
    let E : Ω → Prop := fun x =>
      p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
        b₀ x ≠ b₀' x ∨ b₁ x ≠ b₁' x
    have hsubset : ∀ x,
        edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∉ edgeConsistencyCode ψ₀ ψ₁ x →
          edgeConsistencyView p₀ p₁ a b₀ b₁ x ∉ edgeConsistencyCode ψ₀ ψ₁ x ∨
            p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
            b₀ x ≠ b₀' x ∨ b₁ x ≠ b₁' x := hbad
    have hTE : ∀ x, T x → B x ∨ E x := by
      intro x hx
      simpa [T, B, E] using hsubset x hx
    have hTle : Probability.eventProb T ≤ Probability.eventProb B + Probability.eventProb E := by
      exact (Probability.eventProb_mono hTE).trans (Probability.eventProb_or_le _ _)
    have hE : Probability.eventProb E ≤ 5 * ε := by
      have h01 := Probability.eventProb_or_le
        (fun x => p₀ x ≠ p₀' x) (fun x => p₁ x ≠ p₁' x)
      have h012 := Probability.eventProb_or_le
        (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x)
        (fun x => a x ≠ a' x)
      have h0123 := Probability.eventProb_or_le
        (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x)
        (fun x => b₀ x ≠ b₀' x)
      have h01234 := Probability.eventProb_or_le
        (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
          b₀ x ≠ b₀' x)
        (fun x => b₁ x ≠ b₁' x)
      dsimp [E]
      have h012' : Probability.eventProb (fun x =>
          p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x) ≤
          Probability.eventProb (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x) +
            Probability.eventProb (fun x => a x ≠ a' x) := by
        simpa only [or_assoc] using h012
      have h0123' : Probability.eventProb (fun x =>
          p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨ b₀ x ≠ b₀' x) ≤
          Probability.eventProb (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x) +
            Probability.eventProb (fun x => b₀ x ≠ b₀' x) := by
        simpa only [or_assoc] using h0123
      have h01234' : Probability.eventProb (fun x =>
          p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
            b₀ x ≠ b₀' x ∨ b₁ x ≠ b₁' x) ≤
          Probability.eventProb (fun x => p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
            b₀ x ≠ b₀' x) + Probability.eventProb (fun x => b₁ x ≠ b₁' x) := by
        simpa only [or_assoc] using h01234
      calc
        Probability.eventProb E ≤
            Probability.eventProb (fun x =>
              p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
                b₀ x ≠ b₀' x) +
              Probability.eventProb (fun x => b₁ x ≠ b₁' x) := h01234'
        _ ≤ ((Probability.eventProb (fun x => p₀ x ≠ p₀' x) +
              Probability.eventProb (fun x => p₁ x ≠ p₁' x)) +
              Probability.eventProb (fun x => a x ≠ a' x) +
              Probability.eventProb (fun x => b₀ x ≠ b₀' x)) +
              Probability.eventProb (fun x => b₁ x ≠ b₁' x) := by
          have hleft : Probability.eventProb (fun x =>
              p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x ∨
                b₀ x ≠ b₀' x) ≤
              ((Probability.eventProb (fun x => p₀ x ≠ p₀' x) +
                Probability.eventProb (fun x => p₁ x ≠ p₁' x)) +
                Probability.eventProb (fun x => a x ≠ a' x)) +
                Probability.eventProb (fun x => b₀ x ≠ b₀' x) := by
            calc
              _ ≤ Probability.eventProb (fun x =>
                  p₀ x ≠ p₀' x ∨ p₁ x ≠ p₁' x ∨ a x ≠ a' x) +
                  Probability.eventProb (fun x => b₀ x ≠ b₀' x) := h0123'
              _ ≤ _ := by linarith [h012', h01]
          linarith [hleft]
        _ ≤ 5 * ε := by linarith
    have htargetBad := Probability.eventProb_not_eq_one_sub
      (fun x => edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈ edgeConsistencyCode ψ₀ ψ₁ x)
    have hTlower : 1 - η ≤ Probability.eventProb T := by
      rw [show T = fun x =>
        ¬ edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈ edgeConsistencyCode ψ₀ ψ₁ x by
          rfl, htargetBad]
      linarith [hidentity]
    change Probability.eventProb B ≥ 1 - η - 5 * ε
    linarith [hTle, hE, hTlower]
  let B : Ω → Prop := fun x =>
    edgeConsistencyView p₀ p₁ a b₀ b₁ x ∉ edgeConsistencyCode ψ₀ ψ₁ x
  have hpoint : ∀ x, B x →
      1 / 5 ≤ edgeConsistencyDistance ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x := by
    intro x hx
    exact edgeConsistencyDistance_ge_inv_five_of_violation ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x hx
  have havg : Probability.avg (fun x => if B x then (1 / 5 : ℝ) else 0) ≤
      Probability.avg (fun x => edgeConsistencyDistance ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x) := by
    apply Probability.avg_le_avg
    intro x
    by_cases hx : B x
    · simpa [hx] using hpoint x hx
    · simp only [hx, ite_false, edgeConsistencyDistance]
      exact distanceToCode_nonneg _ _
  have hindicator : Probability.avg (fun x => if B x then (1 / 5 : ℝ) else 0) =
      (1 / 5 : ℝ) * Probability.eventProb B := by
    unfold Probability.eventProb
    rw [← Probability.avg_mul_left]
    congr 1
    funext x
    by_cases hx : B x <;> simp [hx]
  rw [hindicator] at havg
  change (1 - η - 5 * ε) / 5 ≤ _
  nlinarith [havg, hbadProb]

/--
**Claim 8.3.** With the paper's `8ε` closeness bounds for the five tables and an `ε` bound on
the probability that the corrected view lies in the edge code, the expected distance from the
Edge-Consistency code is at least `(1 - 41ε) / 5`.

This is `edgeConsistency_expectedDistance_ge` with the paper's parameters; the polynomial-identity
argument that bounds the corrected-code event is not part of this statement.
-/
theorem edgeConsistency_expectedDistance_ge_claim83
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω] [Nonempty Ω]
    (ψ₀ ψ₁ : Ω → F → F → F → F)
    (p₀ p₁ a b₀ b₁ p₀' p₁' a' b₀' b₁' : Ω → F)
    {ε : ℝ}
    (hclose₀ : Probability.eventProb (fun x => p₀ x ≠ p₀' x) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x => p₁ x ≠ p₁' x) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x => a x ≠ a' x) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x => b₀ x ≠ b₀' x) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x => b₁ x ≠ b₁' x) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun x =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈ edgeConsistencyCode ψ₀ ψ₁ x) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun x => edgeConsistencyDistance ψ₀ ψ₁ p₀ p₁ a b₀ b₁ x) := by
  have h := edgeConsistency_expectedDistance_ge ψ₀ ψ₁
    p₀ p₁ a b₀ b₁ p₀' p₁' a' b₀' b₁'
    (ε := 8 * ε) (η := ε) hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity
  nlinarith [h]

end

end
end PCP.BGHSV04
