import Grassmann.Affine.Graph.Expansion

/-!
# Plurality error and Markov exactification

Two finite probability facts used in plurality decoding. First, for a colouring of a weighted
graph and a chosen plurality colour, if every non-plurality colour class `C` satisfies
`Φ * mass(C) ≤ boundaryWeight(C)`, then the mass of vertices not of the plurality colour is at
most (total weight of edges with differently coloured endpoints) / `Φ`
(`FiniteGraph.colorErrorMass_le_of_conductance_and_disagreement`). Second, Markov's inequality
for views: if every bad view has error probability at least `threshold` and the average error is
at most `ε`, then the fraction of bad views is at most `ε / threshold`
(`Exactification.badView_eventProb_le_of_average_error`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteGraph

variable {V Color : Type*}

/-- The set of vertices of colour `c`. -/
def colorClass [Fintype V] [DecidableEq Color] (color : V → Color) (c : Color) : Finset V :=
  Finset.univ.filter fun x : V => color x = c

/-- The set of vertices whose colour is not `plurality`. -/
def colorErrorSet [Fintype V] [DecidableEq Color] (color : V → Color) (plurality : Color) :
    Finset V :=
  Finset.univ.filter fun x : V => color x ≠ plurality

/-- The total weight of ordered pairs `(x, y)` whose endpoints have different colours. -/
def edgeDisagreementMass [Fintype V] [DecidableEq Color]
    (edge : V → V → ℝ) (color : V → Color) : ℝ :=
  ∑ x : V, ∑ y : V, if color x = color y then 0 else edge x y

theorem setMass_colorErrorSet_eq_sum_colorClass
    [Fintype V] [DecidableEq V] [Fintype Color] [DecidableEq Color]
    (mass : V → ℝ) (color : V → Color) (plurality : Color) :
    setMass mass (colorErrorSet color plurality) =
      ∑ c ∈ (Finset.univ.erase plurality),
        setMass mass (colorClass color c) := by
  classical
  unfold setMass colorErrorSet colorClass
  rw [show
      (∑ c ∈ (Finset.univ.erase plurality),
          ∑ x ∈ (Finset.univ.filter fun x : V => color x = c), mass x) =
        ∑ c ∈ (Finset.univ.erase plurality),
          ∑ x : V, if color x = c then mass x else 0 by
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_filter]]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : color x = plurality
  · have hzero :
      (∑ c ∈ (Finset.univ.erase plurality), if color x = c then mass x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hc_ne : c ≠ plurality := by
          exact (Finset.mem_erase.mp hc).1
        have hxc : color x ≠ c := by
          intro h
          exact hc_ne (h.symm.trans hx)
        simp [hxc]
    simp [hx]
  · have hmem : color x ∈ Finset.univ.erase plurality := by
      simp [hx]
    rw [Finset.sum_eq_single (color x)]
    · simp [hx]
    · intro c hc hcx
      have hxc : color x ≠ c := by
        intro h
        exact hcx h.symm
      simp [hxc]
    · intro hnot
      exact False.elim (hnot hmem)

/--
If `Φ > 0`, every colour class `C` other than `plurality` satisfies
`Φ * mass(C) ≤ boundaryWeight(C)`, and the boundary weights of these classes sum to at most `ζ`,
then the vertices not of colour `plurality` have total mass at most `ζ / Φ`.
-/
theorem colorErrorMass_le_of_classBoundary
    [Fintype V] [DecidableEq V] [Fintype Color] [DecidableEq Color]
    (mass : V → ℝ) (edge : V → V → ℝ) (color : V → Color) (plurality : Color)
    {Φ ζ : ℝ}
    (hΦ_pos : 0 < Φ)
    (hclass :
      ∀ c ∈ (Finset.univ.erase plurality),
        Φ * setMass mass (colorClass color c) ≤ cutBoundaryMass edge (colorClass color c))
    (hboundary :
      (∑ c ∈ (Finset.univ.erase plurality), cutBoundaryMass edge (colorClass color c)) ≤ ζ) :
    setMass mass (colorErrorSet color plurality) ≤ ζ / Φ := by
  classical
  have hsum :
      Φ * setMass mass (colorErrorSet color plurality) ≤ ζ := by
    calc
      Φ * setMass mass (colorErrorSet color plurality) =
          Φ * (∑ c ∈ (Finset.univ.erase plurality), setMass mass (colorClass color c)) := by
            rw [setMass_colorErrorSet_eq_sum_colorClass]
      _ =
          ∑ c ∈ (Finset.univ.erase plurality), Φ * setMass mass (colorClass color c) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ c ∈ (Finset.univ.erase plurality), cutBoundaryMass edge (colorClass color c) := by
            exact Finset.sum_le_sum fun c hc => hclass c hc
      _ ≤ ζ := hboundary
  exact (le_div_iff₀ hΦ_pos).2 (by rwa [mul_comm] at hsum)

theorem sum_colorClass_boundary_eq_errorDisagreementMass
    [Fintype V] [DecidableEq V] [Fintype Color] [DecidableEq Color]
    (edge : V → V → ℝ) (color : V → Color) (plurality : Color) :
    (∑ c ∈ (Finset.univ.erase plurality), cutBoundaryMass edge (colorClass color c)) =
      ∑ x ∈ colorErrorSet color plurality,
        ∑ y ∈ (Finset.univ.filter fun y : V => color y ≠ color x), edge x y := by
  classical
  unfold cutBoundaryMass colorClass colorErrorSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show
      (∑ c ∈ Finset.univ.erase plurality,
          ∑ x ∈ Finset.univ.filter (fun x => color x = c),
            ∑ y ∈ Finset.univ.filter (fun y => ¬color y = c), edge x y) =
        ∑ c ∈ Finset.univ.erase plurality,
          ∑ x : V,
            if color x = c then
              ∑ y ∈ Finset.univ.filter (fun y => ¬color y = c), edge x y
            else 0 by
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_filter]]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : color x = plurality
  · have hzero :
      (∑ x_1 ∈ Finset.univ.erase plurality,
        if color x = x_1 then
          ∑ y ∈ Finset.univ.filter (fun y => ¬color y = x_1), edge x y
        else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hc_ne : c ≠ plurality := (Finset.mem_erase.mp hc).1
        have hxc : color x ≠ c := by
          intro h
          exact hc_ne (h.symm.trans hx)
        simp [hxc]
    simp [hx]
  · have hmem : color x ∈ Finset.univ.erase plurality := by
      simp [hx]
    rw [Finset.sum_eq_single (color x)]
    · simp [hx, eq_comm]
    · intro c hc hcx
      have hxc : color x ≠ c := by
        intro h
        exact hcx h.symm
      simp [hxc]
    · intro hnot
      exact False.elim (hnot hmem)

/-- For nonnegative edge weights, the boundary weights of the non-plurality colour classes sum to
at most the total weight of edges whose endpoints have different colours. -/
theorem sum_colorClass_boundary_le_edgeDisagreementMass
    [Fintype V] [DecidableEq V] [Fintype Color] [DecidableEq Color]
    (edge : V → V → ℝ) (color : V → Color) (plurality : Color)
    (hedge_nonneg : ∀ x y : V, 0 ≤ edge x y) :
    (∑ c ∈ (Finset.univ.erase plurality), cutBoundaryMass edge (colorClass color c)) ≤
      edgeDisagreementMass edge color := by
  classical
  rw [sum_colorClass_boundary_eq_errorDisagreementMass edge color plurality]
  unfold edgeDisagreementMass colorErrorSet
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _hx
  by_cases hx : color x = plurality
  · have hleft :
      (if color x ≠ plurality then
        ∑ y ∈ Finset.univ.filter (fun y : V => color y ≠ color x), edge x y
      else 0) = 0 := by
        simp [hx]
    rw [hleft]
    exact Finset.sum_nonneg fun y _hy => by
      by_cases hxy : color x = color y
      · rw [ite_eq_left hxy]
      · rw [ite_eq_right hxy]
        exact hedge_nonneg x y
  · rw [Finset.sum_filter]
    have hleft :
      (if color x ≠ plurality then
        ∑ a : V, if color a ≠ color x then edge x a else 0
      else 0) = ∑ a : V, if color a ≠ color x then edge x a else 0 := by
        simp [hx]
    rw [hleft]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _hy
    by_cases hxy : color x = color y
    · have hyx : ¬ color y ≠ color x := by
        intro h
        exact h hxy.symm
      simp [hxy]
    · have hyx : color y ≠ color x := by
        intro h
        exact hxy h.symm
      simp [hxy, hyx]

/-- If `Φ > 0`, edge weights are nonnegative, every non-plurality colour class `C` satisfies
`Φ * mass(C) ≤ boundaryWeight(C)`, and the total weight of edges with differently coloured
endpoints is at most `ζ`, then the vertices not of colour `plurality` have mass at most `ζ / Φ`. -/
theorem colorErrorMass_le_of_conductance_and_disagreement
    [Fintype V] [DecidableEq V] [Fintype Color] [DecidableEq Color]
    (mass : V → ℝ) (edge : V → V → ℝ) (color : V → Color) (plurality : Color)
    {Φ ζ : ℝ}
    (hΦ_pos : 0 < Φ)
    (hedge_nonneg : ∀ x y : V, 0 ≤ edge x y)
    (hclass :
      ∀ c ∈ (Finset.univ.erase plurality),
        Φ * setMass mass (colorClass color c) ≤ cutBoundaryMass edge (colorClass color c))
    (hdisagree : edgeDisagreementMass edge color ≤ ζ) :
    setMass mass (colorErrorSet color plurality) ≤ ζ / Φ :=
  colorErrorMass_le_of_classBoundary mass edge color plurality hΦ_pos hclass
    ((sum_colorClass_boundary_le_edgeDisagreementMass edge color plurality hedge_nonneg).trans
      hdisagree)

end FiniteGraph

namespace Exactification

variable {View Point : Type*}

/--
Markov's inequality for views: if `0 < threshold`, every bad view has error probability at least
`threshold`, and the average error probability over views is at most `ε`, then the fraction of
bad views is at most `ε / threshold`.
-/
theorem badView_eventProb_le_of_average_error
    [Fintype View] [Fintype Point] [Nonempty Point]
    (Bad : View → Prop) (Err : View → Point → Prop) {threshold ε : ℝ}
    (hthreshold_pos : 0 < threshold)
    (hbad :
      ∀ view : View, Bad view →
        threshold ≤ Probability.eventProb (fun point : Point => Err view point))
    (havg :
      Probability.avg (fun view : View => Probability.eventProb (fun point : Point => Err view point)) ≤ ε) :
    Probability.eventProb Bad ≤ ε / threshold := by
  classical
  have hweighted :
      Probability.eventProb Bad * threshold ≤
        Probability.avg (fun view : View => Probability.eventProb (fun point : Point => Err view point)) := by
    have hleft :
        Probability.eventProb Bad * threshold =
          Probability.avg (fun view : View => Codes.Agreement.propIndicator (Bad view) * threshold) := by
      change Probability.avg (fun view : View => Codes.Agreement.propIndicator (Bad view)) * threshold =
        Probability.avg (fun view : View => Codes.Agreement.propIndicator (Bad view) * threshold)
      unfold Probability.avg
      rw [← Finset.sum_mul]
      ring
    rw [hleft]
    exact Probability.avg_le_avg' fun view => by
      by_cases hBad : Bad view
      · simpa [Codes.Agreement.propIndicator, hBad] using hbad view hBad
      · have hprob_nonneg :
          0 ≤ Probability.eventProb (fun point : Point => Err view point) :=
            Probability.eventProb_nonneg _
        simpa [Codes.Agreement.propIndicator, hBad] using hprob_nonneg
  have hmain : Probability.eventProb Bad * threshold ≤ ε := hweighted.trans havg
  exact (le_div_iff₀ hthreshold_pos).2 hmain

end Exactification

end

end Grassmann.Affine
