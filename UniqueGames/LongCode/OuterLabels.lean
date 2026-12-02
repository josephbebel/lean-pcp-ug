import UniqueGames.LongCode.Completeness

/-!
# Outer-label satisfaction for the long-code verifier

Outer-label satisfaction data for the composed `q`-ary long-code verifier, and the completeness
statements in terms of it:

* the outer local satisfaction probability is the average of the neighbor profile at the
  chosen left label,
* the honest verifier value is bounded below in terms of the outer satisfied-edge fraction.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Satisfaction indicator for one outer edge `(u,k)`. -/
def longCodeOuterEdgeSatisfied
    {R D : ℕ} (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (u : G.U) (k : Fin D) : ℝ :=
  if G.edgePerm u k (labU u) = labV (G.edgeVertex u k) then 1 else 0

/-- Uniform satisfied-edge fraction of a left-regular outer instance. -/
def longCodeOuterValue
    {R D : ℕ} (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R) : ℝ :=
  Probability.avg fun uk : G.U × Fin D =>
    longCodeOuterEdgeSatisfied G labU labV uk.1 uk.2

theorem longCodeLocalSatProb_eq_avg_edgeSatisfied
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R) (u : G.U) :
    longCodeLocalSatProb (q := q) G labU labV u
      =
    Probability.avg (fun k : Fin D => longCodeOuterEdgeSatisfied G labU labV u k) := by
  unfold longCodeLocalSatProb longCodeNeighborProfile longCodeOuterEdgeSatisfied
  refine avg_congr ?_
  intro k
  by_cases h :
      (G.edgePerm u k).symm (labV (G.edgeVertex u k)) = labU u
  · have h' : G.edgePerm u k (labU u) = labV (G.edgeVertex u k) := by
      simpa [eq_comm] using congrArg (G.edgePerm u k) h
    simp [h, h']
  · have h' : ¬G.edgePerm u k (labU u) = labV (G.edgeVertex u k) := by
      intro hk
      apply h
      simpa [eq_comm] using congrArg (fun x => (G.edgePerm u k).symm x) hk
    simp [h, h']

theorem longCodeOuterValue_eq_avg_localSatProb
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (labU : G.U → Fin R) (labV : G.V → Fin R) :
    longCodeOuterValue G labU labV
      =
    Probability.avg (longCodeLocalSatProb (q := q) G labU labV) := by
  unfold longCodeOuterValue
  calc
    Probability.avg (fun uk : G.U × Fin D => longCodeOuterEdgeSatisfied G labU labV uk.1 uk.2)
        =
      Probability.avg (fun u : G.U =>
        Probability.avg (fun k : Fin D => longCodeOuterEdgeSatisfied G labU labV u k)) := by
          symm
          simpa using
            avg_avg_eq_avg_prod
              (f := fun u (k : Fin D) => longCodeOuterEdgeSatisfied G labU labV u k)
    _ = Probability.avg (longCodeLocalSatProb (q := q) G labU labV) := by
          apply avg_congr
          intro u
          rw [← longCodeLocalSatProb_eq_avg_edgeSatisfied (q := q) (G := G) (labU := labU) (labV := labV) u]

/-- Completeness of the composed verifier: if the outer labeling satisfies at least a
`1 - η` fraction of edges (`η ≤ 1`, `0 ≤ ρ`), the honest long-code family accepts with
probability at least `1/q + ρ (1 - 1/q) (1 - η)²`. -/
theorem longCodeVerifierAcceptance_honest_ge_of_outerValue_ge
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ η : ℝ) (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hη : η ≤ 1) (hρ : 0 ≤ ρ)
    (hval : 1 - η ≤ longCodeOuterValue G labU labV) :
    (1 / q) + ρ * (1 - 1 / q) * (1 - η)^2
      ≤
    longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV) := by
  apply longCodeVerifierAcceptance_honest_ge_of_localSatProb_avg_ge
    (q := q) (G := G) (ρ := ρ) (η := η) (labU := labU) (labV := labV)
  · exact hη
  · exact hρ
  rwa [← longCodeOuterValue_eq_avg_localSatProb (q := q) (G := G) (labU := labU) (labV := labV)]

end

end
end UniqueGames
