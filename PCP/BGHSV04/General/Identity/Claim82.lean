import PCP.BGHSV04.General.Zero.Claim84
import PCP.BGHSV04.Robustness.TapeMarginals
import PCP.BGHSV04.Robustness.Claim82
import PCP.BGHSV04.Verifier.QueryReadback

/-!
# Claim 8.2 at general ambient dimension

Claim 8.2 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, bounds the
expected distance of the Identity Test's view from acceptance. The paper's display is

```
E_{V_η}[Δ(P_{i,m}|_{V_η}, 0)] = Δ(P_{i,m}, 0)          (since the {V_η} are a partition)
                              ≥ Δ(P̂_{i,m}, 0) - Δ(P_{i,m}, P̂_{i,m})
                              ≥ (1 - κmd/|F|) - 8ε      (Schwartz--Zippel and hypothesis)
                              ≥ 1 - 9ε.
```

At ambient dimension one both justified steps are immediate (there is one fiber, and
Schwartz–Zippel is the univariate root count). At general `m`:

* "since the `{V_η}` are a partition" is `avg_axisLine_relativeDistance_eq`; and
* "by Schwartz--Zippel" is `relativeDistance_eval_zero_ge_of_ne_zero`.

`identity_avg_axisLineDistance_ge_claim82` is the resulting statement, in the form (distance to the
all-zero code) used by the dimension-one result
`bundledPhysicalAlgebraicVerifier_identityComponentDistance_avg_ge_of_terminal`. The file also
states it as an average over the verifier's random tape, for an arbitrary terminal-stage table
(`identity_avg_tapeFiberDistance_ge_claim82`) and for the table of a field oracle
(`identity_avg_tapeDistance_ge_claim82_general`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-! ### Two elementary distance facts -/

/-- Relative Hamming distance is symmetric. -/
theorem relativeDistance_comm
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    (a b : Word Index Alphabet) :
    relativeDistance a b = relativeDistance b a := by
  rw [relativeDistance_eq_eventProb_ne, relativeDistance_eq_eventProb_ne]
  exact le_antisymm (Probability.eventProb_mono (fun _ h => h.symm))
    (Probability.eventProb_mono (fun _ h => h.symm))

/-- Relative Hamming distance satisfies the triangle inequality. -/
theorem relativeDistance_triangle
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    (a b c : Word Index Alphabet) :
    relativeDistance a c ≤ relativeDistance a b + relativeDistance b c := by
  have hnat : hammingDistance a c ≤ hammingDistance a b + hammingDistance b c :=
    hammingDistance_sub_le
  have hR : (hammingDistance a c : ℝ) ≤
      (hammingDistance a b : ℝ) + (hammingDistance b c : ℝ) := by exact_mod_cast hnat
  unfold relativeDistance
  rw [← add_div]
  exact div_le_div_of_nonneg_right hR (by positivity)

/-! ### The Identity Test's code -/

/-- The Identity Test accepts exactly the all-zero local view, so the distance to its accepting
code is the relative distance to the zero word. -/
theorem distanceToCode_allZero_eq_relativeDistance
    {Index F : Type*} [Fintype Index] [DecidableEq Index] [Field F] [Fintype F] [DecidableEq F]
    (v : Index → F) :
    distanceToCode {w : Index → F | ∀ i : Index, w i = 0} v =
      relativeDistance v (fun _ => 0) := by
  classical
  have hmem : (fun _ : Index => (0 : F)) ∈ {w : Index → F | ∀ i : Index, w i = 0} := by
    intro i; rfl
  refine le_antisymm (distanceToCode_le hmem) ?_
  have hforall : ∀ w ∈ {w : Index → F | ∀ i : Index, w i = 0},
      relativeDistance v (fun _ => 0) ≤ relativeDistance v w := by
    intro w hw
    have hzero : w = fun _ => (0 : F) := funext fun i => hw i
    rw [hzero]
  have hsub := distanceToCode_ge_sub_relativeDistance_of_forall
    (C := {w : Index → F | ∀ i : Index, w i = 0}) (r := v) (q := v)
    (a := relativeDistance v (fun _ => 0)) ⟨_, hmem⟩ hforall
  have hself : relativeDistance v v = 0 := by
    unfold relativeDistance
    rw [hammingDistance_self]
    simp
  rw [hself, sub_zero] at hsub
  exact hsub

/-- The distance to the singleton code `{0}` is the relative distance to the zero word. -/
theorem distanceToSingletonZeroCode_eq_relativeDistance
    {Index F : Type*} [Fintype Index] [DecidableEq Index] [Field F] [Fintype F] [DecidableEq F]
    (v : Index → F) :
    distanceToCode ({fun _ => 0} : Set (Index → F)) v =
      relativeDistance v (fun _ => 0) := by
  have hset : ({fun _ => 0} : Set (Index → F)) = {w : Index → F | ∀ i : Index, w i = 0} := by
    ext w
    constructor
    · rintro rfl
      intro i
      rfl
    · intro hw
      exact funext hw
  rw [hset]
  exact distanceToCode_allZero_eq_relativeDistance v

/-- The global step of Claim 8.2 at general ambient dimension: if `table` is `8ε`-close to a
nonzero polynomial `P` of total degree at most `D` with `D / |F| ≤ ε`, then `table` has relative
distance at least `1 - 9ε` from the zero word. This is
`Δ(P, 0) ≥ Δ(P̂, 0) - Δ(P, P̂) ≥ (1 - D/|F|) - 8ε ≥ 1 - 9ε`, with Schwartz–Zippel for the middle
inequality. -/
theorem relativeDistance_zero_ge_claim82
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ} {ε : ℝ}
    (table : (Fin d → F) → F)
    (P : MvPolynomial (Fin d) F)
    (hdeg : P.totalDegree ≤ D)
    (hclose : relativeDistance table (fun x => MvPolynomial.eval x P) ≤ 8 * ε)
    (hnonzero : P ≠ 0)
    (hroot : (D : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤ relativeDistance table (fun _ => 0) := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hfar : 1 - (P.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤
      relativeDistance (fun x : Fin d → F => MvPolynomial.eval x P) (fun _ => 0) :=
    relativeDistance_eval_zero_ge_of_ne_zero hnonzero
  have htri : relativeDistance (fun x : Fin d → F => MvPolynomial.eval x P) (fun _ => 0) ≤
      relativeDistance (fun x : Fin d → F => MvPolynomial.eval x P) table +
        relativeDistance table (fun _ : Fin d → F => (0 : F)) :=
    relativeDistance_triangle _ _ _
  have hcomm : relativeDistance (fun x : Fin d → F => MvPolynomial.eval x P) table =
      relativeDistance table (fun x : Fin d → F => MvPolynomial.eval x P) :=
    relativeDistance_comm _ _
  have hdegR : (P.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε := by
    refine le_trans ?_ hroot
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg) hFpos.le
  rw [hcomm] at htri
  linarith

set_option maxHeartbeats 800000 in
/-- Claim 8.2 at general ambient dimension.

If the terminal-stage table is `8ε`-close to a nonzero polynomial of total degree at most `D`, with
`D / |F| ≤ ε`, then its expected distance from the Identity Test's accepting code is at least
`1 - 9ε`, the expectation being over a uniformly random fiber parallel to the `j`-th axis.

At `m = 1` the fiber is the whole domain, and this is the Identity part of
`bundledPhysicalAlgebraicVerifier_identityComponentDistance_avg_ge_of_terminal`. -/
theorem identity_avg_axisLineDistance_ge_claim82
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ} {ε : ℝ}
    (j : Fin d)
    (table : (Fin d → F) → F)
    (P : MvPolynomial (Fin d) F)
    (hdeg : P.totalDegree ≤ D)
    (hclose : relativeDistance table (fun x => MvPolynomial.eval x P) ≤ 8 * ε)
    (hnonzero : P ≠ 0)
    (hroot : (D : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤
      Probability.avg (fun base : axisLineBase F d j =>
        distanceToCode {w : F → F | ∀ t : F, w t = 0}
          (fun t : F => table (axisLinePoint j base t))) := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  -- the Identity code is the zero word, and the fibers partition the ambient space
  have hrw : (fun base : axisLineBase F d j =>
      distanceToCode {w : F → F | ∀ t : F, w t = 0}
        (fun t : F => table (axisLinePoint j base t))) =
      fun base : axisLineBase F d j =>
        relativeDistance (fun t : F => table (axisLinePoint j base t))
          (fun t : F => (fun _ : Fin d → F => (0 : F)) (axisLinePoint j base t)) := by
    funext base
    exact distanceToCode_allZero_eq_relativeDistance _
  rw [hrw, avg_axisLine_relativeDistance_eq j table (fun _ => 0)]
  exact relativeDistance_zero_ge_claim82 table P hdeg hclose hnonzero hroot

set_option maxHeartbeats 1600000 in
/-- Claim 8.2 averaged over the verifier's random tape, for an arbitrary terminal-stage table.

The Identity test of the general-dimensional bundled verifier reads one table along the
last-coordinate fiber `lastCoordinateFiberPoint r.identityFiber`; the table need not come from a
`bundledFieldOracle`. The tape average reduces to the fiber average of
`identity_avg_axisLineDistance_ge_claim82` by `avg_algebraicTestRandom_identityFiber_point`. -/
theorem identity_avg_tapeFiberDistance_ge_claim82
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h D : ℕ} {ε : ℝ} (hl : 0 < l)
    (pivot : Y → Fin (n + 1))
    (table : (Fin (n + 1) → F) → F)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hdeg : P.totalDegree ≤ D)
    (hclose : relativeDistance table (fun x : Fin (n + 1) → F => MvPolynomial.eval x P) ≤ 8 * ε)
    (hnonzero : P ≠ 0)
    (hroot : (D : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F => table (lastCoordinateFiberPoint r.identityFiber t))) := by
  classical
  have hstep : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F => table (lastCoordinateFiberPoint r.identityFiber t)) =
        Probability.avg (fun t : F =>
          identityTestDistance table (lastCoordinateFiberPoint r.identityFiber t)) := by
    intro r
    rw [distanceToZeroCode_eq_avg_identityTestDistance]
    rfl
  rw [show (fun r : AlgebraicTestRandom F Y l n h pivot =>
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => table (lastCoordinateFiberPoint r.identityFiber t))) =
    fun r : AlgebraicTestRandom F Y l n h pivot =>
      Probability.avg (fun t : F =>
        identityTestDistance table (lastCoordinateFiberPoint r.identityFiber t)) from
    funext hstep]
  rw [avg_algebraicTestRandom_identityFiber_point (Y := Y) (h := h) (pivot := pivot) hl
    (fun x : Fin (n + 1) → F => identityTestDistance table x)]
  rw [← distanceToZeroCode_eq_avg_identityTestDistance table,
    distanceToSingletonZeroCode_eq_relativeDistance table]
  exact relativeDistance_zero_ge_claim82 table P hdeg hclose hnonzero hroot

set_option maxHeartbeats 1600000 in
/-- Claim 8.2 averaged over the verifier's random tape, for the terminal-stage table of the field
oracle `bundledFieldOracle assignment constraint`: the Identity part of the field view
`algebraicTestFieldView` has expected distance at least `1 - 9ε` from the zero word.

This is the general-dimensional analogue of
`commonTwoIndex_terminalAlternative_identityComponentFieldDistance`, obtained from
`identity_avg_tapeFiberDistance_ge_claim82`. -/
theorem identity_avg_tapeDistance_ge_claim82_general
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h D : ℕ} {ε : ℝ} (hl : 0 < l)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (i : Fin l) (b : Fin 2)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hdeg : P.totalDegree ≤ D)
    (hclose : relativeDistance
      (fun x : Fin (n + 1) → F =>
        bundledFieldOracle assignment constraint x
          (constraintSlot i (Fin.last (n + 1)) b))
      (fun x : Fin (n + 1) → F => MvPolynomial.eval x P) ≤ 8 * ε)
    (hnonzero : P ≠ 0)
    (hroot : (D : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) := by
  classical
  set table : (Fin (n + 1) → F) → F := fun x =>
    bundledFieldOracle assignment constraint x (constraintSlot i (Fin.last (n + 1)) b)
    with htable
  have hview : ∀ (r : AlgebraicTestRandom F Y l n h pivot) (t : F),
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
        table (lastCoordinateFiberPoint r.identityFiber t) := by
    intro r t
    rfl
  rw [show (fun r : AlgebraicTestRandom F Y l n h pivot =>
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) =
    fun r : AlgebraicTestRandom F Y l n h pivot =>
      distanceToCode ({fun _ => 0} : Set (F → F))
        (fun t : F => table (lastCoordinateFiberPoint r.identityFiber t)) from
    funext (fun r => by rw [funext (hview r)])]
  exact identity_avg_tapeFiberDistance_ge_claim82 (D := D) hl pivot table P hdeg hclose
    hnonzero hroot

end

end
end PCP.BGHSV04
