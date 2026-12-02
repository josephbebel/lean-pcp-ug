import PCP.BGHSV04.LowDegree.Distance
import PCP.BGHSV04.Verifier.LinePolynomial
import PCP.ALMSS.BestPoly

/-!
# Fixed-line low-degree rejection

Claim 8.1 identifies the distance from a line restriction to the degree-`d` code with the
rejection probability of the line-vs-point test that uses the closest degree-`d` polynomial. This
file proves that identification, including its specialization to canonical lines, and the
ambient-dimension-one case in which univariate farness transfers to every line. It does not
prove the general sampling theorem for lines drawn from a small-bias (λ-biased) set.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.ALMSS

noncomputable section

theorem relativeDistance_eq_eventProb_eval_ne
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → F) (p : Polynomial F) :
    relativeDistance g (fun t => p.eval t) =
      Probability.eventProb (fun t => p.eval t ≠ g t) := by
  unfold relativeDistance hammingDistance
  rw [Probability.eventProb_eq_filter_card_div]
  simp [ne_comm]

/-- The distance of an oracle's restriction to a canonical line from the degree-`d` line code is
the probability that the restriction disagrees with its closest degree-`d` polynomial `bestPoly`. -/
theorem canonicalLineDistance_eq_bestPoly_rejection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n d : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot)
    (oracle : (Fin (n + 1) → F) → F) :
    distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t => oracle (canonicalLinePoint direction pivot line t)) =
      Probability.eventProb
        (fun t =>
          (bestPoly
              (fun s => oracle (canonicalLinePoint direction pivot line s)) d).eval t ≠
            oracle (canonicalLinePoint direction pivot line t)) := by
  rw [lowDegreeLineDistance_eq_bestPoly]
  exact relativeDistance_eq_eventProb_eval_ne _ _

/-- In ambient dimension one (`n = 0`, the case used by the two-index construction), a canonical
line with nonzero direction passes through every point, so if `oracle` is `8ε`-far from every
univariate polynomial of degree at most `d`, its restriction to the line is `8ε`-far from the
degree-`d` line code. No pseudorandom line sampler is involved: the line is the whole ambient
space. -/

theorem lowDegreeDimensionOne_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {d : ℕ} {ε : ℝ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0)
    (oracle : (Fin 1 → F) → F)
    (hfar : ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle x ≠ p.eval (x 0))) :
    8 * ε ≤
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t => oracle (canonicalLinePoint direction pivot line t)) := by
  classical
  let C : Set (F → F) := {v | lowDegreeLineAccepts d v}
  have hC : C.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    exact ⟨Polynomial.C 0, by simp, by intro t; simp⟩
  obtain ⟨c, hc, hmin⟩ :=
    PCP.RobustLTC.Proximity.exists_closest_word (C := C)
      (r := fun t => oracle (canonicalLinePoint direction pivot line t)) hC
  rcases hc with ⟨q, hqdeg, hqeval⟩
  let a : F := direction line.1 (pivot line.1)
  let scale : Polynomial F := Polynomial.C a⁻¹ * Polynomial.X
  have hscale : scale.natDegree ≤ 1 := by
    dsimp [scale]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X
  have hqcomp : (q.comp scale).natDegree ≤ d := by
    apply (Polynomial.natDegree_comp_le).trans
    calc
      q.natDegree * scale.natDegree ≤ q.natDegree * 1 :=
        Nat.mul_le_mul_left _ hscale
      _ = q.natDegree := Nat.mul_one _
      _ ≤ d := hqdeg
  have hfarq := hfar (q.comp scale) hqcomp
  have hpivot : pivot line.1 = 0 := Fin.eq_zero _
  have hbase0 : line.2.1 0 = 0 := by
    simpa [hpivot] using line.2.2
  have hdir0 : direction line.1 0 ≠ 0 := by
    simpa [hpivot] using hdir
  have hpoint (t : F) :
      (canonicalLinePoint direction pivot line t) 0 = t * a := by
    simp [canonicalLinePoint, Pi.smul_apply, hbase0, a, hpivot]
  have heval (t : F) :
      (q.comp scale).eval
          ((canonicalLinePoint direction pivot line t) 0) = q.eval t := by
    rw [Polynomial.eval_comp, hpoint]
    dsimp [scale]
    simp [a]
    field_simp
  let e : F ≃ (Fin 1 → F) :=
    Equiv.ofBijective (canonicalLinePoint direction pivot line)
      ⟨by
        intro s t h
        have hp := congrFun h (pivot line.1)
        have hbase := line.2.2
        simp [canonicalLinePoint, Pi.smul_apply, hbase, hdir] at hp
        exact hp,
        by
          intro x
          let t := x 0 / direction line.1 0
          refine ⟨t, ?_⟩
          funext i
          have hi : i = 0 := Fin.eq_zero i
          rw [hi]
          simp [canonicalLinePoint, Pi.smul_apply, hbase0, t, hdir0]⟩
  have hevent :
      Probability.eventProb (fun t : F =>
        oracle (e t) ≠ q.eval t) =
      Probability.eventProb (fun x : Fin 1 → F =>
        oracle x ≠ (q.comp scale).eval (x 0)) := by
    apply Probability.eventProb_equiv e
    intro t
    change
      oracle (canonicalLinePoint direction pivot line t) ≠ q.eval t ↔
        oracle (canonicalLinePoint direction pivot line t) ≠
          (q.comp scale).eval ((canonicalLinePoint direction pivot line t) 0)
    rw [heval]
  have hfarline :
      8 * ε ≤ Probability.eventProb (fun t : F =>
        oracle (canonicalLinePoint direction pivot line t) ≠ q.eval t) := by
    calc
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle x ≠ (q.comp scale).eval (x 0)) := hfarq
      _ = Probability.eventProb (fun t : F => oracle (e t) ≠ q.eval t) := hevent.symm
      _ = Probability.eventProb (fun t : F =>
        oracle (canonicalLinePoint direction pivot line t) ≠ q.eval t) := by
        congr 1
  rw [hmin]
  rw [show c = (fun t => q.eval t) by
    funext t
    exact hqeval t]
  rw [relativeDistance_eq_eventProb_eval_ne]
  simpa [ne_comm] using hfarline

/-- The average over canonical lines of the bound
`lowDegreeDimensionOne_distance_ge_of_univariate_farness`: if every line direction is nonzero and
`oracle` is `8ε`-far from univariate polynomials of degree at most `d`, the average line distance
is at least `8ε`. -/
theorem lowDegreeDimensionOne_avg_distance_ge_of_univariate_farness
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {d : ℕ} {ε : ℝ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (oracle : (Fin 1 → F) → F)
    (hfar : ∀ p : Polynomial F, p.natDegree ≤ d →
      8 * ε ≤ Probability.eventProb (fun x : Fin 1 → F =>
        oracle x ≠ p.eval (x 0))) :
    8 * ε ≤
      Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => oracle (canonicalLinePoint direction pivot line t))) := by
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  have hpoint : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      8 * ε ≤
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => oracle (canonicalLinePoint direction pivot line t)) := by
    intro line
    exact lowDegreeDimensionOne_distance_ge_of_univariate_farness
      direction pivot line (hdir line) oracle hfar
  have havg := Probability.avg_le_avg hpoint
  calc
    8 * ε = Probability.avg (fun _ : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot => 8 * ε) := by
      symm
      exact Probability.avg_const _
    _ ≤ Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => oracle (canonicalLinePoint direction pivot line t))) := havg

end

end
end PCP.BGHSV04
