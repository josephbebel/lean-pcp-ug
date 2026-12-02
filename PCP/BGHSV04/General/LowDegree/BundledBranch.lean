import PCP.BGHSV04.General.LowDegree.BundlingShift
import PCP.BGHSV04.Bundle.Physical.Verifier

/-!
# The Low-Degree alternative of the bundled verifier at general ambient dimension

`bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode` turns the Low-Degree
alternative of the §8.2 case analysis of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, into a lower bound on the average, over the verifier's random tape, of the distance
from the bundled line read by the Low-Degree test to the bundled degree-`d` line code. It is
stated at ambient dimension one.

This file proves the analogue at general ambient dimension. Three things change:

* averaging over the tape reduces to averaging over lines
  (`algebraicTestRandom_avg_comp_lowLine_general`), by the same proof as at dimension one;
* the farness premise is farness from total degree `(n+1)·d`, and the conclusion has Claim 8.1's
  `2ε` rather than the `8ε` of dimension one;
* the function whose line restrictions are stored in the bundle is the shifted oracle of
  Equation (5), `Ã_i ∘ S^{⌊i/h⌋}`, not `Ã_i`. This is handled by
  `farFromTotalDegree_comp_rightCyclicShiftIterate`, the paper's remark that an invertible linear
  change of variables preserves distance to low degree. At dimension one the shift is the
  identity.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree

noncomputable section

/-- The Low-Degree test reads only the low line of the algebraic random tape, so averaging a
function of that line over the whole tape is the same as averaging it over lines.

This is `algebraicTestRandom_avg_comp_lowLine` at ambient dimension `n + 1`, proved by the same
product reindexing `algebraicTestRandomEquivProduct`. -/
theorem algebraicTestRandom_avg_comp_lowLine_general
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h : ℕ} (hl : 0 < l) (pivot : Y → Fin (n + 1))
    (f : canonicalLineCarrier (F := F) pivot → ℝ) :
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot => f r.lowLine) = Probability.avg f := by
  classical
  let : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : Nonempty (partitionRandom F n) := ⟨fun _ => 0⟩
  let zeroSample : zeroPropagationRandom F l (n + 1) :=
    ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩
  let B := partitionRandom F n × zeroPropagationRandom F l (n + 1) × partitionRandom F n
  let : Nonempty B := by
    exact ⟨⟨fun _ => 0, ⟨zeroSample, fun _ => 0⟩⟩⟩
  have hequiv := Probability.avg_equiv
    (algebraicTestRandomEquivProduct
      (F := F) (Y := Y) (l := l) (n := n) (h := h) (pivot := pivot))
    (fun r : AlgebraicTestRandom F Y l n h pivot => f r.lowLine)
  calc
    Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot => f r.lowLine) =
        Probability.avg (fun p : canonicalLineCarrier (F := F) pivot × B => f p.1) := by
      simpa [B, algebraicTestRandomEquivProduct] using hequiv.symm
    _ = Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        Probability.avg (fun _ : B => f line)) := by
      simpa using (Probability.avg_prod_eq_avg_avg
        (fun (line : canonicalLineCarrier (F := F) pivot) (_ : B) => f line))
    _ = Probability.avg f := by
      apply congrArg Probability.avg
      funext line
      rw [Probability.avg_const]

/-- A per-line lower bound for one coordinate of the bundle gives the same lower bound for the
whole bundled code, at general ambient dimension: if the decoded bundle's coordinate `s` along
the low line equals the restriction of `oracle` to that line, and the average over lines of the
distance of that restriction to the coordinate code `bundledLowDegreeComponentCode s` is at least
`c`, then the average distance of the bundled line
to `bundledLowDegreeCode` is at least `c`.

The bundled code dominates each coordinate code (`distanceToCode_bundledLowDegree_ge_component`),
and the low line is a factor of the random tape. This is the corresponding step of
`bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode`, at `Fin (n + 1)`. -/
theorem bundledLowDegree_bundleDistance_avg_ge_of_componentLine
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h assignmentDegree constraintDegree : ℕ} {c : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (s : proofOracleSlot l (n + 1))
    (oracle : (Fin (n + 1) → F) → F)
    (hline : c ≤
      Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => oracle (canonicalLinePoint direction pivot line t))))
    (hview : ∀ (r : AlgebraicTestRandom F Y l n h pivot) (t : F),
      decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)) s =
        oracle (canonicalLinePoint direction pivot r.lowLine t)) :
    c ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F =>
            decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))) := by
  classical
  have hcomponent : c ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t))) := by
    rw [algebraicTestRandom_avg_comp_lowLine_general (F := F) (Y := Y) (h := h) hl pivot
      (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => oracle (canonicalLinePoint direction pivot line t)))]
    exact hline
  have hpoint : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      distanceToCode
          (bundledLowDegreeComponentCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree) s)
          (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t)) ≤
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F =>
            decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t))) := by
    intro r
    have hview' :
        (fun t : F =>
          decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)) s) =
          (fun t : F => oracle (canonicalLinePoint direction pivot r.lowLine t)) := by
      funext t
      exact hview r t
    rw [← hview']
    exact distanceToCode_bundledLowDegree_ge_component
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (w := fun t : F =>
        decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t))) s
  exact hcomponent.trans (Probability.avg_le_avg hpoint)

/-- The bundle stores the assignment component precomposed with Equation (5)'s cyclic shift, and
the low-degree query point is the canonical line point, so the assignment coordinate of the decoded
bundle along the line is exactly the shifted assignment restricted to that line. -/
theorem decodedAt_assignmentSlot_eq_shifted
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x)
    (i : Fin l) (r : AlgebraicTestRandom F Y l n h pivot) (t : F) :
    decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t))
        (assignmentSlot i) =
      (fun x => assignment i (rightCyclicShiftIterate (i.val / shiftHeight) x))
        (canonicalLinePoint direction pivot r.lowLine t) := by
  rw [← hphysical]
  rfl

/-- The same reading for a constraint component, whose Equation (5) shift is `S^{j + ⌊i/h⌋}`. -/
theorem decodedAt_constraintSlot_eq_shifted
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h shiftHeight : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hphysical : ∀ x,
      bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x)
    (i : Fin l) (j : Fin (n + 2)) (b : Fin 2)
    (r : AlgebraicTestRandom F Y l n h pivot) (t : F) :
    decodedAt (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t))
        (constraintSlot i j b) =
      (fun x =>
          constraint i j b (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x))
        (canonicalLinePoint direction pivot r.lowLine t) := by
  rw [← hphysical]
  rfl

/-- The Low-Degree alternative at general ambient dimension.

This is the analogue of `bundledPhysicalAlgebraicVerifier_lowDegreeDistance_avg_ge_of_global_decode`
at ambient dimension `n + 1`. There is `α > 0` such that, under the listed degree, dimension and
small-bias conditions and `2ε ≤ α`: if one assignment oracle `Ã_i` is `2³²·ε`-far from every
polynomial of total degree `(n+1)·dA`, or one constraint oracle `P_{i,j}^{(b)}` is `2³²·ε`-far
from every polynomial of total degree `(n+1)·dP`, then the bundled line read by the Low-Degree test
is, in expectation over the verifier's random tape, at distance at least `2ε` from the bundled
degree-`dA` / degree-`dP` line code.

The line degrees are `dA` and `dP` (the paper's `d` and `κd`), while the farness premises use the
total degrees `(n+1)·dA` and `(n+1)·dP` (the paper's `md` and `κmd`). At ambient dimension one
these coincide.

The proof applies `exists_claim81_shiftedBundleCoordinate_constant` (Claim 8.1 at general
dimension for a shifted oracle) to the far component and transports the bound to the bundle with
`bundledLowDegree_bundleDistance_avg_ge_of_componentLine`.

Constants: the farness premises are `2³²·ε`, not the paper's `8ε`; the degree conditions are
`5 * dA ≤ |F|` and `5 * dP ≤ |F|`, not `3 * dA`, `3 * dP`; and `|Y| ≤ |F|^(n+1)` is required. These
come from `PCP.BGHSV04.exists_bsvwLowDegreeTestConstant`, which proves Theorem B.4 from
`PCP.BSVW03.exists_lowDegreeAnalysis'`; its docstring explains each. -/
theorem exists_bundledPhysicalLowDegree_bundleDistance_avg_ge_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (l n h shiftHeight dA dP : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (nodes : Fin h → F)
        (assignment : Fin l → (Fin (n + 1) → F) → F)
        (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1)),
        0 < l →
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * dA ≤ Fintype.card F →
        5 * dP ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        2 * ε ≤ α →
        (∀ x, bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x) →
        ((∃ i : Fin l,
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dA ∧
                      v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
          (∃ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dP ∧
                      v = fun x => MvPolynomial.eval x Q} (constraint i j b))) →
        2 * ε ≤
          Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
            distanceToCode
              (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
                (assignmentDegree := dA) (constraintDegree := dP))
              (fun t : F =>
                decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))) := by
  obtain ⟨α, hα, hshift⟩ := exists_claim81_shiftedBundleCoordinate_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ l n h shiftHeight dA dP lambda ε direction pivot nodes assignment constraint
    decodedAt hl hdir hdA hdP hdim hlambda0 hbias hlambda hcardY hε hεα hphysical hbranch
  rcases hbranch with hA | hP
  · obtain ⟨i, hi⟩ := hA
    refine bundledLowDegree_bundleDistance_avg_ge_of_componentLine (h := h) hl direction pivot
      nodes decodedAt (assignmentSlot i)
      (fun x => assignment i (rightCyclicShiftIterate (i.val / shiftHeight) x)) ?_ ?_
    · exact hshift F Y n dA (i.val / shiftHeight) lambda ε direction pivot (assignment i)
        hdir hdA hdim hlambda0 hbias hlambda hcardY hε hεα hi
    · intro r t
      exact decodedAt_assignmentSlot_eq_shifted direction pivot nodes assignment constraint
        decodedAt hphysical i r t
  · obtain ⟨i, j, b, hijb⟩ := hP
    refine bundledLowDegree_bundleDistance_avg_ge_of_componentLine (h := h) hl direction pivot
      nodes decodedAt (constraintSlot i j b)
      (fun x => constraint i j b (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x)) ?_ ?_
    · exact hshift F Y n dP (j.val + i.val / shiftHeight) lambda ε direction pivot
        (constraint i j b) hdir hdP hdim hlambda0 hbias hlambda hcardY hε hεα hijb
    · intro r t
      exact decodedAt_constraintSlot_eq_shifted direction pivot nodes assignment constraint
        decodedAt hphysical i j b r t

end

end
end PCP.BGHSV04
