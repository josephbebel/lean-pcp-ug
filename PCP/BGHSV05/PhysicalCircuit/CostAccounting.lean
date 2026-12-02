import PCP.BGHSV05.PhysicalCircuit.Binary
import PCP.BGHSV04.General.Window.Degrees

/-!
# Gate-count bounds for the binary local decision circuit

This file bounds the gate counts of the parts of the bundled ("physical") local decision circuit
by polynomials in the field-bit width `f` (with `|F| = 2 ^ f`): an edge predicate costs `O(f³)`,
the whole-line low-degree checks `O((l + 1)(n + 2) · 2 ^ f · f³)`, and the line, equality and
interpolation family `O((l + 1)(n + 2) · 2 ^ f · f⁴)`. The main result,
`structuredPhysicalFullBinaryLocalCircuitCost_le`, combines them: the binary local circuit costs at
most `physicalDecisionCostCoefficient` times its binary query count times `f ^ 4`.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-- The cost bound `fieldPolynomialTermCostBound f D` of the polynomial evaluator is at most
`(6 + 2D) · f³` for `f ≥ 1`. -/
theorem fieldPolynomialTermCostBound_le_mul_cube
    {f D : ℕ} (hf : 1 ≤ f) :
    fieldPolynomialTermCostBound f D ≤ (6 + 2 * D) * f ^ 3 := by
  unfold fieldPolynomialTermCostBound
  nlinarith [Nat.le_mul_of_pos_left f hf,
    Nat.le_mul_of_pos_left (f * f) hf]

/-- At the gate-polynomial degree bound `generalWindowPsiDegree`, the edge-predicate cost bound
is at most `400000000 · f³`. -/
theorem structuredPhysicalEdgeCircuitCostBound_le_mul_cube
    {f : ℕ} (hf : 1 ≤ f) :
    structuredPhysicalEdgeCircuitCostBound f generalWindowPsiDegree ≤
      400000000 * f ^ 3 := by
  have h16 := fieldPolynomialTermCostBound_le_mul_cube
    (f := f) (D := 16) hf
  have h116 := fieldPolynomialTermCostBound_le_mul_cube
    (f := f) (D := 116) hf
  unfold structuredPhysicalEdgeCircuitCostBound generalWindowPsiDegree
  norm_num at h116 ⊢
  nlinarith [Nat.le_mul_of_pos_left f hf,
    Nat.le_mul_of_pos_left (f * f) hf]

/-- The cost of the inverse-FFT line kernel is at most `7 · 2 ^ f · f³`. -/
theorem physicalLowDegreeLineKernelCost_le
    {f : ℕ} (hf : 1 ≤ f) :
    f * 2 ^ f * ((f + f) * (f + f)) + 2 * (2 ^ f * f) + 1 ≤
      7 * (2 ^ f * f ^ 3) := by
  have hff : 1 ≤ f * f := Nat.mul_le_mul hf hf
  have hf3 : f ≤ f ^ 3 := by
    calc
      f = f * 1 := by ring
      _ ≤ f * (f * f) := Nat.mul_le_mul_left f hff
      _ = f ^ 3 := by ring
  have hmul : 2 ^ f * f ≤ 2 ^ f * f ^ 3 :=
    Nat.mul_le_mul_left (2 ^ f) hf3
  have hApos : 0 < 2 ^ f * f ^ 3 :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  calc
    _ = 4 * (2 ^ f * f ^ 3) + 2 * (2 ^ f * f) + 1 := by ring
    _ ≤ 4 * (2 ^ f * f ^ 3) + 2 * (2 ^ f * f ^ 3) +
        (2 ^ f * f ^ 3) := by omega
    _ = 7 * (2 ^ f * f ^ 3) := by ring

/-- All whole-line low-degree checks together cost at most
`100 (l + 1)(n + 2) · 2 ^ f · f³` gates. -/
theorem structuredPhysicalLowDegreeCircuitCost_le
    {f l n : ℕ} (hf : 1 ≤ f) :
    structuredPhysicalLowDegreeCircuitCost f l n ≤
      100 * (l + 1) * (n + 2) * (2 ^ f * f ^ 3) := by
  let C := f * 2 ^ f * ((f + f) * (f + f)) + 2 * (2 ^ f * f) + 1
  let A := 2 ^ f * f ^ 3
  let S := (l + 1) * (n + 2) * A
  have hline : C ≤ 7 * A := by
    dsimp [C, A]
    exact physicalLowDegreeLineKernelCost_le hf
  have hlC : l * C ≤ 7 * (l * A) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_left l hline
  have hln2C : l * (n + 2) * C ≤ 7 * (l * (n + 2) * A) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_left (l * (n + 2)) hline
  have hln1C : l * (n + 1) * C ≤ 7 * (l * (n + 1) * A) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_left (l * (n + 1)) hline
  have hA : 1 ≤ A := by
    dsimp [A]
    exact Nat.mul_pos (pow_pos (by omega) f) (pow_pos (by omega) 3)
  have hlbase : l ≤ (l + 1) * (n + 2) := by
    calc
      l ≤ l + 1 := Nat.le_succ l
      _ ≤ (l + 1) * (n + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
  have hln2base : l * (n + 2) ≤ (l + 1) * (n + 2) :=
    Nat.mul_le_mul_right (n + 2) (Nat.le_succ l)
  have hln1base : l * (n + 1) ≤ (l + 1) * (n + 2) :=
    Nat.mul_le_mul (Nat.le_succ l) (by omega)
  have hlA : l * A ≤ S := by
    dsimp [S]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right A hlbase
  have hln2A : l * (n + 2) * A ≤ S := by
    dsimp [S]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right A hln2base
  have hln1A : l * (n + 1) * A ≤ S := by
    dsimp [S]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right A hln1base
  have hA_le : A ≤ S := by
    dsimp [S]
    have hbase : 1 ≤ (l + 1) * (n + 2) :=
      Nat.mul_pos (by omega) (by omega)
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right A hbase
  have hln2 : l * (n + 2) ≤ S :=
    (Nat.le_mul_of_pos_right _ hA).trans hln2A
  have hln1 : l * (n + 1) ≤ S :=
    (Nat.le_mul_of_pos_right _ hA).trans hln1A
  have hl : l ≤ S :=
    (Nat.le_mul_of_pos_right _ hA).trans hlA
  have h1 : 1 ≤ S := hA.trans hA_le
  unfold structuredPhysicalLowDegreeCircuitCost
  dsimp only
  change
    (l * C + l + 1) +
      (l * ((n + 2) * (2 * C + 2 + 1) + (n + 2) + 1) + l + 1) +
      (l * ((n + 1) * (2 * (2 * C + 2 + 1) + 2 + 1) +
        (n + 1) + 1) + l + 1) + C + 3 ≤
    100 * (l + 1) * (n + 2) * (2 ^ f * f ^ 3)
  rw [show
    (l * C + l + 1) +
      (l * ((n + 2) * (2 * C + 2 + 1) + (n + 2) + 1) + l + 1) +
      (l * ((n + 1) * (2 * (2 * C + 2 + 1) + 2 + 1) +
        (n + 1) + 1) + l + 1) + C + 3 =
    l * C + 2 * (l * (n + 2) * C) +
      4 * (l * (n + 1) * C) + C +
      4 * (l * (n + 2)) + 10 * (l * (n + 1)) +
      5 * l + 6 by ring]
  rw [show 100 * (l + 1) * (n + 2) * (2 ^ f * f ^ 3) =
      100 * S by
    dsimp [S, A]
    ring]
  omega

/-- The FFT and monomial-to-novel-basis terms of the interpolation circuit cost at most
`16 · 2 ^ f · f⁴` gates. -/
theorem physicalInterpolationKernelCost_le
    {f : ℕ} (hf : 1 ≤ f) :
    f * 2 ^ f * ((f + f) * (f + f)) +
        2 ^ f * (f + 1) ^ 2 * (f * (f + f)) +
        (3 * (2 ^ f * f) + 1) ≤
      16 * (2 ^ f * f ^ 4) := by
  have hf3_le : f ^ 3 ≤ f ^ 4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hf
  have hterm0 :
      f * 2 ^ f * ((f + f) * (f + f)) ≤
        4 * (2 ^ f * f ^ 4) := by
    calc
      _ = 4 * (2 ^ f * f ^ 3) := by ring
      _ ≤ 4 * (2 ^ f * f ^ 4) := Nat.mul_le_mul_left 4
        (Nat.mul_le_mul_left (2 ^ f) hf3_le)
  have hsq : (f + 1) ^ 2 ≤ 4 * f ^ 2 := by nlinarith
  have hterm1 :
      2 ^ f * (f + 1) ^ 2 * (f * (f + f)) ≤
        8 * (2 ^ f * f ^ 4) := by
    have hm := Nat.mul_le_mul_left (2 ^ f) hsq
    have hm' := Nat.mul_le_mul_right (f * (f + f)) hm
    calc
      _ ≤ 2 ^ f * (4 * f ^ 2) * (f * (f + f)) := by
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm'
      _ = 8 * (2 ^ f * f ^ 4) := by ring
  have hf_le_f4 : f ≤ f ^ 4 := by
    calc
      f = f * 1 := by ring
      _ ≤ f * f ^ 3 :=
        Nat.mul_le_mul_left f (pow_pos (by omega : 0 < f) 3)
      _ = f ^ 4 := by ring
  have hsmall : 1 ≤ 2 ^ f * f ^ 4 :=
    Nat.mul_pos (pow_pos (by omega) f) (pow_pos (by omega) 4)
  have hterm2 :
      3 * (2 ^ f * f) + 1 ≤ 4 * (2 ^ f * f ^ 4) := by
    have hm := Nat.mul_le_mul_left (2 ^ f) hf_le_f4
    omega
  calc
    _ ≤ 4 * (2 ^ f * f ^ 4) + 8 * (2 ^ f * f ^ 4) +
        4 * (2 ^ f * f ^ 4) :=
      Nat.add_le_add (Nat.add_le_add hterm0 hterm1) hterm2
    _ = 16 * (2 ^ f * f ^ 4) := by ring

/-- The line, equality and interpolation family costs at most
`200 (l + 1)(n + 2) · 2 ^ f · f⁴` gates, when `|F| = 2 ^ f` and `h ≤ 2 ^ f`. -/
theorem structuredPhysicalLineEqualityAndInterpolationCircuitCost_le
    (F : Type) [Fintype F] {f l n h : ℕ}
    (hf : 1 ≤ f) (hcard : Fintype.card F = 2 ^ f)
    (hh : h ≤ 2 ^ f) :
    structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h ≤
      200 * (l + 1) * (n + 2) * (2 ^ f * f ^ 4) := by
  let A := 2 ^ f * f ^ 4
  let S := (l + 1) * (n + 2) * A
  have hlow0 :=
    structuredPhysicalLowDegreeCircuitCost_le (f := f) (l := l) (n := n) hf
  have hf3_le : f ^ 3 ≤ f ^ 4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hf
  have hlow1 :
      structuredPhysicalLowDegreeCircuitCost f l n ≤ 100 * S := by
    calc
      _ ≤ 100 * (l + 1) * (n + 2) * (2 ^ f * f ^ 3) := hlow0
      _ ≤ 100 * (l + 1) * (n + 2) * (2 ^ f * f ^ 4) := by
        have hm := Nat.mul_le_mul_left
          (100 * (l + 1) * (n + 2) * 2 ^ f) hf3_le
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
      _ = 100 * S := by
        dsimp [S, A]
        ring
  have hkernel := physicalInterpolationKernelCost_le hf
  have hA : 1 ≤ A := by
    dsimp [A]
    exact Nat.mul_pos (pow_pos (by omega) f) (pow_pos (by omega) 4)
  have hln1base : l * (n + 1) ≤ (l + 1) * (n + 2) :=
    Nat.mul_le_mul (Nat.le_succ l) (by omega)
  have hln1A : l * (n + 1) * A ≤ S := by
    dsimp [S]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.mul_le_mul_right A hln1base
  have hlbase : l ≤ (l + 1) * (n + 2) := by
    calc
      l ≤ l + 1 := Nat.le_succ l
      _ ≤ (l + 1) * (n + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
  have hf_le_f4 : f ≤ f ^ 4 := by
    calc
      f = f * 1 := by ring
      _ ≤ f * f ^ 3 :=
        Nat.mul_le_mul_left f (pow_pos (by omega : 0 < f) 3)
      _ = f ^ 4 := by ring
  have hlfA : l * (2 ^ f * f) ≤ S := by
    have hsmall :
        l * (2 ^ f * f) ≤ l * A := by
      dsimp [A]
      exact Nat.mul_le_mul_left l
        (Nat.mul_le_mul_left (2 ^ f) hf_le_f4)
    have hlA : l * A ≤ S := by
      dsimp [S]
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_right A hlbase
    exact hsmall.trans hlA
  have hln1hf :
      l * (n + 1) * (2 ^ f * f) ≤ S := by
    have hsmall :
        l * (n + 1) * (2 ^ f * f) ≤ l * (n + 1) * A := by
      dsimp [A]
      exact Nat.mul_le_mul_left (l * (n + 1))
        (Nat.mul_le_mul_left (2 ^ f) hf_le_f4)
    exact hsmall.trans hln1A
  have hln1h :
      l * (n + 1) * h * f ≤ S := by
    have hsmall :
        l * (n + 1) * h * f ≤ l * (n + 1) * (2 ^ f * f) := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left (l * (n + 1))
          (Nat.mul_le_mul_right f hh)
    exact hsmall.trans hln1hf
  have hln1 : l * (n + 1) ≤ S :=
    (Nat.le_mul_of_pos_right _ hA).trans hln1A
  have hkernelMul :
      l * (n + 1) * 2 *
          (f * 2 ^ f * ((f + f) * (f + f)) +
            2 ^ f * (f + 1) ^ 2 * (f * (f + f)) +
            (3 * (2 ^ f * f) + 1)) ≤
        32 * S := by
    have hm := Nat.mul_le_mul_left (l * (n + 1) * 2) hkernel
    have hscale := Nat.mul_le_mul_left 32 hln1A
    calc
      _ ≤ l * (n + 1) * 2 * (16 * A) := hm
      _ = 32 * (l * (n + 1) * A) := by ring
      _ ≤ 32 * S := hscale
  have h1 : 1 ≤ S := by
    have hA_le : A ≤ S := by
      dsimp [S]
      have hbase : 1 ≤ (l + 1) * (n + 2) :=
        Nat.mul_pos (by omega) (by omega)
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_right A hbase
    exact hA.trans hA_le
  unfold structuredPhysicalLineEqualityAndInterpolationCircuitCost
  simp only [Fintype.card_prod, Fintype.card_fin, hcard]
  rw [show
    structuredPhysicalLowDegreeCircuitCost f l n +
          (2 * (l * (2 ^ f * (2 * f))) + 1) +
          (3 * (l * ((n + 1) * (2 * (h * f)))) + 1) + 2 +
        (l * ((n + 1) * 2) *
              (f * 2 ^ f * ((f + f) * (f + f)) +
                2 ^ f * (f + 1) ^ 2 * (f * (f + f)) +
                (3 * (2 ^ f * f) + 1)) +
            l * ((n + 1) * 2) + 1) + 1 =
      structuredPhysicalLowDegreeCircuitCost f l n +
        4 * (l * (2 ^ f * f)) + 1 +
        6 * (l * (n + 1) * h * f) + 3 +
        (l * (n + 1) * 2 *
          (f * 2 ^ f * ((f + f) * (f + f)) +
            2 ^ f * (f + 1) ^ 2 * (f * (f + f)) +
            (3 * (2 ^ f * f) + 1))) +
        2 * (l * (n + 1)) + 2 by ring]
  rw [show
    200 * (l + 1) * (n + 2) * (2 ^ f * f ^ 4) =
      200 * S by
    dsimp [S, A]
    ring]
  have hlfA4 := Nat.mul_le_mul_left 4 hlfA
  have hln1h6 := Nat.mul_le_mul_left 6 hln1h
  have hln12 := Nat.mul_le_mul_left 2 hln1
  omega

/-- The constant `500000000 + circuitExpansion` (of the Spielman encoder circuits) in the gate
bound `structuredPhysicalFullBinaryLocalCircuitCost_le`. -/
def physicalDecisionCostCoefficient : ℕ :=
  500000000 + _root_.Codes.Spielman.spielmanECCFamily.circuitExpansion

/-- The binary local circuit cost `structuredPhysicalFullBinaryLocalCircuitCost` is at most
`physicalDecisionCostCoefficient · Q · f⁴`, where `Q` is the binary query count, assuming
`|F| = 2 ^ f`, `h ≤ 2 ^ f` and `deg ψ₁ ≤ generalWindowPsiDegree`. -/
theorem structuredPhysicalFullBinaryLocalCircuitCost_le
    (w L : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hL : 0 < L)
    (psi1 : MvPolynomial (Fin 4) F)
    (hpsi : psi1.totalDegree ≤ generalWindowPsiDegree)
    (hcard : Fintype.card F = 2 ^ f) (hh : h ≤ 2 ^ f) :
    structuredPhysicalFullBinaryLocalCircuitCost w L
        (l := l) (n := n) (h := h) basis hh4 psi1 ≤
      physicalDecisionCostCoefficient *
        binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountTiled w F h) L) *
        f ^ 4 := by
  let b := Fintype.card (proofOracleSlot l (n + 1)) * f
  let Q := bundledPhysicalGeneralFullQueryCountTiled w F h
  let R := Q * L
  let e := eccBlockLength b
  let K := R * (b + e)
  let P := K * f ^ 4
  have hbfactor : (l + 1) * (n + 2) * f ≤ b := by
    dsimp [b]
    rw [proofOracleSlot_card]
    have hn : n ≤ l * n := Nat.le_mul_of_pos_left n hl
    have hbase :
        (l + 1) * (n + 2) ≤ l + (l * (n + 1) + l) * 2 := by
      nlinarith
    exact Nat.mul_le_mul_right f hbase
  have hbl : l * f ≤ b := by
    have hsmall : l * f ≤ (l + 1) * (n + 2) * f := by
      have hlbase : l ≤ (l + 1) * (n + 2) := by
        calc
          l ≤ l + 1 := Nat.le_succ l
          _ ≤ (l + 1) * (n + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right f hlbase
    exact hsmall.trans hbfactor
  have hbpos : 0 < b := by
    have : 0 < l * f := Nat.mul_pos hl (by omega)
    omega
  have hQeq : Q = 7 * 2 ^ f + h + w := by
    dsimp [Q]
    simp [bundledPhysicalGeneralFullQueryCountTiled, hcard]
    ring
  have hQfield : 2 ^ f ≤ Q := by
    rw [hQeq]
    omega
  have hQw : w ≤ Q := by
    rw [hQeq]
    omega
  have hQpos : 0 < Q := (pow_pos (by omega) f).trans_le hQfield
  have hQ_R : Q ≤ R := by
    dsimp [R]
    exact Nat.le_mul_of_pos_right Q hL
  have hRpos : 0 < R := Nat.mul_pos hQpos hL
  have hbe : b ≤ e := by
    dsimp [e]
    exact le_eccBlockLength b
  have hRbK : R * b ≤ K := by
    dsimp [K]
    exact Nat.mul_le_mul_left R (Nat.le_add_right b e)
  have hReK : R * e ≤ K := by
    dsimp [K]
    exact Nat.mul_le_mul_left R (Nat.le_add_left e b)
  have hR_K : R ≤ K := by
    dsimp [K]
    exact Nat.le_mul_of_pos_right R (Nat.add_pos_left hbpos e)
  have hQbK : Q * b ≤ K := by
    exact (Nat.mul_le_mul_right b hQ_R).trans hRbK
  have hwbK : w * b ≤ K := by
    exact (Nat.mul_le_mul_right b hQw).trans hQbK
  have hKpos : 0 < K := Nat.mul_pos hRpos (Nat.add_pos_left hbpos e)
  have hf4pos : 0 < f ^ 4 := pow_pos (by omega) 4
  have hK_P : K ≤ P := by
    dsimp [P]
    exact Nat.le_mul_of_pos_right K hf4pos
  have hQbP : Q * b ≤ P := hQbK.trans hK_P
  have hRbP : R * b ≤ P := hRbK.trans hK_P
  have hReP : R * e ≤ P := hReK.trans hK_P
  have hRP : R ≤ P := hR_K.trans hK_P
  have hwbP : w * b ≤ P := hwbK.trans hK_P
  have hwP : w ≤ P := hQw.trans (hQ_R.trans (hR_K.trans hK_P))
  have h1P : 1 ≤ P := by
    have : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos hKpos hf4pos
    omega
  have hf3_le_f4 : f ^ 3 ≤ f ^ 4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega : 0 < f)
  have hlineCarrier :
      (l + 1) * (n + 2) * (2 ^ f * f ^ 4) ≤ P := by
    have hbase := Nat.mul_le_mul hQfield hbfactor
    have hbase' := Nat.mul_le_mul_right (f ^ 3) hbase
    have hQb3 := Nat.mul_le_mul_right (f ^ 3) hQbK
    have hK3 :
        K * f ^ 3 ≤ P := by
      dsimp [P]
      exact Nat.mul_le_mul_left K hf3_le_f4
    calc
      _ = (2 ^ f * ((l + 1) * (n + 2) * f)) * f ^ 3 := by ring
      _ ≤ Q * b * f ^ 3 := hbase'
      _ ≤ K * f ^ 3 := hQb3
      _ ≤ P := hK3
  have hedgeCarrier : l * 2 ^ f * f ^ 3 ≤ P := by
    have hbase := Nat.mul_le_mul hQfield hbl
    have hbase' := Nat.mul_le_mul_right (f ^ 2) hbase
    have hQb2 := Nat.mul_le_mul_right (f ^ 2) hQbK
    have hf2_le_f4 : f ^ 2 ≤ f ^ 4 := by
      have hfone : 1 ≤ f := by omega
      have hff : 1 ≤ f * f := Nat.mul_le_mul hfone hfone
      calc
        f ^ 2 = f ^ 2 * 1 := by ring
        _ ≤ f ^ 2 * (f * f) := Nat.mul_le_mul_left (f ^ 2) hff
        _ = f ^ 4 := by ring
    have hK2 :
        K * f ^ 2 ≤ P := by
      dsimp [P]
      exact Nat.mul_le_mul_left K hf2_le_f4
    calc
      _ = (2 ^ f * (l * f)) * f ^ 2 := by ring
      _ ≤ Q * b * f ^ 2 := hbase'
      _ ≤ K * f ^ 2 := hQb2
      _ ≤ P := hK2
  have hcardCarrier : l * 2 ^ f ≤ P := by
    have hf3 : 1 ≤ f ^ 3 := pow_pos (by omega : 0 < f) 3
    exact (Nat.le_mul_of_pos_right _ hf3).trans hedgeCarrier
  have hline :=
    structuredPhysicalLineEqualityAndInterpolationCircuitCost_le
      F (f := f) (l := l) (n := n) (h := h)
      (by omega) hcard hh
  have hlineP :
      structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h ≤
        200 * P := by
    calc
      _ ≤ 200 * ((l + 1) * (n + 2) * (2 ^ f * f ^ 4)) := by
        simpa [Nat.mul_assoc] using hline
      _ ≤ 200 * P := Nat.mul_le_mul_left 200 hlineCarrier
  have hedgeUniform :=
    (structuredPhysicalEdgeUniformCircuitCost_le_degreeBound
      basis hh4 psi1 hpsi).trans
      (structuredPhysicalEdgeCircuitCostBound_le_mul_cube (by omega))
  have hedgeTerm :
      Fintype.card (Fin l × F) *
          structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 ≤
        400000000 * P := by
    calc
      _ ≤ Fintype.card (Fin l × F) * (400000000 * f ^ 3) :=
        Nat.mul_le_mul_left _ hedgeUniform
      _ = 400000000 * (l * 2 ^ f * f ^ 3) := by
        simp only [Fintype.card_prod, Fintype.card_fin, hcard]
        ring
      _ ≤ 400000000 * P :=
        Nat.mul_le_mul_left 400000000 hedgeCarrier
  have hedgeCard :
      Fintype.card (Fin l × F) ≤ P := by
    simpa only [Fintype.card_prod, Fintype.card_fin, hcard] using
      hcardCarrier
  have hlink :
      w * (2 * b + 6) + w + 1 ≤ 10 * P := by
    have hwb2 := Nat.mul_le_mul_left 2 hwbP
    have hw7 := Nat.mul_le_mul_left 7 hwP
    rw [show w * (2 * b + 6) + w + 1 =
      2 * (w * b) + 7 * w + 1 by ring]
    omega
  have hfullLocal :
      structuredPhysicalFullLocalCircuitCost w
          (l := l) (n := n) (h := h) basis hh4 psi1 ≤
        400001000 * P := by
    unfold structuredPhysicalFullLocalCircuitCost
    change
      structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h +
          (Fintype.card (Fin l × F) *
              structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 +
            Fintype.card (Fin l × F) + 1) +
        (w * (2 * b + 6) + w + 1) + 2 ≤
      400001000 * P
    omega
  have hbalanced :
      structuredPhysicalFullBalancedLocalCircuitCost w L
          (l := l) (n := n) (h := h) basis hh4 psi1 ≤
        400001005 * P := by
    unfold structuredPhysicalFullBalancedLocalCircuitCost
    change
      structuredPhysicalFullLocalCircuitCost w
          (l := l) (n := n) (h := h) basis hh4 psi1 +
        3 * (R * b) + 2 ≤
      400001005 * P
    have hRb3 := Nat.mul_le_mul_left 3 hRbP
    omega
  have hinputChecks :
      R * (3 * (b + e) + 1) + R + 1 ≤ 6 * P := by
    have hK3 := Nat.mul_le_mul_left 3 hK_P
    rw [show R * (3 * (b + e) + 1) + R + 1 =
      3 * K + 2 * R + 1 by
      dsimp [K]
      ring]
    omega
  let cE := _root_.Codes.Spielman.spielmanECCFamily.circuitExpansion
  have hcodeChecks :
      R * (cE * b + 3 * e + 1) + R + 1 ≤
        (cE + 6) * P := by
    have hcE := Nat.mul_le_mul_left cE hRbP
    have he3 := Nat.mul_le_mul_left 3 hReP
    rw [show R * (cE * b + 3 * e + 1) + R + 1 =
      cE * (R * b) + 3 * (R * e) + 2 * R + 1 by ring]
    rw [show (cE + 6) * P = cE * P + 6 * P by ring]
    omega
  unfold structuredPhysicalFullBinaryLocalCircuitCost
  change
    structuredPhysicalFullBalancedLocalCircuitCost w L
        (l := l) (n := n) (h := h) basis hh4 psi1 +
      (R * (3 * (b + e) + 1) + R + 1) +
      (R * (cE * b + 3 * e + 1) + R + 1) + 2 ≤
    physicalDecisionCostCoefficient *
      binaryQueryCount
        (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountTiled w F h) L) *
      f ^ 4
  rw [show
    binaryQueryCount
        (Fintype.card (proofOracleSlot l (n + 1)) * f)
        (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountTiled w F h) L) = K by
    simp [K, R, Q, b, e, binaryQueryCount, balancedQueryCount]]
  rw [show physicalDecisionCostCoefficient * K * f ^ 4 =
      physicalDecisionCostCoefficient * P by
    dsimp [P]
    ring]
  unfold physicalDecisionCostCoefficient
  change
    structuredPhysicalFullBalancedLocalCircuitCost w L
        (l := l) (n := n) (h := h) basis hh4 psi1 +
      (R * (3 * (b + e) + 1) + R + 1) +
      (R * (cE * b + 3 * e + 1) + R + 1) + 2 ≤
    (500000000 + cE) * P
  rw [show (500000000 + cE) * P =
    500000000 * P + cE * P by ring]
  have hcodeChecks' :
      R * (cE * b + 3 * e + 1) + R + 1 ≤
        cE * P + 6 * P := by
    simpa [Nat.add_mul] using hcodeChecks
  omega

end

end
end PCP.BGHSV05
