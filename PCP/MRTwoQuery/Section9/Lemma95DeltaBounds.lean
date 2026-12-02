import PCP.MRTwoQuery.LDRC

/-!
# Bounds on `δ_min` for Lemma 9.5

Lemma 9.5 of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error", bounds the error of
the final RM◇Had (composed Reed–Muller/Hadamard) left-reader by
`δ_min ≤ C · max {(1/|L|)^Ω(1), m^O(1) (d'kΔ/|F|)^Ω(1), m^O(1) (1/|K|)^Ω(1), (1/Δ)^Ω(1)}`,
a bound recorded as `FinalRMHadDeltaBoundWitness`.  This file shows that each quantity arising in
the proof admits such a bound: the §9.4 inner bound (`RMHadInnerDeltaBoundWitness`) and its
scaled powers, each single term of the four-term maximum, the terms of the final RM-RR
(Reed–Muller right-reader) bound of Lemma 9.3 (`FinalRMRRDeltaBoundWitness`), the code-size term
`(d_in/|F| + 1/|L|)^c` of Lemma 18.1, and the maximum of two such bounds.
`finalRMHadDeltaBound_of_finalRMRR_scaledRpow` turns a powered RM-RR bound into an RM◇Had bound by
splitting on whether `d'kΔ/|F| ≤ 1`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
A §9.4 inner bound `δ ≤ C · max((1/|L|)^a, (1/Δ)^b)` is a final Lemma 9.5 bound with the same
constant and exponents; the field and `K` terms get exponent `1` and dimension exponent `0`.
-/
def finalRMHadDeltaBound_of_inner
    {deltaMin : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w : RMHadInnerDeltaBoundWitness deltaMin subfieldL Delta) :
    FinalRMHadDeltaBoundWitness deltaMin subfieldL decodingDegree tupleArity Delta
      fieldCard subfieldK dimension where
  constant := w.constant
  subfieldLExponent := w.subfieldExponent
  fieldExponent := 1
  subfieldKExponent := 1
  deltaExponent := w.degreeExponent
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := w.constant_pos
  subfieldLExponent_pos := w.subfieldExponent_pos
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := w.degreeExponent_pos
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    refine w.bound.trans ?_
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) w.subfieldExponent
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.degreeExponent
    have hmax : max termL termDelta ≤ max termL (max termField (max termK termDelta)) := by
      apply max_le
      · exact le_max_left _ _
      · calc
          termDelta ≤ max termK termDelta := le_max_right _ _
          _ ≤ max termField (max termK termDelta) := le_max_right _ _
          _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    exact mul_le_mul_of_nonneg_left (by simpa [termL, termField, termK, termDelta] using hmax)
      (le_of_lt w.constant_pos)

/--
If `δ ≤ C · max((1/|L|)^a, (1/Δ)^b)` (a §9.4 inner bound), `0 ≤ δ`, `0 < A` and `0 < c`, then
`(A · δ)^c` has a final Lemma 9.5 bound with constant `(A C)^c` and exponents `a c` and `b c`.
It is used for the terms of Lemma 18.1 that come from the inner reader in the proof of
Lemma 9.5.
-/
def finalRMHadDeltaBound_of_inner_scaledRpow
    {deltaMin scale c : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w : RMHadInnerDeltaBoundWitness deltaMin subfieldL Delta)
    (hdelta : 0 ≤ deltaMin) (hscale : 0 < scale) (hc : 0 < c) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (scale * deltaMin) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := Real.rpow (scale * w.constant) c
  subfieldLExponent := w.subfieldExponent * c
  fieldExponent := 1
  subfieldKExponent := 1
  deltaExponent := w.degreeExponent * c
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := Real.rpow_pos_of_pos (mul_pos hscale w.constant_pos) c
  subfieldLExponent_pos := mul_pos w.subfieldExponent_pos hc
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := mul_pos w.degreeExponent_pos hc
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let baseL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) w.subfieldExponent
    let baseDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.degreeExponent
    let innerMax : ℝ := max baseL baseDelta
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (w.subfieldExponent * c)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (w.degreeExponent * c)
    have hscaled :
        scale * deltaMin ≤ scale * (w.constant * innerMax) :=
      mul_le_mul_of_nonneg_left (by simpa [baseL, baseDelta, innerMax] using w.bound)
        (le_of_lt hscale)
    have hpowle :
        Real.rpow (scale * deltaMin) c ≤
          Real.rpow (scale * (w.constant * innerMax)) c :=
      Real.rpow_le_rpow (mul_nonneg (le_of_lt hscale) hdelta) hscaled (le_of_lt hc)
    have hbaseL_nonneg : 0 ≤ baseL := by
      dsimp [baseL]
      positivity
    have hbaseDelta_nonneg : 0 ≤ baseDelta := by
      dsimp [baseDelta]
      positivity
    have hinnerMax_nonneg : 0 ≤ innerMax := by
      dsimp [innerMax]
      exact hbaseL_nonneg.trans (le_max_left _ _)
    have hsplit :
        Real.rpow (scale * (w.constant * innerMax)) c =
          Real.rpow (scale * w.constant) c * Real.rpow innerMax c := by
      rw [show scale * (w.constant * innerMax) = (scale * w.constant) * innerMax by ring]
      exact Real.mul_rpow (le_of_lt (mul_pos hscale w.constant_pos)) hinnerMax_nonneg
    have hmaxPow :
        Real.rpow innerMax c = max termL termDelta := by
      calc
        Real.rpow innerMax c = Real.rpow (max baseL baseDelta) c := by
          rfl
        _ = max (Real.rpow baseL c) (Real.rpow baseDelta c) :=
          Real.rpow_max hbaseL_nonneg hbaseDelta_nonneg (le_of_lt hc)
        _ = max termL termDelta := by
          congr 1
          · dsimp [baseL, termL]
            exact (Real.rpow_mul (by positivity) w.subfieldExponent c).symm
          · dsimp [baseDelta, termDelta]
            exact (Real.rpow_mul (by positivity) w.degreeExponent c).symm
    have hmax :
        max termL termDelta ≤ max termL (max termField (max termK termDelta)) := by
      apply max_le
      · exact le_max_left _ _
      · calc
          termDelta ≤ max termK termDelta := le_max_right _ _
          _ ≤ max termField (max termK termDelta) := le_max_right _ _
          _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    calc
      Real.rpow (scale * deltaMin) c
          ≤ Real.rpow (scale * (w.constant * innerMax)) c := hpowle
      _ = Real.rpow (scale * w.constant) c * Real.rpow innerMax c := hsplit
      _ = Real.rpow (scale * w.constant) c * max termL termDelta := by rw [hmaxPow]
      _ ≤ Real.rpow (scale * w.constant) c *
            max termL (max termField (max termK termDelta)) :=
          mul_le_mul_of_nonneg_left hmax
            (le_of_lt (Real.rpow_pos_of_pos (mul_pos hscale w.constant_pos) c))
      _ = Real.rpow (scale * w.constant) c *
            max
              (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (w.subfieldExponent * c))
              (max
                (Real.rpow (dimension : ℝ) (0 : ℝ) *
                  Real.rpow
                    (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
                    (1 : ℝ))
                (max
                  (Real.rpow (dimension : ℝ) (0 : ℝ) *
                    Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ))
                  (Real.rpow ((1 : ℝ) / (Delta : ℝ)) (w.degreeExponent * c)))) := by
          simp [termL, termField, termK, termDelta]

/--
For `0 < c`, the term `(1/|L|)^c` has a final Lemma 9.5 bound with constant `1`: it is the first
term of the maximum.
-/
def finalRMHadDeltaBound_of_subfieldLTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := c
  fieldExponent := 1
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := hc
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have hbranch :
        Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c = termL := by
          rfl
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_left _ _
    simp [termL, termField, termK, termDelta] at hbranch ⊢

/--
For `0 < c`, the term `(1/|K|)^c` has a final Lemma 9.5 bound: it is the `K` term of the maximum.
It is used for the `K` term of the final RM-RR bound.
-/
def finalRMHadDeltaBound_of_subfieldKTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := 1
  subfieldKExponent := c
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := hc
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) c
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have hbranch :
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) c = termK := by
          simp [termK]
        _ ≤ max termK termDelta := le_max_left _ _
        _ ≤ max termField (max termK termDelta) := le_max_right _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simp [termL, termField, termK, termDelta] at hbranch ⊢

/--
If `|F| > 0`, `k ≥ 1` and `Δ > 0`, the term `(d/|F|)^c` (with `0 < c`) is bounded by the field
term `m^0 · (d k Δ/|F|)^c` of the final Lemma 9.5 maximum.
-/
def finalRMHadDeltaBound_of_outerDegreeTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) (hDelta : 0 < Delta) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := c
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := hc
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have htuple_pos : 0 < tupleArity :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one htuple
    have hnum_nat : decodingDegree ≤ decodingDegree * tupleArity * Delta := by
      calc
        decodingDegree ≤ decodingDegree * tupleArity := by
          simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left decodingDegree htuple_pos
        _ ≤ decodingDegree * tupleArity * Delta :=
          Nat.le_mul_of_pos_right _ hDelta
    have hnum :
        (decodingDegree : ℝ) ≤ ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have hbase :
        (decodingDegree : ℝ) / (fieldCard : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hfield)
    have hbranch :
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) c
            ≤ Real.rpow
                (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c := by
              exact Real.rpow_le_rpow (by positivity) hbase (le_of_lt hc)
        _ = termField := by
              simp [termField]
        _ ≤ max termField (max termK termDelta) := le_max_left _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simpa [termL, termField, termK, termDelta] using hbranch

/--
If `|F| > 0` and `Δ > 0`, the RM-RR field term `(d k/|F|)^c` (with `0 < c`) is bounded by the
field term `(d k Δ/|F|)^c` of the final Lemma 9.5 maximum.
-/
def finalRMHadDeltaBound_of_tupleFieldTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (hDelta : 0 < Delta) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := c
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := hc
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have hnum_nat :
        decodingDegree * tupleArity ≤ decodingDegree * tupleArity * Delta :=
      Nat.le_mul_of_pos_right _ hDelta
    have hnum :
        ((decodingDegree * tupleArity : ℕ) : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have hbase :
        ((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hfield)
    have hbranch :
        Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) c
            ≤ Real.rpow
                (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c := by
              exact Real.rpow_le_rpow (by positivity) hbase (le_of_lt hc)
        _ = termField := by
              simp [termField]
        _ ≤ max termField (max termK termDelta) := le_max_left _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simpa [termL, termField, termK, termDelta] using hbranch

/--
If `|F| > 0` and `k ≥ 1`, the RM-RR term `(d Δ/|F|)^c` (with `0 < c`) is bounded by the field
term `(d k Δ/|F|)^c` of the final Lemma 9.5 maximum.
-/
def finalRMHadDeltaBound_of_deltaFieldTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := c
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := hc
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have htuple_pos : 0 < tupleArity :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one htuple
    have hnum_nat :
        decodingDegree * Delta ≤ decodingDegree * tupleArity * Delta := by
      have hd_le : decodingDegree ≤ decodingDegree * tupleArity := by
        simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left decodingDegree htuple_pos
      calc
        decodingDegree * Delta ≤ (decodingDegree * tupleArity) * Delta :=
          Nat.mul_le_mul_right Delta hd_le
        _ = decodingDegree * tupleArity * Delta := by rfl
    have hnum :
        ((decodingDegree * Delta : ℕ) : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have hbase :
        ((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hfield)
    have hbranch :
        Real.rpow (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c
            ≤ Real.rpow
                (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c := by
              exact Real.rpow_le_rpow (by positivity) hbase (le_of_lt hc)
        _ = termField := by
              simp [termField]
        _ ≤ max termField (max termK termDelta) := le_max_left _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simpa [termL, termField, termK, termDelta] using hbranch

/-- For `e ≥ 0` and `g > 0`, the RM-RR term `m^e (1/|K|)^g` is the `K` term of the final
Lemma 9.5 maximum. -/
def finalRMHadDeltaBound_of_dimensionKTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {dimensionExponent subfieldExponent : ℝ}
    (hdim : 0 ≤ dimensionExponent) (hsubfield : 0 < subfieldExponent) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (dimension : ℝ) dimensionExponent *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) subfieldExponent)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := 1
  subfieldKExponent := subfieldExponent
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := dimensionExponent
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := hsubfield
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := hdim
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) dimensionExponent *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) subfieldExponent
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have hbranch :
        Real.rpow (dimension : ℝ) dimensionExponent *
            Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) subfieldExponent ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow (dimension : ℝ) dimensionExponent *
            Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) subfieldExponent = termK := by
          rfl
        _ ≤ max termK termDelta := le_max_left _ _
        _ ≤ max termField (max termK termDelta) := le_max_right _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simp [termL, termField, termK, termDelta] at hbranch ⊢

/--
If `|F| > 0`, `k ≥ 1` and `Δ > 0`, the RM-RR term `m^e (d/|F|)^b` (with `e ≥ 0`, `b > 0`) is
bounded by the field term `m^e (d k Δ/|F|)^b` of the final Lemma 9.5 maximum.
-/
def finalRMHadDeltaBound_of_dimensionDegreeTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {dimensionExponent degreeExponent : ℝ}
    (hdim : 0 ≤ dimensionExponent) (hdegree : 0 < degreeExponent)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) (hDelta : 0 < Delta) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (dimension : ℝ) dimensionExponent *
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := degreeExponent
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := dimensionExponent
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := hdegree
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := hdim
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) dimensionExponent *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
          degreeExponent
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have htuple_pos : 0 < tupleArity :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one htuple
    have hnum_nat : decodingDegree ≤ decodingDegree * tupleArity * Delta := by
      calc
        decodingDegree ≤ decodingDegree * tupleArity := by
          simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left decodingDegree htuple_pos
        _ ≤ decodingDegree * tupleArity * Delta :=
          Nat.le_mul_of_pos_right _ hDelta
    have hnum :
        (decodingDegree : ℝ) ≤ ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have hbase :
        (decodingDegree : ℝ) / (fieldCard : ℝ) ≤
          ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hfield)
    have hpow :
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent ≤
          Real.rpow
            (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
            degreeExponent :=
      Real.rpow_le_rpow (by positivity) hbase (le_of_lt hdegree)
    have hprod :
        Real.rpow (dimension : ℝ) dimensionExponent *
            Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent ≤
          termField := by
      dsimp [termField]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hbranch :
        Real.rpow (dimension : ℝ) dimensionExponent *
            Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow (dimension : ℝ) dimensionExponent *
            Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) degreeExponent
            ≤ termField := hprod
        _ ≤ max termField (max termK termDelta) := le_max_left _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simpa [termL, termField, termK, termDelta] using hbranch

/-- For `0 < c`, the term `(1/Δ)^c` is the `Δ` term of the final Lemma 9.5 maximum. -/
def finalRMHadDeltaBound_of_deltaTerm
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    {c : ℝ} (hc : 0 < c) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow ((1 : ℝ) / (Delta : ℝ)) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := 1
  subfieldKExponent := 1
  deltaExponent := c
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := hc
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) c
    have hbranch :
        Real.rpow ((1 : ℝ) / (Delta : ℝ)) c ≤
          max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow ((1 : ℝ) / (Delta : ℝ)) c = termDelta := by
          rfl
        _ ≤ max termK termDelta := le_max_right _ _
        _ ≤ max termField (max termK termDelta) := le_max_right _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    simp [termL, termField, termK, termDelta] at hbranch ⊢

/--
The code-size term `((d_in/|F| + 1/|L|) · A)^c` of Lemma 18.1 has a final Lemma 9.5 bound,
provided `A, c, |L|, |F| > 0` and `d_in/|F| ≤ d k Δ/|F|`.  This is the paper's absorption of
`(d_in/|F| + 1/|L|)^c`: the sum is at most twice the maximum of `1/|L|` and `d k Δ/|F|`, and the
constant is `(2A)^c`.
-/
def finalRMHadDeltaBound_of_codeSmallTerm
    {subfieldL innerDecodingDegree decodingDegree tupleArity Delta fieldCard subfieldK
      dimension : ℕ}
    {scale c : ℝ} (hscale : 0 < scale) (hc : 0 < c)
    (hsubfieldL : 0 < (subfieldL : ℝ)) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      (innerDecodingDegree : ℝ) / (fieldCard : ℝ) ≤
        ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        ((((innerDecodingDegree : ℝ) / (fieldCard : ℝ)) +
          (1 : ℝ) / (subfieldL : ℝ)) * scale) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := Real.rpow (2 * scale) c
  subfieldLExponent := c
  fieldExponent := c
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := Real.rpow_pos_of_pos (mul_pos (by norm_num) hscale) c
  subfieldLExponent_pos := hc
  fieldExponent_pos := hc
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let baseL : ℝ := (1 : ℝ) / (subfieldL : ℝ)
    let baseField : ℝ :=
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)
    let codeField : ℝ := (innerDecodingDegree : ℝ) / (fieldCard : ℝ)
    let baseMax : ℝ := max baseL baseField
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) c
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have hbaseL_pos : 0 < baseL := by
      dsimp [baseL]
      exact div_pos zero_lt_one hsubfieldL
    have hbaseL_nonneg : 0 ≤ baseL := le_of_lt hbaseL_pos
    have hbaseField_nonneg : 0 ≤ baseField := by
      dsimp [baseField]
      exact div_nonneg (by positivity) (le_of_lt hfield)
    have hcodeField_nonneg : 0 ≤ codeField := by
      dsimp [codeField]
      exact div_nonneg (by positivity) (le_of_lt hfield)
    have hcodeField_le : codeField ≤ baseField := by
      simpa [codeField, baseField] using hfieldRatio
    have hbaseMax_nonneg : 0 ≤ baseMax := hbaseL_nonneg.trans (le_max_left _ _)
    have hsum_le : codeField + baseL ≤ 2 * baseMax := by
      calc
        codeField + baseL ≤ baseMax + baseMax := by
          exact add_le_add (hcodeField_le.trans (le_max_right _ _)) (le_max_left _ _)
        _ = 2 * baseMax := by ring
    have hscaled :
        (codeField + baseL) * scale ≤ (2 * scale) * baseMax := by
      calc
        (codeField + baseL) * scale ≤ (2 * baseMax) * scale :=
          mul_le_mul_of_nonneg_right hsum_le (le_of_lt hscale)
        _ = (2 * scale) * baseMax := by ring
    have hleft_nonneg : 0 ≤ (codeField + baseL) * scale :=
      mul_nonneg (add_nonneg hcodeField_nonneg hbaseL_nonneg) (le_of_lt hscale)
    have hpowle :
        Real.rpow ((codeField + baseL) * scale) c ≤
          Real.rpow ((2 * scale) * baseMax) c :=
      Real.rpow_le_rpow hleft_nonneg hscaled (le_of_lt hc)
    have hsplit :
        Real.rpow ((2 * scale) * baseMax) c =
          Real.rpow (2 * scale) c * Real.rpow baseMax c :=
      Real.mul_rpow (le_of_lt (mul_pos (by norm_num) hscale)) hbaseMax_nonneg
    have hmaxPow :
        Real.rpow baseMax c = max termL termField := by
      calc
        Real.rpow baseMax c = max (Real.rpow baseL c) (Real.rpow baseField c) :=
          Real.rpow_max hbaseL_nonneg hbaseField_nonneg (le_of_lt hc)
        _ = max termL termField := by
          simp [baseL, baseField, termL, termField]
    have hmax :
        max termL termField ≤ max termL (max termField (max termK termDelta)) := by
      apply max_le
      · exact le_max_left _ _
      · calc
          termField ≤ max termField (max termK termDelta) := le_max_left _ _
          _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    calc
      Real.rpow ((codeField + baseL) * scale) c
          ≤ Real.rpow ((2 * scale) * baseMax) c := hpowle
      _ = Real.rpow (2 * scale) c * Real.rpow baseMax c := hsplit
      _ = Real.rpow (2 * scale) c * max termL termField := by rw [hmaxPow]
      _ ≤ Real.rpow (2 * scale) c *
            max termL (max termField (max termK termDelta)) :=
          mul_le_mul_of_nonneg_left hmax
            (le_of_lt (Real.rpow_pos_of_pos (mul_pos (by norm_num) hscale) c))
      _ = Real.rpow (2 * scale) c *
            max
              (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) c)
              (max
                (Real.rpow (dimension : ℝ) (0 : ℝ) *
                  Real.rpow
                    (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
                    c)
                (max
                  (Real.rpow (dimension : ℝ) (0 : ℝ) *
                    Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ))
                  (Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)))) := by
          simp [termL, termField, termK, termDelta]

/--
If `δ ≤ 1` and the final field ratio satisfies `d k Δ/|F| ≥ 1`, then `δ` has a final Lemma 9.5
bound with constant `1`, because the field term of the maximum is then at least `1`.
-/
def finalRMHadDeltaBound_of_le_one_of_finalFieldRatio_ge_one
    {deltaMin : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (hdelta : deltaMin ≤ 1)
    (hfieldRatio :
      1 ≤ ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) :
    FinalRMHadDeltaBoundWitness deltaMin subfieldL decodingDegree tupleArity Delta
      fieldCard subfieldK dimension where
  constant := 1
  subfieldLExponent := 1
  fieldExponent := 1
  subfieldKExponent := 1
  deltaExponent := 1
  dimensionExponentF := 0
  dimensionExponentK := 0
  constant_pos := by norm_num
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := by norm_num
  subfieldKExponent_pos := by norm_num
  deltaExponent_pos := by norm_num
  dimensionExponentF_nonneg := by norm_num
  dimensionExponentK_nonneg := by norm_num
  bound := by
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow
          (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
          (1 : ℝ)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (0 : ℝ) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)
    have htermField : 1 ≤ termField := by
      simpa [termField] using hfieldRatio
    have hmax :
        1 ≤ max termL (max termField (max termK termDelta)) := by
      calc
        1 ≤ termField := htermField
        _ ≤ max termField (max termK termDelta) := le_max_left _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    calc
      deltaMin ≤ 1 := hdelta
      _ ≤ max termL (max termField (max termK termDelta)) := hmax
      _ = 1 *
          max
            (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ))
            (max
              (Real.rpow (dimension : ℝ) (0 : ℝ) *
                Real.rpow
                  (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
                  (1 : ℝ))
              (max
                (Real.rpow (dimension : ℝ) (0 : ℝ) *
                  Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (1 : ℝ))
                (Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 : ℝ)))) := by
          simp [termL, termField, termK, termDelta]

/--
The final RM-RR bound of Lemma 9.3 gives the final Lemma 9.5 bound for `(A · δ)^c` when the
final field ratio is small.  Precisely: if `δ` has a `FinalRMRRDeltaBoundWitness`, `0 ≤ δ`,
`0 < A`, `0 < c`, `|F| > 0`, `k ≥ 1`, `Δ > 0`, `m ≥ 1` and `d k Δ/|F| ≤ 1`, then `(A · δ)^c` has a
`FinalRMHadDeltaBoundWitness`.

The RM-RR field terms with bases `d k/|F|`, `d Δ/|F|` and `d/|F|` are each dominated by the final
field term with base `d k Δ/|F|`, so the final field exponent is `c` times the minimum of the
three RM-RR field exponents.  The `K` and `Δ` exponents and the dimension exponents are those of
the RM-RR bound times `c`, and the `L` exponent is `1`.
-/
def finalRMHadDeltaBound_of_finalRMRR_scaledRpow_of_finalFieldRatio_le_one
    {deltaMin scale c : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w : FinalRMRRDeltaBoundWitness deltaMin decodingDegree tupleArity fieldCard
      subfieldK dimension Delta)
    (hdelta : 0 ≤ deltaMin) (hscale : 0 < scale) (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) (hDelta : 0 < Delta)
    (hdimension : 1 ≤ dimension)
    (hfinalFieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (scale * deltaMin) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension where
  constant := Real.rpow (scale * w.constant) c
  subfieldLExponent := 1
  fieldExponent := min w.fieldExponent (min w.deltaExponent w.degreeExponent) * c
  subfieldKExponent := w.subfieldExponent * c
  deltaExponent := w.finalDeltaExponent * c
  dimensionExponentF := w.dimensionExponentF * c
  dimensionExponentK := w.dimensionExponentK * c
  constant_pos := Real.rpow_pos_of_pos (mul_pos hscale w.constant_pos) c
  subfieldLExponent_pos := by norm_num
  fieldExponent_pos := by
    exact mul_pos
      (lt_min w.fieldExponent_pos (lt_min w.deltaExponent_pos w.degreeExponent_pos)) hc
  subfieldKExponent_pos := mul_pos w.subfieldExponent_pos hc
  deltaExponent_pos := mul_pos w.finalDeltaExponent_pos hc
  dimensionExponentF_nonneg := mul_nonneg w.dimensionExponentF_nonneg (le_of_lt hc)
  dimensionExponentK_nonneg := mul_nonneg w.dimensionExponentK_nonneg (le_of_lt hc)
  bound := by
    let p : ℝ := min w.fieldExponent (min w.deltaExponent w.degreeExponent)
    let X : ℝ := ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)
    let A : ℝ :=
      Real.rpow (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ))
        w.fieldExponent
    let B : ℝ :=
      Real.rpow (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
        w.deltaExponent
    let Kterm : ℝ :=
      Real.rpow (dimension : ℝ) w.dimensionExponentK *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent
    let Dterm : ℝ :=
      Real.rpow (dimension : ℝ) w.dimensionExponentF *
        Real.rpow ((decodingDegree : ℝ) / (fieldCard : ℝ)) w.degreeExponent
    let Eterm : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.finalDeltaExponent
    let rmMax : ℝ := max A (max B (max Kterm (max Dterm Eterm)))
    let termL : ℝ := Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ)
    let termField : ℝ :=
      Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
        Real.rpow X (p * c)
    let termK : ℝ :=
      Real.rpow (dimension : ℝ) (w.dimensionExponentK * c) *
        Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (w.subfieldExponent * c)
    let termDelta : ℝ := Real.rpow ((1 : ℝ) / (Delta : ℝ)) (w.finalDeltaExponent * c)
    have hc_nonneg : 0 ≤ c := le_of_lt hc
    have hp_pos : 0 < p := by
      dsimp [p]
      exact lt_min w.fieldExponent_pos (lt_min w.deltaExponent_pos w.degreeExponent_pos)
    have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
    have hp_le_field : p ≤ w.fieldExponent := by
      dsimp [p]
      exact min_le_left _ _
    have hp_le_delta : p ≤ w.deltaExponent := by
      dsimp [p]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hp_le_degree : p ≤ w.degreeExponent := by
      dsimp [p]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hX_nonneg : 0 ≤ X := by
      dsimp [X]
      exact div_nonneg (by positivity) (le_of_lt hfield)
    have hdim_one : (1 : ℝ) ≤ (dimension : ℝ) := by
      exact_mod_cast hdimension
    have hdimF_one : 1 ≤ Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) :=
      Real.one_le_rpow hdim_one (mul_nonneg w.dimensionExponentF_nonneg hc_nonneg)
    have htermField_nonneg : 0 ≤ termField := by
      dsimp [termField]
      positivity
    have hfinalMax_field :
        termField ≤ max termL (max termField (max termK termDelta)) := by
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hfinalMax_K :
        termK ≤ max termL (max termField (max termK termDelta)) := by
      calc
        termK ≤ max termK termDelta := le_max_left _ _
        _ ≤ max termField (max termK termDelta) := le_max_right _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    have hfinalMax_Delta :
        termDelta ≤ max termL (max termField (max termK termDelta)) := by
      calc
        termDelta ≤ max termK termDelta := le_max_right _ _
        _ ≤ max termField (max termK termDelta) := le_max_right _ _
        _ ≤ max termL (max termField (max termK termDelta)) := le_max_right _ _
    have htuple_pos : 0 < tupleArity :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one htuple
    have htupleBranch_le_X :
        (((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)) ≤ X := by
      have hnum :
          (decodingDegree * tupleArity : ℕ) ≤
            decodingDegree * tupleArity * Delta :=
        Nat.le_mul_of_pos_right _ hDelta
      dsimp [X]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (le_of_lt hfield)
    have hdeltaBranch_le_X :
        (((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)) ≤ X := by
      have hd_le : decodingDegree ≤ decodingDegree * tupleArity :=
        Nat.le_mul_of_pos_right _ htuple_pos
      have hnum :
          (decodingDegree * Delta : ℕ) ≤ decodingDegree * tupleArity * Delta := by
        calc
          decodingDegree * Delta ≤ (decodingDegree * tupleArity) * Delta :=
            Nat.mul_le_mul_right Delta hd_le
          _ = decodingDegree * tupleArity * Delta := by rfl
      dsimp [X]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (le_of_lt hfield)
    have hdegreeBranch_le_X :
        ((decodingDegree : ℝ) / (fieldCard : ℝ)) ≤ X := by
      have hnum :
          decodingDegree ≤ decodingDegree * tupleArity * Delta := by
        calc
          decodingDegree ≤ decodingDegree * tupleArity :=
            Nat.le_mul_of_pos_right _ htuple_pos
          _ ≤ decodingDegree * tupleArity * Delta :=
            Nat.le_mul_of_pos_right _ hDelta
      dsimp [X]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (le_of_lt hfield)
    have hA_final :
        Real.rpow A c ≤ max termL (max termField (max termK termDelta)) := by
      let Y : ℝ := ((decodingDegree * tupleArity : ℕ) : ℝ) / (fieldCard : ℝ)
      have hY_nonneg : 0 ≤ Y := by
        dsimp [Y]
        exact div_nonneg (by positivity) (le_of_lt hfield)
      have hY_le_X : Y ≤ X := by
        simpa [Y] using htupleBranch_le_X
      have hpow_base :
          Real.rpow Y (w.fieldExponent * c) ≤ Real.rpow X (w.fieldExponent * c) :=
        Real.rpow_le_rpow hY_nonneg hY_le_X
          (mul_nonneg (le_of_lt w.fieldExponent_pos) hc_nonneg)
      have hpow_exp :
          Real.rpow X (w.fieldExponent * c) ≤ Real.rpow X (p * c) :=
        Real.rpow_le_rpow_of_exponent_ge' hX_nonneg hfinalFieldRatio
          (mul_nonneg hp_nonneg hc_nonneg)
          (mul_le_mul_of_nonneg_right hp_le_field hc_nonneg)
      have htoField :
          Real.rpow X (p * c) ≤ termField := by
        calc
          Real.rpow X (p * c) = 1 * Real.rpow X (p * c) := by ring
          _ ≤ Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
                Real.rpow X (p * c) :=
            mul_le_mul_of_nonneg_right hdimF_one (Real.rpow_nonneg hX_nonneg _)
          _ = termField := by rfl
      calc
        Real.rpow A c = Real.rpow Y (w.fieldExponent * c) := by
          dsimp [A, Y]
          exact (Real.rpow_mul hY_nonneg w.fieldExponent c).symm
        _ ≤ Real.rpow X (w.fieldExponent * c) := hpow_base
        _ ≤ Real.rpow X (p * c) := hpow_exp
        _ ≤ termField := htoField
        _ ≤ max termL (max termField (max termK termDelta)) := hfinalMax_field
    have hB_final :
        Real.rpow B c ≤ max termL (max termField (max termK termDelta)) := by
      let Y : ℝ := ((decodingDegree * Delta : ℕ) : ℝ) / (fieldCard : ℝ)
      have hY_nonneg : 0 ≤ Y := by
        dsimp [Y]
        exact div_nonneg (by positivity) (le_of_lt hfield)
      have hY_le_X : Y ≤ X := by
        simpa [Y] using hdeltaBranch_le_X
      have hpow_base :
          Real.rpow Y (w.deltaExponent * c) ≤ Real.rpow X (w.deltaExponent * c) :=
        Real.rpow_le_rpow hY_nonneg hY_le_X
          (mul_nonneg (le_of_lt w.deltaExponent_pos) hc_nonneg)
      have hpow_exp :
          Real.rpow X (w.deltaExponent * c) ≤ Real.rpow X (p * c) :=
        Real.rpow_le_rpow_of_exponent_ge' hX_nonneg hfinalFieldRatio
          (mul_nonneg hp_nonneg hc_nonneg)
          (mul_le_mul_of_nonneg_right hp_le_delta hc_nonneg)
      have htoField :
          Real.rpow X (p * c) ≤ termField := by
        calc
          Real.rpow X (p * c) = 1 * Real.rpow X (p * c) := by ring
          _ ≤ Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
                Real.rpow X (p * c) :=
            mul_le_mul_of_nonneg_right hdimF_one (Real.rpow_nonneg hX_nonneg _)
          _ = termField := by rfl
      calc
        Real.rpow B c = Real.rpow Y (w.deltaExponent * c) := by
          dsimp [B, Y]
          exact (Real.rpow_mul hY_nonneg w.deltaExponent c).symm
        _ ≤ Real.rpow X (w.deltaExponent * c) := hpow_base
        _ ≤ Real.rpow X (p * c) := hpow_exp
        _ ≤ termField := htoField
        _ ≤ max termL (max termField (max termK termDelta)) := hfinalMax_field
    have hD_final :
        Real.rpow Dterm c ≤ max termL (max termField (max termK termDelta)) := by
      let Y : ℝ := (decodingDegree : ℝ) / (fieldCard : ℝ)
      have hY_nonneg : 0 ≤ Y := by
        dsimp [Y]
        exact div_nonneg (by positivity) (le_of_lt hfield)
      have hY_le_X : Y ≤ X := by
        simpa [Y] using hdegreeBranch_le_X
      have hdimBase_nonneg :
          0 ≤ Real.rpow (dimension : ℝ) w.dimensionExponentF := by
        exact Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _
      have hdegreeBase_nonneg : 0 ≤ Real.rpow Y w.degreeExponent := by
        exact Real.rpow_nonneg hY_nonneg _
      have hpow_base :
          Real.rpow Y (w.degreeExponent * c) ≤ Real.rpow X (w.degreeExponent * c) :=
        Real.rpow_le_rpow hY_nonneg hY_le_X
          (mul_nonneg (le_of_lt w.degreeExponent_pos) hc_nonneg)
      have hpow_exp :
          Real.rpow X (w.degreeExponent * c) ≤ Real.rpow X (p * c) :=
        Real.rpow_le_rpow_of_exponent_ge' hX_nonneg hfinalFieldRatio
          (mul_nonneg hp_nonneg hc_nonneg)
          (mul_le_mul_of_nonneg_right hp_le_degree hc_nonneg)
      have hprod_le :
          Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
              Real.rpow Y (w.degreeExponent * c) ≤
            termField := by
        dsimp [termField]
        exact mul_le_mul_of_nonneg_left (hpow_base.trans hpow_exp)
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
      calc
        Real.rpow Dterm c =
            Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
              Real.rpow Y (w.degreeExponent * c) := by
          change
            Real.rpow
              (Real.rpow (dimension : ℝ) w.dimensionExponentF *
                Real.rpow Y w.degreeExponent) c =
              Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
                Real.rpow Y (w.degreeExponent * c)
          calc
            Real.rpow
                (Real.rpow (dimension : ℝ) w.dimensionExponentF *
                  Real.rpow Y w.degreeExponent) c =
              Real.rpow (Real.rpow (dimension : ℝ) w.dimensionExponentF) c *
                Real.rpow (Real.rpow Y w.degreeExponent) c := by
                exact Real.mul_rpow hdimBase_nonneg hdegreeBase_nonneg
            _ =
              Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
                Real.rpow Y (w.degreeExponent * c) := by
                have h1 :
                    Real.rpow (Real.rpow (dimension : ℝ) w.dimensionExponentF) c =
                      Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) := by
                  exact (Real.rpow_mul (by exact_mod_cast Nat.zero_le dimension)
                    w.dimensionExponentF c).symm
                have h2 :
                    Real.rpow (Real.rpow Y w.degreeExponent) c =
                      Real.rpow Y (w.degreeExponent * c) := by
                  exact (Real.rpow_mul hY_nonneg w.degreeExponent c).symm
                rw [h1, h2]
        _ ≤ termField := hprod_le
        _ ≤ max termL (max termField (max termK termDelta)) := hfinalMax_field
    have hK_final :
        Real.rpow Kterm c ≤ max termL (max termField (max termK termDelta)) := by
      have hdimBase_nonneg :
          0 ≤ Real.rpow (dimension : ℝ) w.dimensionExponentK := by
        exact Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _
      have hsubBase_nonneg :
          0 ≤ Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent := by
        exact Real.rpow_nonneg (div_nonneg zero_le_one (by positivity)) _
      calc
        Real.rpow Kterm c = termK := by
          change
            Real.rpow
              (Real.rpow (dimension : ℝ) w.dimensionExponentK *
                Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent) c =
              Real.rpow (dimension : ℝ) (w.dimensionExponentK * c) *
                Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (w.subfieldExponent * c)
          calc
            Real.rpow
                (Real.rpow (dimension : ℝ) w.dimensionExponentK *
                  Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent) c =
              Real.rpow (Real.rpow (dimension : ℝ) w.dimensionExponentK) c *
                Real.rpow
                  (Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent) c := by
                exact Real.mul_rpow hdimBase_nonneg hsubBase_nonneg
            _ =
              Real.rpow (dimension : ℝ) (w.dimensionExponentK * c) *
                Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (w.subfieldExponent * c) := by
                have h1 :
                    Real.rpow (Real.rpow (dimension : ℝ) w.dimensionExponentK) c =
                      Real.rpow (dimension : ℝ) (w.dimensionExponentK * c) := by
                  exact (Real.rpow_mul (by exact_mod_cast Nat.zero_le dimension)
                    w.dimensionExponentK c).symm
                have h2 :
                    Real.rpow
                        (Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) w.subfieldExponent) c =
                      Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (w.subfieldExponent * c) := by
                  exact (Real.rpow_mul (div_nonneg zero_le_one (by positivity))
                    w.subfieldExponent c).symm
                rw [h1, h2]
        _ ≤ max termL (max termField (max termK termDelta)) := hfinalMax_K
    have hE_final :
        Real.rpow Eterm c ≤ max termL (max termField (max termK termDelta)) := by
      calc
        Real.rpow Eterm c = termDelta := by
          change
            Real.rpow (Real.rpow ((1 : ℝ) / (Delta : ℝ)) w.finalDeltaExponent) c =
              Real.rpow ((1 : ℝ) / (Delta : ℝ)) (w.finalDeltaExponent * c)
          exact (Real.rpow_mul (div_nonneg zero_le_one (by positivity))
            w.finalDeltaExponent c).symm
        _ ≤ max termL (max termField (max termK termDelta)) := hfinalMax_Delta
    have hpoweredMax :
        Real.rpow rmMax c ≤ max termL (max termField (max termK termDelta)) := by
      have hA_nonneg : 0 ≤ A := by
        dsimp [A]
        exact Real.rpow_nonneg (div_nonneg (by positivity) (le_of_lt hfield)) _
      have hB_nonneg : 0 ≤ B := by
        dsimp [B]
        exact Real.rpow_nonneg (div_nonneg (by positivity) (le_of_lt hfield)) _
      have hK_nonneg : 0 ≤ Kterm := by
        dsimp [Kterm]
        exact mul_nonneg
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
          (Real.rpow_nonneg (div_nonneg zero_le_one (by positivity)) _)
      have hD_nonneg : 0 ≤ Dterm := by
        dsimp [Dterm]
        exact mul_nonneg
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
          (Real.rpow_nonneg (div_nonneg (by positivity) (le_of_lt hfield)) _)
      have hE_nonneg : 0 ≤ Eterm := by
        dsimp [Eterm]
        exact Real.rpow_nonneg (div_nonneg zero_le_one (by positivity)) _
      calc
        Real.rpow rmMax c =
            max (Real.rpow A c)
              (max (Real.rpow B c)
                (max (Real.rpow Kterm c)
                  (max (Real.rpow Dterm c) (Real.rpow Eterm c)))) := by
          dsimp [rmMax]
          rw [Real.rpow_max hA_nonneg (by positivity) hc_nonneg]
          rw [Real.rpow_max hB_nonneg (by positivity) hc_nonneg]
          rw [Real.rpow_max hK_nonneg (by positivity) hc_nonneg]
          rw [Real.rpow_max hD_nonneg hE_nonneg hc_nonneg]
        _ ≤ max termL (max termField (max termK termDelta)) := by
          apply max_le
          · exact hA_final
          · apply max_le
            · exact hB_final
            · apply max_le
              · exact hK_final
              · apply max_le
                · exact hD_final
                · exact hE_final
    have hw : deltaMin ≤ w.constant * rmMax := by
      simpa [A, B, Kterm, Dterm, Eterm, rmMax] using w.bound
    have hrmMax_nonneg : 0 ≤ rmMax := by
      dsimp [rmMax]
      have hA_nonneg : 0 ≤ A := by
        dsimp [A]
        exact Real.rpow_nonneg (div_nonneg (by positivity) (le_of_lt hfield)) _
      exact hA_nonneg.trans (le_max_left _ _)
    have hscaled :
        scale * deltaMin ≤ scale * (w.constant * rmMax) :=
      mul_le_mul_of_nonneg_left hw (le_of_lt hscale)
    have hpowle :
        Real.rpow (scale * deltaMin) c ≤
          Real.rpow (scale * (w.constant * rmMax)) c :=
      Real.rpow_le_rpow (mul_nonneg (le_of_lt hscale) hdelta) hscaled hc_nonneg
    have hsplit :
        Real.rpow (scale * (w.constant * rmMax)) c =
          Real.rpow (scale * w.constant) c * Real.rpow rmMax c := by
      rw [show scale * (w.constant * rmMax) = (scale * w.constant) * rmMax by ring]
      exact Real.mul_rpow (le_of_lt (mul_pos hscale w.constant_pos)) hrmMax_nonneg
    calc
      Real.rpow (scale * deltaMin) c
          ≤ Real.rpow (scale * (w.constant * rmMax)) c := hpowle
      _ = Real.rpow (scale * w.constant) c * Real.rpow rmMax c := hsplit
      _ ≤ Real.rpow (scale * w.constant) c *
            max termL (max termField (max termK termDelta)) :=
          mul_le_mul_of_nonneg_left hpoweredMax
            (le_of_lt (Real.rpow_pos_of_pos (mul_pos hscale w.constant_pos) c))
      _ =
          Real.rpow (scale * w.constant) c *
            max
              (Real.rpow ((1 : ℝ) / (subfieldL : ℝ)) (1 : ℝ))
              (max
                (Real.rpow (dimension : ℝ) (w.dimensionExponentF * c) *
                  Real.rpow
                    (((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ))
                    ((min w.fieldExponent (min w.deltaExponent w.degreeExponent)) * c))
                (max
                  (Real.rpow (dimension : ℝ) (w.dimensionExponentK * c) *
                    Real.rpow ((1 : ℝ) / (subfieldK : ℝ)) (w.subfieldExponent * c))
                  (Real.rpow ((1 : ℝ) / (Delta : ℝ)) (w.finalDeltaExponent * c)))) := by
          simp [termL, termField, termK, termDelta, X, p]

/--
The final RM-RR bound of Lemma 9.3 gives the final Lemma 9.5 bound for `(A · δ)^c`: if `δ` has a
`FinalRMRRDeltaBoundWitness`, `0 ≤ δ`, `A · δ < 1`, `0 < A`, `0 < c`, `|F| > 0`, `k ≥ 1`, `Δ > 0`
and `m ≥ 1`, then `(A · δ)^c` has a `FinalRMHadDeltaBoundWitness`.

This is the paper's two-case absorption.  If `d k Δ/|F| ≤ 1`, it is
`finalRMHadDeltaBound_of_finalRMRR_scaledRpow_of_finalFieldRatio_le_one`.  Otherwise
`(A · δ)^c ≤ 1` and `finalRMHadDeltaBound_of_le_one_of_finalFieldRatio_ge_one` applies.
-/
def finalRMHadDeltaBound_of_finalRMRR_scaledRpow
    {deltaMin scale c : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w : FinalRMRRDeltaBoundWitness deltaMin decodingDegree tupleArity fieldCard
      subfieldK dimension Delta)
    (hdelta : 0 ≤ deltaMin) (hsmall : scale * deltaMin < 1)
    (hscale : 0 < scale) (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) (hDelta : 0 < Delta)
    (hdimension : 1 ≤ dimension) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (scale * deltaMin) c)
      subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension := by
  by_cases hratio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1
  · exact
      finalRMHadDeltaBound_of_finalRMRR_scaledRpow_of_finalFieldRatio_le_one
        w hdelta hscale hc hfield htuple hDelta hdimension hratio
  · have hratio_ge :
        1 ≤ ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) :=
      le_of_lt (lt_of_not_ge hratio)
    have hbase_nonneg : 0 ≤ scale * deltaMin :=
      mul_nonneg (le_of_lt hscale) hdelta
    have hpowered_le_one : Real.rpow (scale * deltaMin) c ≤ 1 :=
      le_of_lt (Real.rpow_lt_one hbase_nonneg hsmall hc)
    exact
      finalRMHadDeltaBound_of_le_one_of_finalFieldRatio_ge_one
        hpowered_le_one hratio_ge

/-- When `d k Δ/|F| ≤ 1`, `finalRMHadDeltaBound_of_finalRMRR_scaledRpow` equals
`finalRMHadDeltaBound_of_finalRMRR_scaledRpow_of_finalFieldRatio_le_one`, so its exponents can be
read off by `rfl`. -/
theorem finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    {deltaMin scale c : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w : FinalRMRRDeltaBoundWitness deltaMin decodingDegree tupleArity fieldCard
      subfieldK dimension Delta)
    (hdelta : 0 ≤ deltaMin) (hsmall : scale * deltaMin < 1)
    (hscale : 0 < scale) (hc : 0 < c)
    (hfield : 0 < (fieldCard : ℝ)) (htuple : 1 ≤ tupleArity) (hDelta : 0 < Delta)
    (hdimension : 1 ≤ dimension)
    (hratio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    finalRMHadDeltaBound_of_finalRMRR_scaledRpow (subfieldL := subfieldL) w hdelta hsmall hscale
        hc hfield htuple hDelta hdimension =
      finalRMHadDeltaBound_of_finalRMRR_scaledRpow_of_finalFieldRatio_le_one
        (subfieldL := subfieldL) w hdelta hscale hc hfield htuple hDelta hdimension hratio := by
  unfold finalRMHadDeltaBound_of_finalRMRR_scaledRpow
  rw [dite_eq_left hratio]

/--
If `δ₁` and `δ₂` have final Lemma 9.5 bounds, `|L|, |K|, Δ, m ≥ 1`, `|F| > 0` and
`d k Δ/|F| ≤ 1`, then `max δ₁ δ₂` has one, whose constant is the sum of the two constants.
All four bases of the maximum are at most `1`, so each decay exponent is the minimum of the two
and each dimension exponent the maximum.
-/
def finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    FinalRMHadDeltaBoundWitness (max delta₁ delta₂) subfieldL decodingDegree
      tupleArity Delta fieldCard subfieldK dimension where
  constant := w₁.constant + w₂.constant
  subfieldLExponent := min w₁.subfieldLExponent w₂.subfieldLExponent
  fieldExponent := min w₁.fieldExponent w₂.fieldExponent
  subfieldKExponent := min w₁.subfieldKExponent w₂.subfieldKExponent
  deltaExponent := min w₁.deltaExponent w₂.deltaExponent
  dimensionExponentF := max w₁.dimensionExponentF w₂.dimensionExponentF
  dimensionExponentK := max w₁.dimensionExponentK w₂.dimensionExponentK
  constant_pos := add_pos w₁.constant_pos w₂.constant_pos
  subfieldLExponent_pos := lt_min w₁.subfieldLExponent_pos w₂.subfieldLExponent_pos
  fieldExponent_pos := lt_min w₁.fieldExponent_pos w₂.fieldExponent_pos
  subfieldKExponent_pos := lt_min w₁.subfieldKExponent_pos w₂.subfieldKExponent_pos
  deltaExponent_pos := lt_min w₁.deltaExponent_pos w₂.deltaExponent_pos
  dimensionExponentF_nonneg := w₁.dimensionExponentF_nonneg.trans (le_max_left _ _)
  dimensionExponentK_nonneg := w₁.dimensionExponentK_nonneg.trans (le_max_left _ _)
  bound := by
    let baseL : ℝ := (1 : ℝ) / (subfieldL : ℝ)
    let baseField : ℝ :=
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ)
    let baseK : ℝ := (1 : ℝ) / (subfieldK : ℝ)
    let baseDelta : ℝ := (1 : ℝ) / (Delta : ℝ)
    let L₁ : ℝ := Real.rpow baseL w₁.subfieldLExponent
    let F₁ : ℝ :=
      Real.rpow (dimension : ℝ) w₁.dimensionExponentF *
        Real.rpow baseField w₁.fieldExponent
    let K₁ : ℝ :=
      Real.rpow (dimension : ℝ) w₁.dimensionExponentK *
        Real.rpow baseK w₁.subfieldKExponent
    let D₁ : ℝ := Real.rpow baseDelta w₁.deltaExponent
    let M₁ : ℝ := max L₁ (max F₁ (max K₁ D₁))
    let L₂ : ℝ := Real.rpow baseL w₂.subfieldLExponent
    let F₂ : ℝ :=
      Real.rpow (dimension : ℝ) w₂.dimensionExponentF *
        Real.rpow baseField w₂.fieldExponent
    let K₂ : ℝ :=
      Real.rpow (dimension : ℝ) w₂.dimensionExponentK *
        Real.rpow baseK w₂.subfieldKExponent
    let D₂ : ℝ := Real.rpow baseDelta w₂.deltaExponent
    let M₂ : ℝ := max L₂ (max F₂ (max K₂ D₂))
    let LF : ℝ :=
      Real.rpow baseL (min w₁.subfieldLExponent w₂.subfieldLExponent)
    let FF : ℝ :=
      Real.rpow (dimension : ℝ) (max w₁.dimensionExponentF w₂.dimensionExponentF) *
        Real.rpow baseField (min w₁.fieldExponent w₂.fieldExponent)
    let KF : ℝ :=
      Real.rpow (dimension : ℝ) (max w₁.dimensionExponentK w₂.dimensionExponentK) *
        Real.rpow baseK (min w₁.subfieldKExponent w₂.subfieldKExponent)
    let DF : ℝ :=
      Real.rpow baseDelta (min w₁.deltaExponent w₂.deltaExponent)
    let MF : ℝ := max LF (max FF (max KF DF))
    have hsubfieldL_pos : 0 < (subfieldL : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hsubfieldL
    have hsubfieldK_pos : 0 < (subfieldK : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hsubfieldK
    have hDelta_pos : 0 < (Delta : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hDelta
    have hdim_one : (1 : ℝ) ≤ (dimension : ℝ) := by
      exact_mod_cast hdimension
    have hbaseL_pos : 0 < baseL := by
      dsimp [baseL]
      exact div_pos zero_lt_one hsubfieldL_pos
    have hbaseL_nonneg : 0 ≤ baseL := le_of_lt hbaseL_pos
    have hbaseL_le_one : baseL ≤ 1 := by
      dsimp [baseL]
      rw [div_le_iff₀ hsubfieldL_pos]
      norm_num
      exact_mod_cast hsubfieldL
    have hbaseField_nonneg : 0 ≤ baseField := by
      dsimp [baseField]
      exact div_nonneg (by positivity) (le_of_lt hfield)
    have hbaseField_le_one : baseField ≤ 1 := by
      simpa [baseField] using hfieldRatio
    have hbaseK_pos : 0 < baseK := by
      dsimp [baseK]
      exact div_pos zero_lt_one hsubfieldK_pos
    have hbaseK_nonneg : 0 ≤ baseK := le_of_lt hbaseK_pos
    have hbaseK_le_one : baseK ≤ 1 := by
      dsimp [baseK]
      rw [div_le_iff₀ hsubfieldK_pos]
      norm_num
      exact_mod_cast hsubfieldK
    have hbaseDelta_pos : 0 < baseDelta := by
      dsimp [baseDelta]
      exact div_pos zero_lt_one hDelta_pos
    have hbaseDelta_nonneg : 0 ≤ baseDelta := le_of_lt hbaseDelta_pos
    have hbaseDelta_le_one : baseDelta ≤ 1 := by
      dsimp [baseDelta]
      rw [div_le_iff₀ hDelta_pos]
      norm_num
      exact_mod_cast hDelta
    have hminL_nonneg :
        0 ≤ min w₁.subfieldLExponent w₂.subfieldLExponent :=
      le_of_lt (lt_min w₁.subfieldLExponent_pos w₂.subfieldLExponent_pos)
    have hminF_nonneg : 0 ≤ min w₁.fieldExponent w₂.fieldExponent :=
      le_of_lt (lt_min w₁.fieldExponent_pos w₂.fieldExponent_pos)
    have hminK_nonneg : 0 ≤ min w₁.subfieldKExponent w₂.subfieldKExponent :=
      le_of_lt (lt_min w₁.subfieldKExponent_pos w₂.subfieldKExponent_pos)
    have hminD_nonneg : 0 ≤ min w₁.deltaExponent w₂.deltaExponent :=
      le_of_lt (lt_min w₁.deltaExponent_pos w₂.deltaExponent_pos)
    have hM₁_le : M₁ ≤ MF := by
      have hL₁_le : L₁ ≤ LF := by
        dsimp [L₁, LF]
        exact Real.rpow_le_rpow_of_exponent_ge' hbaseL_nonneg hbaseL_le_one
          hminL_nonneg (min_le_left _ _)
      have hF₁_le : F₁ ≤ FF := by
        have hdim :
            Real.rpow (dimension : ℝ) w₁.dimensionExponentF ≤
              Real.rpow (dimension : ℝ)
                (max w₁.dimensionExponentF w₂.dimensionExponentF) :=
          Real.rpow_le_rpow_of_exponent_le hdim_one (le_max_left _ _)
        have hpow :
            Real.rpow baseField w₁.fieldExponent ≤
              Real.rpow baseField (min w₁.fieldExponent w₂.fieldExponent) :=
          Real.rpow_le_rpow_of_exponent_ge' hbaseField_nonneg hbaseField_le_one
            hminF_nonneg (min_le_left _ _)
        dsimp [F₁, FF]
        exact mul_le_mul hdim hpow (Real.rpow_nonneg hbaseField_nonneg _)
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
      have hK₁_le : K₁ ≤ KF := by
        have hdim :
            Real.rpow (dimension : ℝ) w₁.dimensionExponentK ≤
              Real.rpow (dimension : ℝ)
                (max w₁.dimensionExponentK w₂.dimensionExponentK) :=
          Real.rpow_le_rpow_of_exponent_le hdim_one (le_max_left _ _)
        have hpow :
            Real.rpow baseK w₁.subfieldKExponent ≤
              Real.rpow baseK (min w₁.subfieldKExponent w₂.subfieldKExponent) :=
          Real.rpow_le_rpow_of_exponent_ge' hbaseK_nonneg hbaseK_le_one
            hminK_nonneg (min_le_left _ _)
        dsimp [K₁, KF]
        exact mul_le_mul hdim hpow (Real.rpow_nonneg hbaseK_nonneg _)
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
      have hD₁_le : D₁ ≤ DF := by
        dsimp [D₁, DF]
        exact Real.rpow_le_rpow_of_exponent_ge' hbaseDelta_nonneg hbaseDelta_le_one
          hminD_nonneg (min_le_left _ _)
      dsimp [M₁, MF]
      exact max_le
        (hL₁_le.trans (le_max_left _ _))
        (max_le
          (hF₁_le.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
          (max_le
            (hK₁_le.trans
              (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
            (hD₁_le.trans
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))))
    have hM₂_le : M₂ ≤ MF := by
      have hL₂_le : L₂ ≤ LF := by
        dsimp [L₂, LF]
        exact Real.rpow_le_rpow_of_exponent_ge' hbaseL_nonneg hbaseL_le_one
          hminL_nonneg (min_le_right _ _)
      have hF₂_le : F₂ ≤ FF := by
        have hdim :
            Real.rpow (dimension : ℝ) w₂.dimensionExponentF ≤
              Real.rpow (dimension : ℝ)
                (max w₁.dimensionExponentF w₂.dimensionExponentF) :=
          Real.rpow_le_rpow_of_exponent_le hdim_one (le_max_right _ _)
        have hpow :
            Real.rpow baseField w₂.fieldExponent ≤
              Real.rpow baseField (min w₁.fieldExponent w₂.fieldExponent) :=
          Real.rpow_le_rpow_of_exponent_ge' hbaseField_nonneg hbaseField_le_one
            hminF_nonneg (min_le_right _ _)
        dsimp [F₂, FF]
        exact mul_le_mul hdim hpow (Real.rpow_nonneg hbaseField_nonneg _)
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
      have hK₂_le : K₂ ≤ KF := by
        have hdim :
            Real.rpow (dimension : ℝ) w₂.dimensionExponentK ≤
              Real.rpow (dimension : ℝ)
                (max w₁.dimensionExponentK w₂.dimensionExponentK) :=
          Real.rpow_le_rpow_of_exponent_le hdim_one (le_max_right _ _)
        have hpow :
            Real.rpow baseK w₂.subfieldKExponent ≤
              Real.rpow baseK (min w₁.subfieldKExponent w₂.subfieldKExponent) :=
          Real.rpow_le_rpow_of_exponent_ge' hbaseK_nonneg hbaseK_le_one
            hminK_nonneg (min_le_right _ _)
        dsimp [K₂, KF]
        exact mul_le_mul hdim hpow (Real.rpow_nonneg hbaseK_nonneg _)
          (Real.rpow_nonneg (by exact_mod_cast Nat.zero_le dimension) _)
      have hD₂_le : D₂ ≤ DF := by
        dsimp [D₂, DF]
        exact Real.rpow_le_rpow_of_exponent_ge' hbaseDelta_nonneg hbaseDelta_le_one
          hminD_nonneg (min_le_right _ _)
      dsimp [M₂, MF]
      exact max_le
        (hL₂_le.trans (le_max_left _ _))
        (max_le
          (hF₂_le.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
          (max_le
            (hK₂_le.trans
              (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
            (hD₂_le.trans
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))))
    have hMF_nonneg : 0 ≤ MF := by
      dsimp [MF, LF]
      exact (Real.rpow_nonneg hbaseL_nonneg _).trans (le_max_left _ _)
    have hw₁ : delta₁ ≤ w₁.constant * M₁ := by
      simpa [baseL, baseField, baseK, baseDelta, L₁, F₁, K₁, D₁, M₁] using w₁.bound
    have hw₂ : delta₂ ≤ w₂.constant * M₂ := by
      simpa [baseL, baseField, baseK, baseDelta, L₂, F₂, K₂, D₂, M₂] using w₂.bound
    have hδ₁ :
        delta₁ ≤ (w₁.constant + w₂.constant) * MF := by
      calc
        delta₁ ≤ w₁.constant * M₁ := hw₁
        _ ≤ w₁.constant * MF :=
          mul_le_mul_of_nonneg_left hM₁_le (le_of_lt w₁.constant_pos)
        _ ≤ (w₁.constant + w₂.constant) * MF :=
          mul_le_mul_of_nonneg_right (by linarith [w₂.constant_pos]) hMF_nonneg
    have hδ₂ :
        delta₂ ≤ (w₁.constant + w₂.constant) * MF := by
      calc
        delta₂ ≤ w₂.constant * M₂ := hw₂
        _ ≤ w₂.constant * MF :=
          mul_le_mul_of_nonneg_left hM₂_le (le_of_lt w₂.constant_pos)
        _ ≤ (w₁.constant + w₂.constant) * MF :=
          mul_le_mul_of_nonneg_right (by linarith [w₁.constant_pos]) hMF_nonneg
    have hmax :
        max delta₁ delta₂ ≤ (w₁.constant + w₂.constant) * MF :=
      max_le hδ₁ hδ₂
    simpa [baseL, baseField, baseK, baseDelta, LF, FF, KF, DF, MF] using hmax

/-! ### Exponents of the combined bound

The exponents of `finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ …` are the minimum of
the two decay exponents and the maximum of the two dimension exponents; each lemma below holds by
`rfl`. -/

@[simp] theorem finalRMHadDeltaBound_max_subfieldLExponent_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).subfieldLExponent =
      min w₁.subfieldLExponent w₂.subfieldLExponent := rfl

@[simp] theorem finalRMHadDeltaBound_max_fieldExponent_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).fieldExponent =
      min w₁.fieldExponent w₂.fieldExponent := rfl

@[simp] theorem finalRMHadDeltaBound_max_subfieldKExponent_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).subfieldKExponent =
      min w₁.subfieldKExponent w₂.subfieldKExponent := rfl

@[simp] theorem finalRMHadDeltaBound_max_deltaExponent_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).deltaExponent =
      min w₁.deltaExponent w₂.deltaExponent := rfl

@[simp] theorem finalRMHadDeltaBound_max_dimensionExponentF_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).dimensionExponentF =
      max w₁.dimensionExponentF w₂.dimensionExponentF := rfl

@[simp] theorem finalRMHadDeltaBound_max_dimensionExponentK_eq
    {delta₁ delta₂ : ℝ}
    {subfieldL decodingDegree tupleArity Delta fieldCard subfieldK dimension : ℕ}
    (w₁ : FinalRMHadDeltaBoundWitness delta₁ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (w₂ : FinalRMHadDeltaBoundWitness delta₂ subfieldL decodingDegree tupleArity
      Delta fieldCard subfieldK dimension)
    (hsubfieldL : 1 ≤ subfieldL) (hsubfieldK : 1 ≤ subfieldK) (hDelta : 1 ≤ Delta)
    (hdimension : 1 ≤ dimension) (hfield : 0 < (fieldCard : ℝ))
    (hfieldRatio :
      ((decodingDegree * tupleArity * Delta : ℕ) : ℝ) / (fieldCard : ℝ) ≤ 1) :
    (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one w₁ w₂ hsubfieldL hsubfieldK
      hDelta hdimension hfield hfieldRatio).dimensionExponentK =
      max w₁.dimensionExponentK w₂.dimensionExponentK := rfl

end

end
end PCP.MRTwoQuery
