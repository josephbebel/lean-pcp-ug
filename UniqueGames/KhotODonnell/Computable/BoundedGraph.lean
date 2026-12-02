import UniqueGames.KhotODonnell.Computable.Graph
import UniqueGames.KhotODonnell.Computable.Unique
import Hardness.IndependentSetEncoding

namespace UniqueGames.KhotODonnell.RamMiddle

open Turing.MultiTapeTM

/-- The Khot–O'Donnell map with a fixed alphabet cap. It uses `koGraphComputable` below the cap
and the fixed two-vertex graph on larger alphabets. The output-size obstruction for the
unrestricted map is proved in `UniqueGames.KhotODonnell.Computable.OutputSize`.

`K` is a constant of the reduction, alongside `q`, `δ`, `etaq` and `c`. -/
def koGraphBounded (K : ℕ) (Q : DKKMS.MultWeightedGame) (q δ etaq : ℚ) (c : ℕ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (etaq : ℝ)) :
    DKKMS.BundledGraph :=
  if Q.sA ≤ K then koGraphComputable Q q δ etaq c hq0 hq1 heta else Hardness.trivialGraph

theorem koGraphBounded_eq (K : ℕ) (Q : DKKMS.MultWeightedGame) (q δ etaq : ℚ) (c : ℕ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (etaq : ℝ))
    (hK : Q.sA ≤ K) :
    koGraphBounded K Q q δ etaq c hq0 hq1 heta = koGraphComputable Q q δ etaq c hq0 hq1 heta := by
  rw [koGraphBounded, ite_eq_left_of_eq_true _ _ (by simpa using hK)]

/-- The cube size is capped even when the raw input is outside the promise. -/
def boundedCubeCount (K : ℕ) (w : List Bool) : ℕ :=
  2 ^ min K (DKKMS.MultWeightedGame.encodedLeftAlphabetSize w)

open ComputableInPolyTime in
theorem boundedCubeCount_computableInPolyTime (K : ℕ) :
    ComputableInPolyTime (boundedCubeCount K) encBits encUnary := by
  have hsize := unary_min.comp
    ((const K).prod DKKMS.MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime)
  exact binary_to_unary_bounded (binary_two_pow.comp hsize) (const (2 ^ K))
    (fun w => Nat.pow_le_pow_right (by decide) (min_le_left _ _))

/-- The main graph's outer vertex count, before the field blow-up. -/
def boundedMainVertexCount (K copies : ℕ) (w : List Bool) : ℕ :=
  DKKMS.MultWeightedGame.encodedRightVertexCount w * dupAt copies * boundedCubeCount K w

open ComputableInPolyTime in
theorem boundedMainVertexCount_computableInPolyTime (K copies : ℕ) :
    ComputableInPolyTime (boundedMainVertexCount K copies) encBits encUnary :=
  unary_mul' (unary_mul' DKKMS.MultWeightedGame.encodedRightVertexCount_computableInPolyTime
    (const (dupAt copies))) (boundedCubeCount_computableInPolyTime K)

theorem boundedMainVertexCount_encode (K copies c : ℕ) (Q : DKKMS.MultWeightedGame)
    (hK : Q.sA ≤ K) (h : ComputableLeaves.isUniqueGameB Q = true) :
    boundedMainVertexCount K copies Q.encode = nMainC Q c copies h := by
  simp [boundedMainVertexCount, boundedCubeCount, nMainC_card,
    DKKMS.MultWeightedGame.encodedLeftAlphabetSize_encode, min_eq_right hK]

/-- Use the graph writer on inputs whose encoded alphabet satisfies the cap. -/
def koGraphBoundedBits (K : ℕ) (write : List Bool → List Bool) (w : List Bool) : List Bool :=
  if DKKMS.MultWeightedGame.encodedLeftAlphabetFits K w then write w
  else Hardness.BundledGraph.encode Hardness.trivialGraph

theorem koGraphBoundedBits_computableInPolyTime {write : List Bool → List Bool}
    (K : ℕ) (hwrite : ComputableInPolyTime write encBits encBits) :
    ComputableInPolyTime (koGraphBoundedBits K write) encBits encBits :=
  (DKKMS.MultWeightedGame.encodedLeftAlphabetFits_computableInPolyTime K).ite' hwrite
    (ComputableInPolyTime.const _)

theorem koGraphBoundedBits_encode (K : ℕ) (Q : DKKMS.MultWeightedGame)
    (q δ etaq : ℚ) (c : ℕ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (heta : (0 : ℝ) < (etaq : ℝ)) {write : List Bool → List Bool}
    (hwrite : Q.sA ≤ K → write Q.encode =
      Hardness.BundledGraph.encode (koGraphComputable Q q δ etaq c hq0 hq1 heta)) :
    koGraphBoundedBits K write Q.encode =
      Hardness.BundledGraph.encode (koGraphBounded K Q q δ etaq c hq0 hq1 heta) := by
  by_cases hK : Q.sA ≤ K
  · simp [koGraphBoundedBits, koGraphBounded, hK, hwrite hK]
  · simp [koGraphBoundedBits, koGraphBounded, hK]

/-- Dispatch the bounded graph writer, using a fixed graph on degenerate inputs. -/
def koGraphDispatch (K : ℕ) (degenerate : List Bool) (write : List Bool → List Bool) :
    List Bool → List Bool :=
  koGraphBoundedBits K (fun w =>
    if DKKMS.MultWeightedGame.encodedLeftAlphabetSize w != 0 &&
        ComputableLeaves.encodedUniqueGame w then write w
    else degenerate)

open ComputableInPolyTime in
theorem koGraphDispatch_computableInPolyTime (K : ℕ) (degenerate : List Bool)
    {write : List Bool → List Bool} (hwrite : ComputableInPolyTime write encBits encBits) :
    ComputableInPolyTime (koGraphDispatch K degenerate write) encBits encBits := by
  have hzero := unary_beq' DKKMS.MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime
    (const 0)
  exact koGraphBoundedBits_computableInPolyTime K
    ((bool_and' (bool_not.comp hzero) ComputableLeaves.encodedUniqueGame_computableInPolyTime).ite'
      hwrite (const degenerate))

theorem koGraphDispatch_encode (K : ℕ) (Q : DKKMS.MultWeightedGame)
    (q δ etaq : ℚ) (c : ℕ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (heta : (0 : ℝ) < (etaq : ℝ)) {write : List Bool → List Bool}
    (hwrite : Q.sA ≤ K → Q.sA ≠ 0 → ∀ h : ComputableLeaves.isUniqueGameB Q = true,
      write Q.encode =
        Hardness.BundledGraph.encode (koGraphMainC Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta h)) :
    koGraphDispatch K (Hardness.BundledGraph.encode (koGraphDegC etaq ⌈1 / δ⌉₊ heta))
        write Q.encode =
      Hardness.BundledGraph.encode (koGraphBounded K Q q δ etaq c hq0 hq1 heta) := by
  unfold koGraphDispatch
  apply koGraphBoundedBits_encode
  intro hK
  by_cases hs : Q.sA = 0
  · simp [DKKMS.MultWeightedGame.encodedLeftAlphabetSize_encode, koGraphComputable, hs]
  by_cases hu : ComputableLeaves.isUniqueGameB Q = true
  · simp [DKKMS.MultWeightedGame.encodedLeftAlphabetSize_encode, koGraphComputable, hs, hu,
      hwrite hK hs hu]
  · simp [DKKMS.MultWeightedGame.encodedLeftAlphabetSize_encode, koGraphComputable, hs, hu]

end UniqueGames.KhotODonnell.RamMiddle
