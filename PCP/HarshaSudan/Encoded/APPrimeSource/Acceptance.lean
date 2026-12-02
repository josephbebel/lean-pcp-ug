import PCP.HarshaSudan.Encoded.APPrime.WeightedScan
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierAcceptance
import PCP.HarshaSudan.Encoded.APPrime.AmplificationCheck
import PCP.HarshaSudan.Encoded.APPrime.Terminal
import PCP.HarshaSudan.Encoded.Psi.Check
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.APPrimeSource.NodeQuery

/-!
# The `GapPCS` constraint check on source-selected fields

`sourceFirstEvolutionProgram` checks the first rule of the `AP′` polynomial evolution: node
answer `1` must equal the `ψ` circuit evaluated at the interpolated value `T̂(x)`
(`apPrimeWeightedScanProgram`), the answers to matrix questions `0`–`4`, and the last coordinate
of the point `x`.  `sourceGapPCSConstraintProgram` combines it with the amplification rules
(`amplificationCheckProgram`) and the terminal rule (`queryTerminalProgram`).  Both programs are
in `FP`; `sourceFirstEvolutionProgram_reflect` and `sourceGapPCSConstraintProgram_eq_true_iff`
describe their acceptance conditions.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The first-rule check at the point of rank `unaryPointRank`: outputs `[true]` iff node answer
`1` equals the lifted `ψ` circuit on the interpolated value, the answers to matrix questions `0`
through `4`, and the last coordinate of the point.  The input is
`wirePair source (wirePair unaryPointRank allAnswers)`; the answer to matrix question `5` is not read. -/
noncomputable def sourceFirstEvolutionProgram (C scale u : ℕ)
    (z : List Bool) (frontier : Bool := false) : List Bool :=
  let source := wirePairPrefix z
  let pointRank := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let rest := wirePairSuffix geometry
  let beta := wirePairPrefix rest
  let inner := wirePairPrefix (wirePairSuffix rest)
  let mm := wirePairSuffix (wirePairSuffix rest)
  let q := orderRulerProgram
    (wirePair outer (sourceOuterCapProgram C scale u source))
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair q pointRank)) (mm ++ [false, false]))
  let tag := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false)
      (wirePair (mm ++ [false]) point))
  let node := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair [false] answers))
  let slot (j : ℕ) := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false)
      (wirePair (mm ++ List.replicate (4 + j) false) answers))
  let that := bif frontier then frontierWeightedScan C scale u source pointRank.length
    else apPrimeWeightedScanProgram C scale u (wirePair source pointRank)
  let values := wirePair that (wirePair (slot 0) (wirePair (slot 1)
    (wirePair (slot 2) (wirePair (slot 3) (wirePair (slot 4) (wirePair tag []))))))
  colorPsiResidualProgram
    (wirePair (wirePair outer (wirePair inner beta)) (wirePair values node))

attribute [local irreducible] graphSourceSearchInput
  selectedPointVectorProgram apPrimeWeightedScanProgram
  colorPsiResidualProgram

/-- `sourceFirstEvolutionProgram` accepts iff node answer `1` equals the seven-input circuit
`colorPsiOuterWordCircuit` evaluated at the interpolated value `T̂(x)`, the five matrix answers,
and the last coordinate of `x`. -/
theorem sourceFirstEvolutionProgram_reflect (C scale u : ℕ)
    (source pointRank answers : List Bool) (frontier : Bool := false) :
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let rest := wirePairSuffix geometry
    let beta := wirePairPrefix rest
    let inner := wirePairPrefix (wirePairSuffix rest)
    let mm := wirePairSuffix (wirePairSuffix rest)
    let q := orderRulerProgram
      (wirePair outer (sourceOuterCapProgram C scale u source))
    let point := selectedPointVectorProgram
      (wirePair (wirePair outer (wirePair q pointRank)) (mm ++ [false, false]))
    let slot (j : ℕ) := tapeFieldSlotProgram
      (wirePair (List.replicate outer.length false)
        (wirePair (mm ++ List.replicate (4 + j) false) answers))
    let node := tapeFieldSlotProgram
      (wirePair (List.replicate outer.length false) (wirePair [false] answers))
    let tag := tapeFieldSlotProgram
      (wirePair (List.replicate outer.length false)
        (wirePair (mm ++ [false]) point))
    let that := bif frontier then frontierWeightedScan C scale u source pointRank.length
      else apPrimeWeightedScanProgram C scale u (wirePair source pointRank)
    let packed := wirePair that (wirePair (slot 0) (wirePair (slot 1)
      (wirePair (slot 2) (wirePair (slot 3) (wirePair (slot 4) (wirePair tag []))))))
    let values : Fin 7 → List Bool := colorEvalValueAt packed
    sourceFirstEvolutionProgram C scale u
      (wirePair source (wirePair pointRank answers)) frontier = [true] ↔
      AdjoinRoot.mk (modulus outer) (decode node) =
        ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval
          (fun i => AdjoinRoot.mk (modulus outer) (decode (values i))) := by
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let rest := wirePairSuffix geometry
  let beta := wirePairPrefix rest
  let inner := wirePairPrefix (wirePairSuffix rest)
  let mm := wirePairSuffix (wirePairSuffix rest)
  let q := orderRulerProgram
    (wirePair outer (sourceOuterCapProgram C scale u source))
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair q pointRank)) (mm ++ [false, false]))
  let slot (j : ℕ) := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false)
      (wirePair (mm ++ List.replicate (4 + j) false) answers))
  let node := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair [false] answers))
  let tag := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false)
      (wirePair (mm ++ [false]) point))
  let that := bif frontier then frontierWeightedScan C scale u source pointRank.length
    else apPrimeWeightedScanProgram C scale u (wirePair source pointRank)
  let packed := wirePair that (wirePair (slot 0) (wirePair (slot 1)
    (wirePair (slot 2) (wirePair (slot 3) (wirePair (slot 4) (wirePair tag []))))))
  let values : Fin 7 → List Bool := colorEvalValueAt packed
  have hvalues : colorEvalValues values = packed := by
    simp [values, packed, colorEvalValues, colorEvalValueAt]
  dsimp only
  simp only [sourceFirstEvolutionProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  change colorPsiResidualProgram
    (wirePair (wirePair outer (wirePair inner beta))
      (wirePair packed node)) =
      [true] ↔ _
  rw [← hvalues]
  exact colorPsiResidualProgram_reflect inner outer beta node values

/-- The full `GapPCS` constraint check at the point of rank `unaryPointRank`: the conjunction of
the first rule, every amplification rule, and the terminal rule.  The input is
`wirePair source (wirePair unaryPointRank allAnswers)`. -/
noncomputable def sourceGapPCSConstraintProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let pointRank := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  let dim := mm ++ [false, false]
  let cap := sourceOuterCapProgram C scale u source
  let qOuter := orderRulerProgram (wirePair outer cap)
  let qInner := orderRulerProgram (wirePair inner cap)
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair qOuter pointRank)) dim)
  let first := sourceFirstEvolutionProgram C scale u z
  let amplified := amplificationCheckProgram
    (wirePair (wirePair (wirePair outer (wirePair dim qInner)) (wirePair point answers)) dim)
  let terminal := queryTerminalProgram (wirePair outer (wirePair dim answers))
  [(first.headD false && amplified.headD false) && terminal.headD false]

attribute [local irreducible] amplificationCheckProgram queryTerminalProgram

/-- `sourceGapPCSConstraintProgram` accepts iff each of its three checks (first rule,
amplification rules, terminal rule) outputs `true`. -/
theorem sourceGapPCSConstraintProgram_eq_true_iff (C scale u : ℕ)
    (z : List Bool) :
    let source := wirePairPrefix z
    let pointRank := wirePairPrefix (wirePairSuffix z)
    let answers := wirePairSuffix (wirePairSuffix z)
    let graph := graphSourceSearchInput C scale u (wirePair source [])
    let geometry := wirePairPrefix (wirePairPrefix graph)
    let outer := wirePairPrefix geometry
    let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
    let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
    let dim := mm ++ [false, false]
    let cap := sourceOuterCapProgram C scale u source
    let qOuter := orderRulerProgram (wirePair outer cap)
    let qInner := orderRulerProgram (wirePair inner cap)
    let point := selectedPointVectorProgram
      (wirePair (wirePair outer (wirePair qOuter pointRank)) dim)
    sourceGapPCSConstraintProgram C scale u z = [true] ↔
      (sourceFirstEvolutionProgram C scale u z).headD false = true ∧
      (amplificationCheckProgram
        (wirePair (wirePair (wirePair outer (wirePair dim qInner))
          (wirePair point answers)) dim)).headD false = true ∧
      (queryTerminalProgram
        (wirePair outer (wirePair dim answers))).headD false = true := by
  simp only [sourceGapPCSConstraintProgram, List.cons.injEq, Bool.and_eq_true, and_true, and_assoc]

theorem frontierRank_eq_selectedSlot (lower : List Bool) (rank dim : ℕ) (j : Fin dim) :
    (Cslib.BitString.lowBits lower.length (rank >>> (lower.length * j.val))).reverse =
      frontierFieldSlot lower.length
        (selectedPointVectorProgram
          (wirePair (wirePair lower (wirePair (List.replicate (2 ^ lower.length) false) (List.replicate rank true)))
            (List.replicate dim false))) j.val := by
  let q := List.replicate (2 ^ lower.length) false
  let index := List.replicate rank true
  change _ = frontierFieldSlot lower.length (selectedPointVectorProgram
    (wirePair (wirePair lower (wirePair q index)) (List.replicate dim false))) j.val
  erw [selectedPointVectorProgram_block_wire lower q index dim j]
  have hq : 0 < q.length := by simp [q, pow_pos (by decide : 0 < 2)]
  have hc : q.length ≤ 2 ^ lower.length := by simp [q]
  erw [uniformPointDigitProgram_reflect lower q (List.replicate j.val false) index hq hc,
    frontierGridDigit_eq_index]
  simp [q, index, padCoefficientWord]

theorem frontierAmplificationCheck_eq_selected (lower answers : List Bool)
    (dim count rank : ℕ) (cap : List Bool) (hc : 2 ^ lower.length ≤ cap.length) :
    [frontierAmplificationCheck lower answers dim count rank] =
      amplificationCheckProgram (UniqueGames.DKKMS.wirePair
        (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
          (wirePair (selectedPointVectorProgram
            (wirePair (wirePair lower (wirePair (orderRulerProgram (UniqueGames.DKKMS.wirePair lower cap)) (List.replicate rank true)))
              (List.replicate dim false))) answers)) (List.replicate dim false)) := by
  rw [orderRulerProgram_replicate lower cap hc]
  apply frontierAmplificationCheck_eq_legacy
  intro j hj
  exact frontierRank_eq_selectedSlot lower rank dim ⟨j, hj⟩

theorem frontierSourceAmplification_eq_legacy (C scale u : ℕ)
    (source answers : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let fields := frontierSourceModuli C scale u source
    let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
    let cap := sourceOuterCapProgram C scale u source
    let count := min cap.length (2 ^ fields.2.length)
    let geometry := wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))
    let outer := wirePairPrefix geometry
    let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
    let dimWord := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry)) ++ [false, false]
    let point := selectedPointVectorProgram (wirePair
      (wirePair outer (wirePair (orderRulerProgram (UniqueGames.DKKMS.wirePair outer cap)) (List.replicate rank true))) dimWord)
    [frontierAmplificationCheck fields.1 answers dim count rank] =
      amplificationCheckProgram (UniqueGames.DKKMS.wirePair (wirePair
        (wirePair outer (wirePair dimWord (orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap))))
        (wirePair point answers)) dimWord) := by
  let fields := frontierSourceModuli C scale u source
  let cap := sourceOuterCapProgram C scale u source
  have hE : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have ho : 2 ^ fields.1.length ≤ cap.length := by
    simp only [fields, frontierSourceModuli, frontierPrimitiveModulusSearch_length, hE, cap]
    rw [Nat.mul_comm u, pow_mul, sourceOuterCapProgram_length]
    exact Nat.pow_le_pow_left hc u
  have hi : 2 ^ fields.2.length ≤ cap.length := by
    have hd : fields.2.length ≤ fields.1.length := by
      simp only [fields, frontierSourceModuli, frontierPrimitiveModulusSearch_length]
      exact Nat.le_mul_of_pos_left _ hu
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans ho
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
  have hdim (n : ℕ) : List.replicate n false ++ [false, false] =
      List.replicate (n + 2) false := by
    rw [List.replicate_add]
    rfl
  have href := frontierAmplificationCheck_eq_selected fields.1 answers dim
    (2 ^ fields.2.length) rank cap ho
  rw [← orderRulerProgram_replicate fields.2 cap hi] at href
  have hfields := frontierSourceModuli_eq_legacy C scale u source he hu hc
  dsimp only
  rw [min_eq_right hi]
  simp only [fields, cap, dim, hfields, hm] at href
  simpa only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hfields, hm, hdim,
    fields, Prod.fst, Prod.snd] using href

theorem frontierSourceGapPCSConstraint_eq_legacy_of_first (C scale u : ℕ)
    (source answers : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hfirst : [frontierSourceFirstEvolution C scale u source rank answers] =
      sourceFirstEvolutionProgram C scale u (wirePair source (wirePair (List.replicate rank true) answers))) :
    [frontierSourceGapPCSConstraint C scale u source rank answers] =
      sourceGapPCSConstraintProgram C scale u (wirePair source (wirePair (List.replicate rank true) answers)) := by
  have ha := frontierSourceAmplification_eq_legacy C scale u source answers rank he hu hc
  dsimp only at ha
  have hg := (frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc).1
  let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
  have ht := frontierTerminalCheck_eq_program (frontierSourceModuli C scale u source).1 answers
    (List.replicate dim false)
  simp only [List.length_replicate] at ht
  have hdim (n : ℕ) : List.replicate n false ++ [false, false] =
      List.replicate (n + 2) false := by rw [List.replicate_add]; rfl
  simp only [hg, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hdim] at ha
  dsimp only [dim] at ht
  simp only [sourceGapPCSConstraintProgram, frontierSourceGapPCSConstraint, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    ← hfirst, hg, hdim]
  rw [← ha, ← ht]
  rfl

end BinaryPolynomial
end
end PCP.HarshaSudan
