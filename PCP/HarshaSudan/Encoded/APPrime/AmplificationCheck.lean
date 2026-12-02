import PCP.HarshaSudan.Encoded.APPrime.AmplificationResidual
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import UniqueGames.DKKMS.WirePair

/-!
# Checking every amplification residual

`amplificationCheckProgram` runs `queryAmplificationResidualProgram` over all nonzero rule
indices. The theorem `amplificationCheckProgram_reflect` shows that it accepts exactly when
every nonzero-index `AP′` amplification residual vanishes.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS

/-- The residual test of amplification row `index` (a unary number): it reads coordinate `index`
of the point as the base and runs `queryAmplificationResidualProgram`. The control word is
`wirePair (wirePair lower (wirePair unaryN unaryH)) (wirePair point answers)`. -/
def amplificationRowFlag (control index : List Bool) : List Bool :=
  let params := wirePairPrefix control
  let lower := wirePairPrefix params
  let sizes := wirePairSuffix params
  let point := wirePairPrefix (wirePairSuffix control)
  let answers := wirePairSuffix (wirePairSuffix control)
  let base := tapeFieldSlotProgram (wirePair (List.replicate lower.length false)
    (wirePair index point))
  queryAmplificationResidualProgram
    (wirePair (wirePair lower (wirePair (wirePairPrefix sizes) (wirePair (wirePairSuffix sizes) index)))
      (wirePair base answers))

open UniqueGames.DKKMS in
/-- Check every residual up to the count in the packet's unary suffix. -/
def amplificationCheckProgram (z : List Bool) : List Bool :=
  [((List.range (wirePairSuffix z).length).all fun i =>
    (amplificationRowFlag (wirePairPrefix z) (List.replicate i false)).headD false)]

attribute [local irreducible] tapeFieldSlotProgram queryAmplificationResidualProgram

/-- The conjunction of the row flags for the indices `0, …, t - 1`: the value of the check fold
after `t` steps. -/
def amplificationCheckPrefix (control : List Bool) : ℕ → List Bool
  | 0 => [true]
  | t + 1 => [(amplificationCheckPrefix control t).headD false &&
      (amplificationRowFlag control (List.replicate t false)).headD false]

theorem amplificationCheckPrefix_flag (control : List Bool) (t : ℕ) :
    amplificationCheckPrefix control t = [true] ∨
      amplificationCheckPrefix control t = [false] := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    simp only [amplificationCheckPrefix, List.cons.injEq, and_true]
    exact (by decide : ∀ b : Bool, b = true ∨ b = false) _

theorem amplificationRowFlag_flag (control index : List Bool) :
    amplificationRowFlag control index = [true] ∨
      amplificationRowFlag control index = [false] := by
  simp only [amplificationRowFlag, queryAmplificationResidualProgram, List.cons.injEq, and_true]
  exact (by decide : ∀ b : Bool, b = true ∨ b = false) _

open UniqueGames.DKKMS in
theorem amplificationCheckProgram_eq (control : List Bool) (t : ℕ) :
    amplificationCheckProgram (wirePair control (List.replicate t false)) =
      amplificationCheckPrefix control t := by
  simp only [amplificationCheckProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.all_append, amplificationCheckPrefix, ← ih]
    simp

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierPointAmplificationRow_eq_legacy (lower point answers : List Bool)
    (dim count j : ℕ) :
    [frontierPointAmplificationRow lower answers point dim count j] =
      amplificationRowFlag
        (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
          (wirePair point answers)) (List.replicate j false) := by
  let control := wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
    (wirePair point answers)
  have hv : frontierPointAmplificationRow lower answers point dim count j = true ↔
      amplificationRowFlag control (List.replicate j false) = [true] := by
    have had (a b : List Bool) :
        AdjoinRoot.mk (modulus lower) (decode (polyAdd a b)) =
          AdjoinRoot.mk (modulus lower) (decode a) + AdjoinRoot.mk (modulus lower) (decode b) := by
      rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
        frontierPolyOfBits_eq_decode, map_add]
    dsimp only [frontierPointAmplificationRow]
    rw [frontierQuotientZero_reflect, had]
    simp only [control, amplificationRowFlag, queryAmplificationResidualProgram,
      queryAmplificationNextProgram, queryAmplificationProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.cons.injEq, and_true]
    rw [frontierQuotientZero_reflect, had]
    simp only [frontierFieldSlot, gridAnswerSliceProgram, tapeFieldSlotProgram_eq_wire,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, Nat.mul_comm lower.length j,
      Nat.mul_comm lower.length (j + 2)]
  rcases amplificationRowFlag_flag control (List.replicate j false) with h | h
  · rw [show amplificationRowFlag _ _ = [true] from h, hv.mpr h]
  · have hn : frontierPointAmplificationRow lower answers point dim count j = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have he := hv.mp ht
      rw [h] at he
      cases he
    rw [hn]
    exact h.symm

theorem frontierAmplificationRow_eq_legacy (lower point answers : List Bool)
    (dim count rank j : ℕ)
    (hbase : (Cslib.BitString.lowBits lower.length (rank >>> (lower.length * j))).reverse =
      frontierFieldSlot lower.length point j) :
    [frontierAmplificationRow lower answers dim count rank j] =
      amplificationRowFlag
        (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
          (wirePair point answers)) (List.replicate j false) := by
  have he : frontierAmplificationRow lower answers dim count rank j =
      frontierPointAmplificationRow lower answers point dim count j := by
    simp only [frontierAmplificationRow, frontierPointAmplificationRow, hbase]
  rw [he, frontierPointAmplificationRow_eq_legacy]

theorem frontierPointAmplificationCheck_eq_legacy (lower point answers : List Bool)
    (dim count : ℕ) :
    [frontierPointAmplificationCheck lower answers point dim count] =
      amplificationCheckProgram (UniqueGames.DKKMS.wirePair
        (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
          (wirePair point answers)) (List.replicate dim false)) := by
  rw [amplificationCheckProgram_eq]
  have hprefix (n : ℕ) :
      [(List.range n).all (frontierPointAmplificationRow lower answers point dim count)] =
        amplificationCheckPrefix
          (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
            (wirePair point answers)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [amplificationCheckPrefix, ← ih, ← frontierPointAmplificationRow_eq_legacy]
      simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases (List.range n).all (frontierPointAmplificationRow lower answers point dim count) <;>
        cases frontierPointAmplificationRow lower answers point dim count n <;> rfl
  exact hprefix dim

theorem frontierAmplificationCheck_eq_legacy (lower point answers : List Bool)
    (dim count rank : ℕ)
    (hbase : ∀ j < dim, (Cslib.BitString.lowBits lower.length (rank >>> (lower.length * j))).reverse =
      frontierFieldSlot lower.length point j) :
    [frontierAmplificationCheck lower answers dim count rank] =
      amplificationCheckProgram (UniqueGames.DKKMS.wirePair
        (wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
          (wirePair point answers)) (List.replicate dim false)) := by
  let control := wirePair (wirePair lower (wirePair (List.replicate dim false) (List.replicate count false)))
    (wirePair point answers)
  rw [amplificationCheckProgram_eq]
  have hprefix (n : ℕ) (hn : n ≤ dim) :
      [(List.range n).all (frontierAmplificationRow lower answers dim count rank)] =
        amplificationCheckPrefix control n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [amplificationCheckPrefix, ← ih (by omega),
        ← frontierAmplificationRow_eq_legacy lower point answers dim count rank n (hbase n (by omega))]
      simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases (List.range n).all (frontierAmplificationRow lower answers dim count rank) <;>
        cases frontierAmplificationRow lower answers dim count rank n <;> rfl
  exact hprefix dim le_rfl

theorem amplificationRowFlag_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (n h : ℕ) (j : Fin n) (point : RandTape (lower.length * n))
    (answers : RandTape (lower.length * gapPCSQueryCount n h))
    (That rhoLastHat : MvPolynomial (Fin n) (AdjoinRoot (modulus lower)))
    (psiCircuit : PCP.BGHSV05.AlgCircuit (AdjoinRoot (modulus lower)) 7) :
    amplificationRowFlag
      (wirePair (wirePair lower (wirePair (List.replicate n false) (List.replicate h false)))
        (wirePair (List.ofFn point) (List.ofFn answers))) (List.replicate j.val false) =
        [true] ↔
      (apPrimeResidStep n h That psiCircuit rhoLastHat
        (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
          (mipTapeSlots lower.length n point i)))) j.succ).eval
          (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
            (mipTapeSlots lower.length (gapPCSQueryCount n h) answers i)))) = 0 := by
  simp only [amplificationRowFlag, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [show tapeFieldSlotProgram (wirePair (List.replicate lower.length false)
    (wirePair (List.replicate j.val false) (List.ofFn point))) = _ from
      tapeFieldSlotProgram_reflect_wire point j]
  exact queryAmplificationResidualProgram_reflect lower n h j
    (fun i => List.ofFn (mipTapeSlots lower.length n point i)) answers
    That rhoLastHat psiCircuit

theorem amplificationCheckPrefix_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (n h : ℕ) (point : RandTape (lower.length * n))
    (answers : RandTape (lower.length * gapPCSQueryCount n h))
    (That rhoLastHat : MvPolynomial (Fin n) (AdjoinRoot (modulus lower)))
    (psiCircuit : PCP.BGHSV05.AlgCircuit (AdjoinRoot (modulus lower)) 7)
    (t : ℕ) (ht : t ≤ n) :
    amplificationCheckPrefix
      (wirePair (wirePair lower (wirePair (List.replicate n false) (List.replicate h false)))
        (wirePair (List.ofFn point) (List.ofFn answers))) t = [true] ↔
      ∀ j : Fin n, j.val < t →
        (apPrimeResidStep n h That psiCircuit rhoLastHat
          (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
            (mipTapeSlots lower.length n point i)))) j.succ).eval
              (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
                (mipTapeSlots lower.length (gapPCSQueryCount n h) answers i)))) = 0 := by
  let control := wirePair (wirePair lower (wirePair (List.replicate n false) (List.replicate h false)))
    (wirePair (List.ofFn point) (List.ofFn answers))
  induction t with
  | zero => simp [amplificationCheckPrefix]
  | succ t ih =>
    have htn : t < n := by omega
    have hrow := amplificationRowFlag_reflect lower n h ⟨t, htn⟩ point answers
      That rhoLastHat psiCircuit
    have hprefix := ih (by omega)
    have hprefixAnd : amplificationCheckPrefix control (t + 1) = [true] ↔
        amplificationCheckPrefix control t = [true] ∧
          amplificationRowFlag control (List.replicate t false) = [true] := by
      rcases amplificationCheckPrefix_flag control t with hp | hp <;>
        rcases amplificationRowFlag_flag control (List.replicate t false) with hr | hr <;>
        simp [amplificationCheckPrefix, hp, hr]
    change amplificationCheckPrefix control (t + 1) = [true] ↔ _
    rw [hprefixAnd]
    constructor
    · rintro ⟨hp, hr⟩ j hj
      have hprev := hprefix.mp hp
      have hlast := hrow.mp hr
      by_cases hjt : j.val < t
      · exact hprev j hjt
      · have hje : j = ⟨t, htn⟩ := by
          apply Fin.ext
          change j.val = t
          omega
        rw [hje]
        exact hlast
    · intro hall
      constructor
      · apply hprefix.mpr
        intro j hj
        exact hall j (by omega)
      · apply hrow.mpr
        exact hall ⟨t, htn⟩ (by simp)

/-- The amplification check accepts exactly when the `AP'` evolution residual
`apPrimeResidStep … j.succ` vanishes for every `j : Fin n`, at the point and answers decoded from
the tapes. -/
theorem amplificationCheckProgram_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (n h : ℕ) (point : RandTape (lower.length * n))
    (answers : RandTape (lower.length * gapPCSQueryCount n h))
    (That rhoLastHat : MvPolynomial (Fin n) (AdjoinRoot (modulus lower)))
    (psiCircuit : PCP.BGHSV05.AlgCircuit (AdjoinRoot (modulus lower)) 7) :
    amplificationCheckProgram
      (UniqueGames.DKKMS.wirePair (wirePair (wirePair lower (wirePair (List.replicate n false) (List.replicate h false)))
        (wirePair (List.ofFn point) (List.ofFn answers))) (List.replicate n false)) =
        [true] ↔
      ∀ j : Fin n,
        (apPrimeResidStep n h That psiCircuit rhoLastHat
          (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
            (mipTapeSlots lower.length n point i)))) j.succ).eval
              (fun i => AdjoinRoot.mk (modulus lower) (decode (List.ofFn
                (mipTapeSlots lower.length (gapPCSQueryCount n h) answers i)))) = 0 := by
  rw [amplificationCheckProgram_eq,
    amplificationCheckPrefix_reflect lower n h point answers That rhoLastHat
      psiCircuit n (le_refl n)]
  simp

end BinaryPolynomial
end
end PCP.HarshaSudan
