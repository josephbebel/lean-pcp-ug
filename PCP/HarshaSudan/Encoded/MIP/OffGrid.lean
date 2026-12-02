import PCP.HarshaSudan.Encoded.MIP.CanonicalGrid
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import UniqueGames.DKKMS.WirePairReader

/-!
# The off-grid test on coefficient-encoded MIP randomness

`offGridProgram` decides, on a Boolean random tape, whether every coordinate `z_j` of the sampled
point lies outside the canonical grid of the first `N` field elements in coefficient-rank order.
`offGridProgram_reflect` identifies it with the predicate `FullMIPRand.OffGrid`
of the MIP verifier of §3.4 of Harsha–Sudan, *Small PCPs with low query complexity*.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- The test of one coordinate: `[true]` iff the field word in tape slot `3m + 2 + |index|` has
coefficient rank at least `N`, i.e. lies outside the canonical grid. `control` contains `lower`,
`m`, the unary grid size `N` and the full Boolean tape. -/
def offGridCoordinateFlag (control index : List Bool) : List Bool :=
  let lower := wirePairPrefix control
  let rest := wirePairSuffix control
  let m := (wirePairPrefix rest).length
  let N := wirePairPrefix (wirePairSuffix rest)
  let tape := wirePairSuffix (wirePairSuffix rest)
  let word := frontierFieldSlot lower.length tape (3 * m + 2 + index.length)
  [!(canonicalGridRankFlag (wirePair lower (wirePair N word))).headD false]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem offGridCoordinateFlag_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      (offGridCoordinateFlag p.1 (List.replicate p.2 false)).headD false)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBool := by
  have control := fst encBits encUnary
  have index := snd encBits encUnary
  have readPrefix := wirePairPrefix_computableInPolyTime
  have readSuffix := wirePairSuffix_computableInPolyTime
  have lower := readPrefix.comp control
  have rest := readSuffix.comp control
  have m := length_bits.comp (readPrefix.comp rest)
  have grid := readPrefix.comp (readSuffix.comp rest)
  have tape := readSuffix.comp (readSuffix.comp rest)
  have slot := unary_add' (unary_add' (unary_mul' (const 3) m) (const 2)) index
  have word := frontierFieldSlot_computableInPolyTime.comp ((length_bits.comp lower).prod
    (tape.prod slot))
  have pack := wirePair_computableInPolyTime
  have rank := canonicalGridRankFlag_computableInPolyTime.comp
    (pack.comp (lower.prod (pack.comp (grid.prod word))))
  exact (bool_not.comp (bitsGetDWithInput rank (const 0) false)).of_enc_eq fun p => by
    simp [offGridCoordinateFlag, canonicalGridRankFlag, Function.comp_def]

theorem offGridCoordinateFlag_pair (lower m N tape index : List Bool) :
    offGridCoordinateFlag (wirePair lower (wirePair m (wirePair N tape))) index =
      [!(canonicalGridRankFlag (wirePair lower (wirePair N
        (frontierFieldSlot lower.length tape (3 * m.length + 2 + index.length))))).headD false] := by
  simp only [offGridCoordinateFlag, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

/-- The conjunction of the coordinate tests for all `r` coordinates `z_j`. The input is
`wirePair (wirePair lower (wirePair m (wirePair (unary N) tape))) (unary r)`. -/
def offGridProgram (input : List Bool) : List Bool :=
  if input.isEmpty then [] else
    [((List.range (wirePairSuffix input).length).all fun i =>
      (offGridCoordinateFlag (wirePairPrefix input) (List.replicate i false)).headD false)]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem offGridProgram_computableInPolyTime :
    ComputableInPolyTime offGridProgram encBits encBits := by
  have count := length_bits.comp wirePairSuffix_computableInPolyTime
  have check := offGridCoordinateFlag_computableInPolyTime.comp
    ((wirePairPrefix_computableInPolyTime.comp (fst encBits encUnary)).prod
      (snd encBits encUnary))
  have scan := allWithInput
    (test := fun input i => (offGridCoordinateFlag (wirePairPrefix input)
      (List.replicate i false)).headD false)
    (range.comp count) (by simpa only [Function.comp_def] using check)
  have flags := ComputableInPolyTime.ite scan (const (encOut := encBits) [true])
    (const [false])
  apply (ComputableInPolyTime.ite bitsIsEmpty (const []) flags).of_enc_eq
  intro input
  simp only [offGridProgram, Function.comp_def]
  split <;> try rfl
  split <;> rename_i h
  · rw [h]
  · rw [Bool.eq_false_of_not_eq_true h]

theorem offGridCoordinateFlag_reflect
    (lower : List Bool) (m r N : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r))) (i : Fin r)
    {F : Type*} [DecidableEq F]
    (fieldBits : (Fin lower.length → Bool) ≃ F)
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length) :
    offGridCoordinateFlag
      (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate N false) (List.ofFn R))))
      (List.replicate i.val false) = [true] ↔
      fieldBits (mipTapeSlots lower.length (3 * m + 2 + r) R
        ⟨3 * m + 2 + i.val, by omega⟩) ∉ canonicalGrid fieldBits hcap := by
  simp only [offGridCoordinateFlag_pair, List.length_replicate]
  rw [frontierFieldSlot_reflect R ⟨3 * m + 2 + i.val, by omega⟩]
  let word := List.ofFn (mipTapeSlots lower.length (3 * m + 2 + r) R
    ⟨3 * m + 2 + i.val, by omega⟩)
  have hlen : word.length = lower.length := by simp [word]
  have hgrid := mem_canonicalGrid_coeff_iff fieldBits hcap
    (mipTapeSlots lower.length (3 * m + 2 + r) R
      ⟨3 * m + 2 + i.val, by omega⟩)
  rw [hgrid]
  change [!(canonicalGridRankFlag
    (wirePair lower (wirePair (List.replicate N false) word))).headD false] = [true] ↔
      ¬ Cslib.BitString.binaryValue word < N
  have hcompare : canonicalGridRankFlag (wirePair lower (wirePair (List.replicate N false) word)) =
      [decide (Cslib.BitString.binaryValue word < N)] := by
    have hbound : (List.replicate N false).length < 2 ^ lower.length := by
      simpa using hstrict
    simpa only [List.length_replicate] using
      canonicalGridRankFlag_wirePair lower (List.replicate N false) word hlen hbound
  rw [hcompare]
  simp

/-- The conjunction of the first `n` coordinate flags. -/
def offGridFoldFlags (control : List Bool) : ℕ → List Bool
  | 0 => [true]
  | n + 1 => [(offGridFoldFlags control n).headD false &&
      (offGridCoordinateFlag control (List.replicate n false)).headD false]

theorem offGridFoldFlags_flag (control : List Bool) (n : ℕ) :
    offGridFoldFlags control n = [true] ∨
      offGridFoldFlags control n = [false] := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    simp only [offGridFoldFlags, List.cons.injEq, and_true]
    exact (by decide : ∀ b : Bool, b = true ∨ b = false) _

theorem offGridCoordinateFlag_flag (control index : List Bool) :
    offGridCoordinateFlag control index = [true] ∨
      offGridCoordinateFlag control index = [false] := by
  simp only [offGridCoordinateFlag, List.cons.injEq, and_true]
  exact (by decide : ∀ b : Bool, b = true ∨ b = false) _

theorem offGridFoldFlags_length (control : List Bool) (n : ℕ) :
    (offGridFoldFlags control n).length = 1 := by
  rcases offGridFoldFlags_flag control n with h | h <;> simp [h]

theorem offGridProgram_eq (control : List Bool) (r : ℕ) :
    offGridProgram (wirePair control (List.replicate r false)) =
      offGridFoldFlags control r := by
  have hnonempty : (wirePair control (List.replicate r false)).isEmpty = false := by
    cases h : wirePair control (List.replicate r false) with
    | nil =>
      have hlen := congrArg List.length h
      simp [wirePair_length] at hlen
    | cons => rfl
  simp only [offGridProgram, hnonempty, Bool.false_eq_true, ite_false,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  clear hnonempty
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.all_append, offGridFoldFlags, ← ih]
    simp [List.all_cons]

theorem frontierOffGrid_eq_legacy (lower tape : List Bool) (m size r : ℕ)
    (hsize : size < 2 ^ lower.length) (htape : (3 * m + 2 + r) * lower.length ≤ tape.length) :
    [frontierOffGrid lower.length m size r tape] =
      offGridProgram (wirePair
        (wirePair lower (wirePair (List.replicate m false) (wirePair (List.replicate size false) tape)))
        (List.replicate r false)) := by
  let control := wirePair lower (wirePair (List.replicate m false) (wirePair (List.replicate size false) tape))
  let flag := fun j => !(decide (Cslib.BitString.binaryValue
    (frontierFieldSlot lower.length tape (3 * m + 2 + j)) < size))
  have step (j : ℕ) (hj : j < r) :
      offGridCoordinateFlag control (List.replicate j false) = [flag j] := by
    let index := 3 * m + 2 + j
    let word := frontierFieldSlot lower.length tape index
    let N := List.replicate size false
    have hs : (index + 1) * lower.length ≤ tape.length :=
      (Nat.mul_le_mul_right lower.length (by dsimp [index]; omega)).trans htape
    have hw : word.length = lower.length := by
      simp only [word, frontierFieldSlot, List.length_take, List.length_drop, Nat.mul_comm lower.length index]
      rw [min_eq_left]
      rw [Nat.add_mul, one_mul] at hs
      omega
    simp only [control, offGridCoordinateFlag_pair, List.length_replicate]
    change [!(canonicalGridRankFlag (wirePair lower (wirePair N word))).headD false] =
      [!(decide (Cslib.BitString.binaryValue word < size))]
    have hcompare : canonicalGridRankFlag (wirePair lower (wirePair N word)) =
        [decide (Cslib.BitString.binaryValue word < N.length)] :=
      canonicalGridRankFlag_wirePair lower N word hw (by simpa [N] using hsize)
    rw [hcompare]
    simp [N]
  rw [offGridProgram_eq]
  have scan (n : ℕ) (hn : n ≤ r) : [((List.range n).all flag)] = offGridFoldFlags control n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [offGridFoldFlags, ← ih (by omega), step n (by omega)]
      simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      rfl
  exact scan r le_rfl

theorem offGridFoldFlags_reflect
    (lower : List Bool) (m r N : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    {F : Type*} [DecidableEq F]
    (fieldBits : (Fin lower.length → Bool) ≃ F)
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (n : ℕ) (hn : n ≤ r) :
    offGridFoldFlags
      (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate N false) (List.ofFn R)))) n = [true] ↔
      ∀ j : Fin r, j.val < n →
        fieldBits (mipTapeSlots lower.length (3 * m + 2 + r) R
          ⟨3 * m + 2 + j.val, by omega⟩) ∉
            canonicalGrid fieldBits hcap := by
  induction n with
  | zero => simp [offGridFoldFlags]
  | succ n ih =>
    have hnlt : n < r := by omega
    let control := wirePair lower (wirePair (List.replicate m false)
      (wirePair (List.replicate N false) (List.ofFn R)))
    have hstep := offGridCoordinateFlag_reflect lower m r N R ⟨n, hnlt⟩
      fieldBits hcap hstrict
    have hfold : offGridFoldFlags control (n + 1) = [true] ↔
        offGridFoldFlags control n = [true] ∧
          offGridCoordinateFlag control (List.replicate n false) = [true] := by
      rcases offGridFoldFlags_flag control n with hp | hp <;>
        rcases offGridCoordinateFlag_flag control (List.replicate n false) with hc | hc <;>
        simp [offGridFoldFlags, hp, hc]
    change offGridFoldFlags control (n + 1) = [true] ↔ _
    rw [hfold, ih (by omega), hstep]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      by_cases hjn : j.val < n
      · exact hprev j hjn
      · have hjval : j.val = n := by omega
        exact hjval ▸ hlast
    · intro hall
      constructor
      · intro j hj
        exact hall j (by omega)
      · exact hall ⟨n, hnlt⟩ (by simp)

/-- `offGridProgram` accepts exactly when the sampled point is off the canonical grid, i.e.
`FullMIPRand.OffGrid` holds for the canonical grid of size `N`. -/
theorem offGridProgram_reflect
    (lower : List Bool) (m r N : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    {F : Type*} [Field F] [DecidableEq F]
    (fieldBits : (Fin lower.length → Bool) ≃ F)
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length) :
    offGridProgram
      (wirePair (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate N false) (List.ofFn R))))
        (List.replicate r false)) = [true] ↔
      (fullMIPCoordinateEquiv F m r
        (fun j => fieldBits
          (mipTapeSlots lower.length (3 * m + 2 + r) R j))).OffGrid
        (canonicalGrid fieldBits hcap) := by
  rw [offGridProgram_eq,
    offGridFoldFlags_reflect lower m r N R fieldBits hcap hstrict r (le_refl r)]
  constructor
  · intro h j
    rw [fullMIPCoordinateEquiv_z]
    exact h j j.isLt
  · intro h j hj
    have hz := h j
    rw [fullMIPCoordinateEquiv_z] at hz
    exact hz

end BinaryPolynomial
end
end PCP.HarshaSudan
