import PCP.BGHSV05.EccStar.FrontierFraming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Equality

/-! The ECC comparison can reuse the request parser to recover the message. -/

namespace PCP.BGHSV05

open UniqueGames.DKKMS Codes.Spielman.VariableLength Turing.MultiTapeTM

/-- The two-word equality pass scans its inputs in lockstep. -/
theorem computableInO_eccCompareBits :
    ComputableInO (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length) := by
  open Internal.NativeCompiler in
  let compiler := wordEqBool encBits
  have hfirst (p : List Bool × List Bool) :
      p.1.length ≤ (encPair encBits encBits p).length := by
    simp [encBits, frame]
    omega
  refine ComputableInO.of_bounds (t := compiler.time) (s := compiler.workspace) ?_ 32 ?_ ?_ ?_
  · let _ := compiler.stateFintype
    exact ⟨compiler.tapeCount, compiler.State, inferInstance, compiler.table.toTM,
      compiler.computesInTimeAndSpace⟩
  · intro p
    have hp := hfirst p
    change 2 * (3 * (encPair encBits encBits p).length + 1) +
      3 * (p.1.length + 2) + 2 + 4 ≤ _
    omega
  · intro p
    have hp := hfirst p
    change 2 * (p.1.length + 2) + 2 * (3 * (p.1.length + 2) + 2 + 3) ≤ _
    omega
  · intro p
    change 1 ≤ _
    omega

theorem bghsv2EccCompareWord_request (code bits : List Bool) :
    bghsv2EccCompareWord (wirePair code bits) =
      match bghsv2DecodeUnary (bghsv2EccRequestWord bits) with
      | none => []
      | some (t, message) =>
          if code = bits.take (2 * t) then bghsv2Frame message ++ bits else [] := by
  unfold bghsv2EccCompareWord
  rw [decodeWirePair?_wirePair]
  simp only [bghsv2EccRequestWord]
  by_cases hdiv : bits.length = 4 * (bits.length / 4)
  · rw [ite_eq_left hdiv, ite_eq_left hdiv]
    let t := bits.length / 4
    let w : Fin (4 * t) → Bool := fun i => bits.getD i.val false
    change bghsv2EccCompareAt t w code =
      match bghsv2DecodeUnary (bghsv2EccRequestAt t w) with
      | none => []
      | some (s, message) =>
          if code = bits.take (2 * s) then bghsv2Frame message ++ bits else []
    have hword : List.ofFn w = bits := ofFn_getD_of_length hdiv
    have hhalf : List.ofFn (bghsv2FirstHalf t w) = bits.take (2 * t) := by
      apply List.ext_getElem
      · simp [List.length_take]
        omega
      · intro i hi hj
        have hib : i < bits.length := by
          simp only [List.length_take] at hj
          omega
        simp [bghsv2FirstHalf, w, List.getD_eq_getElem?_getD, List.getElem_take,
          List.getElem?_eq_getElem hib]
    cases hp : eccStarParse (bghsv2FirstHalf t w) <;>
      simp [bghsv2EccCompareAt, bghsv2EccRequestAt, hp,
        bghsv2DecodeUnary_unaryNat, bghsv2DecodeUnary, hword, hhalf]
  · simp [hdiv, bghsv2DecodeUnary]

/-- The comparison uses the request decoder, a linear prefix read, and a lockstep equality test. -/
theorem computableInO_bghsv2EccCompare :
    ComputableInO (fun p => bghsv2EccCompareWord (wirePair p.1 p.2))
      (encPair encBits encBits) encBits
      (fun p => (encPair encBits encBits p).length)
      (fun p => (encPair encBits encBits p).length) := by
  open ComputableInDegree in
  let wordPair := encPair encBits encBits
  let tagPair := encPair encUnary encBits
  have hcode := fst encBits encBits
  have hbits := snd encBits encBits
  have hr := computableInO_bghsv2EccRequestWord.computableInDegree .self .self le_rfl
  have hd := computableInO_bghsv2DecodeUnary.computableInDegree .self .self le_rfl
  have hparsed := hd.comp (hr.comp hbits)
  have hdata := (optionGetD tagPair (0, [])).comp hparsed
  have htag := (fst encUnary encBits).comp hdata
  have hmsg := (snd encUnary encBits).comp hdata
  have hdouble := unaryAdd (d := 1) (e := 1) htag htag (by decide) (by decide)
  have hprefix := bitsTake.comp (hbits.prod hdouble)
  have heq := (computableInO_eccCompareBits.computableInDegree .self .self le_rfl).comp
    (hcode.prod hprefix)
  have hpresent :=
    (ComputableInO.optionIsSome hparsed.inO_one).computableInDegree .self .self le_rfl
  have haccept := (of_finite (encIn := encPair encBool encBool) (encMid := encBool)
    (fun q : Bool × Bool => q.1 && q.2)).comp (hpresent.prod heq)
  have hframe := (computableInO_bghsv2Frame.computableInDegree .self .self le_rfl).comp hmsg
  have hnil : ComputableInDegree (fun _ => []) wordPair encBits 1 1 :=
    (const []).mono (by decide) (by decide)
  have houtput := bitsAppend (d := 1) (e := 1) hframe hbits (by decide) (by decide)
  refine ((haccept.inO_one.ite houtput.inO_one hnil.inO_one).mono 2
    (fun _ => by simp only [wordPair, ite_self]; omega)
    (fun _ => by simp only [wordPair, ite_self]; omega)).of_enc_eq fun p => ?_
  rw [bghsv2EccCompareWord_request]
  cases hp : bghsv2DecodeUnary (bghsv2EccRequestWord p.2) <;>
    simp [hp, Nat.two_mul]

end PCP.BGHSV05
