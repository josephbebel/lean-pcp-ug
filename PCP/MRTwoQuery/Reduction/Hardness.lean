import PCP.MRTwoQuery.Encoded.Writer
import PCP.MRTwoQuery.Encoded.Circuit
import PCP.EncodedLabelCover.Succinct.Gap
import PCP.HarshaSudan.Encoded.Uniform.FrontierInput

/-! # Frontier promise-NP completeness of succinct projection games at fixed error -/

namespace PCP.MRTwoQuery
open UniqueGames.DKKMS

theorem frontierReaderSuccinctInstance_correct (scale count degree : List Bool → ℕ)
    (R B : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool))
    (code : List Bool → List Bool) (k : ℕ) (source : List Bool)
    (hpos : 0 < readerEdgeCount (2^(R source.length)) (scale source) (count source) k)
    (heval : ∀ input : List Bool, input.length = readerCircuitArity scale degree B source →
      UniqueGames.DKKMS.wirePairPrefix input = source →
      PCP.Succinct.circuitFamilyAccept (code source, input) =
        frontierReaderWireVerdict W scale count degree R k input) :
    let I := frontierReaderSuccinctInstance scale count degree R B W code k source
    let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
    I.IsProjection ∧ (G.CompletelySatisfiable → I.Satisfiable) ∧
      ∀ ε, G.ValueAtMost ε → I.ValueAtMost ε := by
  let I := frontierReaderSuccinctInstance scale count degree R B W code k source
  let G := frontierReaderWordGraph W scale count degree R k source hpos (B source.length)
  have hvalid := frontierReaderSuccinctInstance_valid scale count degree R B W code k source
  have hpacked (tape : Fin (B source.length) → Bool)
      (a : Fin ((degree source+1)^4*readerFieldDegree (scale source)) → Bool)
      (b : Fin (readerFieldDegree (scale source)) → Bool) :
      PCP.Succinct.circuitFamilyAccept (code source,
        wirePair source (wirePair (List.ofFn tape) (wirePair (List.ofFn a) (List.ofFn b)))) = true ↔
        G.project tape a = some b := by
    have hsource : UniqueGames.DKKMS.wirePairPrefix
        (wirePair source (wirePair (List.ofFn tape) (wirePair (List.ofFn a) (List.ofFn b)))) = source := by
      rw [UniqueGames.DKKMS.wirePairPrefix_wirePair]
    rw [heval _ (readerCircuitArity_packed scale degree B source tape a b) hsource,
      frontierReaderWireVerdict_pair]
    exact (frontierReaderWordGraph_satisfies_iff W scale count degree R k source hpos
      (B source.length) (fun _ => a) (fun _ => b) tape).symm
  have hinput (labels : I.Labeling) (tape : Fin (B source.length) → Bool) :
      PCP.Succinct.circuitFamilyAccept (I.circuit,
        I.labelInput hvalid labels (Turing.MultiTapeTM.ofBits (List.ofFn tape))) = true ↔
        G.SatisfiesEdge labels tape := by
    rw [show I.labelInput hvalid labels (Turing.MultiTapeTM.ofBits (List.ofFn tape)) = _ from
      frontierReaderSuccinctInstance_labelInput scale count degree R B W code k source hpos labels tape]
    exact hpacked tape (labels.1 (G.left tape)) (labels.2 (G.right tape))
  refine ⟨?_, ?_, ?_⟩
  · intro i hi a b c hab hac
    let tape := (Cslib.BitString.equivFin (B source.length)).symm ⟨i, hi⟩
    have hindex : Turing.MultiTapeTM.ofBits (List.ofFn tape) = i := by
      rw [Turing.MultiTapeTM.ofBits_ofFn]
      exact congrArg Fin.val ((Cslib.BitString.equivFin _).apply_symm_apply ⟨i, hi⟩)
    have hcoins : List.ofFn tape = PCP.Succinct.tapeBits (B source.length) i := by
      change _ = Cslib.BitString.lowBits (B source.length) i
      rw [← hindex]
      simpa only [List.length_ofFn, Turing.MultiTapeTM.ofBits_eq_lsbValue] using
        (Cslib.BitString.lowBits_lsbValue (List.ofFn tape)).symm
    have hb := (hpacked tape a b).mp (by simpa only [hcoins, frontierReaderSuccinctInstance] using hab)
    have hc := (hpacked tape a c).mp (by simpa only [hcoins, frontierReaderSuccinctInstance] using hac)
    exact Option.some.inj (hb.symm.trans hc)
  · rintro ⟨labels, hall⟩
    refine ⟨hvalid, labels, ?_⟩
    intro i hi
    let tape := (Cslib.BitString.equivFin (B source.length)).symm ⟨i, hi⟩
    have hindex : Turing.MultiTapeTM.ofBits (List.ofFn tape) = i := by
      rw [Turing.MultiTapeTM.ofBits_ofFn]
      exact congrArg Fin.val ((Cslib.BitString.equivFin _).apply_symm_apply ⟨i, hi⟩)
    simpa only [hindex] using (hinput labels tape).mpr (hall tape)
  · intro ε hbound hvalid' labels
    classical
    dsimp only [PCP.Succinct.Instance.Labeling, frontierReaderSuccinctInstance] at labels
    have hevent : Probability.eventProb (fun tape : Fin (B source.length) → Bool =>
        G.SatisfiesEdge labels tape) =
        Probability.eventProb (fun i : Fin (2^(B source.length)) =>
          PCP.Succinct.circuitFamilyAccept (I.circuit, I.labelInput hvalid' labels i.val) = true) := by
      apply Probability.eventProb_equiv (Cslib.BitString.equivFin (B source.length))
      intro tape
      simpa only [Turing.MultiTapeTM.ofBits_ofFn] using (hinput labels tape).symm
    change Probability.eventProb (fun i : Fin (2^(B source.length)) =>
      PCP.Succinct.circuitFamilyAccept (I.circuit, I.labelInput hvalid' labels i.val) = true) ≤ ε
    rw [← hevent, Probability.eventProb_eq_filterCard_div]
    exact hbound labels

open Turing.MultiTapeTM in
/-- The fixed-error succinct reduction from Frontier's 3SAT bit language. -/
theorem frontierThreeSAT_polyTimeReducible_succinctGap (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible encBits encBits
      (Cslib.Complexity.PromiseProblem.ofSet PCP.HarshaSudan.frontierThreeSATLanguage)
      (PCP.Succinct.frontierGapPromise ε hε1) := by
  obtain ⟨count, t, R, W, margin, B, _, hc, _, hR, hW, ht, hB, hfull, _, _, hreader⟩ :=
    exists_uniform_frontier_wordProjectionReader ε hε hε1.le
  let scale := fun source : List Bool => 5+Nat.clog 2 (count source)+16*t+margin
  let degree := fun source =>
    (16*t+1)*(readerGridDimension (scale source) (count source)*(scale source-1))
  obtain ⟨hs, hd, _, _, _, _, hsource⟩ := hreader
  obtain ⟨code, hcode, heval⟩ := exists_frontierReaderWireCircuitCode hs hc hd hR hW ht hB (16*t)
  let target := frontierReaderSuccinctInstance scale count degree R B W code (16*t)
  refine ⟨fun source => (target source).encode,
    frontierReaderSuccinctInstance_encode_computableInPolyTime hs hc hd hR hW ht hB hfull hcode
      (16*t), ?_, ?_⟩
  · intro source hsat
    obtain ⟨hpos, hyes, _⟩ := hsource source
    obtain ⟨hproj, hcomplete, _⟩ := frontierReaderSuccinctInstance_correct
      scale count degree R B W code (16*t) source hpos (fun input hlen _ => heval source input hlen)
    change PCP.Succinct.canonicalize (target source).encode = _ ∧ _
    simp only [PCP.Succinct.canonicalize, PCP.Succinct.decode_encode]
    exact ⟨True.intro, hproj, hcomplete (hyes hsat)⟩
  · intro source hnot
    obtain ⟨hpos, _, hno⟩ := hsource source
    obtain ⟨hproj, _, hsound⟩ := frontierReaderSuccinctInstance_correct
      scale count degree R B W code (16*t) source hpos (fun input hlen _ => heval source input hlen)
    change PCP.Succinct.canonicalize (target source).encode = _ ∧ _
    simp only [PCP.Succinct.canonicalize, PCP.Succinct.decode_encode]
    exact ⟨True.intro, frontierReaderSuccinctInstance_valid scale count degree R B W code
      (16*t) source, hproj, hsound ε (hno hnot)⟩

open Turing.MultiTapeTM Cslib.Complexity.PromiseProblem in
/-- For each fixed positive error below one, the succinct gap promise is NP-hard. -/
theorem frontierSuccinctGap_npHard (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    NPHard encBits (PCP.Succinct.frontierGapPromise ε hε1) :=
  (npHard_ofSet_iff.mpr _root_.PCP.HarshaSudan.frontierThreeSATLanguage_npHard).trans
    (frontierThreeSAT_polyTimeReducible_succinctGap ε hε hε1)

open Turing.MultiTapeTM in
theorem frontierSuccinctGap_npComplete (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    PCP.Succinct.frontierGapPromise ε hε1 ∈ Cslib.Complexity.PromiseNP encBits ∧
      Cslib.Complexity.PromiseProblem.NPHard encBits (PCP.Succinct.frontierGapPromise ε hε1) :=
  ⟨PCP.Succinct.frontierGapPromise_mem_PromiseNP ε hε1, frontierSuccinctGap_npHard ε hε hε1⟩


end PCP.MRTwoQuery
