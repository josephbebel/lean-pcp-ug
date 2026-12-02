import PCP.HarshaSudan.Encoded.FrontierCNFParser
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! Encode a Frontier CNF in the source bit format used by the verifier. -/

namespace PCP.HarshaSudan

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encode a literal with its polarity and unary variable index. -/
def frontierSourceLiteralBits (l : Literal ℕ) : List Bool :=
  [l.2, l.2] ++ List.replicate (2 * l.1) true ++ [false, true]

def frontierSourceClauseBits (c : Clause ℕ) : List Bool :=
  c.flatMap frontierSourceLiteralBits ++ [true, false]

def frontierSourceFormulaBits (φ : CNF ℕ) : List Bool :=
  φ.flatMap frontierSourceClauseBits

theorem frontierSourceFormulaBits_computableInPolyTime :
    ComputableInPolyTime frontierSourceFormulaBits (encCNFOver encUnary) encBits := by
  have hv := fst encUnary encBool
  have hs := snd encUnary encBool
  have hsign := ite' (encMid := encBits) hs (const [true, true]) (const [false, false])
  have hlit : ComputableInPolyTime frontierSourceLiteralBits (encPair encUnary encBool) encBits := by
    have hrun := (bitsReplicate true).comp (unary_mul' (const 2) hv)
    have hprefix : ComputableInPolyTime (fun l : Literal ℕ => [l.2, l.2])
        (encPair encUnary encBool) encBits :=
      hsign.of_enc_eq fun l => by cases l.2 <;> rfl
    exact bitsAppend (bitsAppend hprefix hrun) (const [false, true])
  have hclause : ComputableInPolyTime frontierSourceClauseBits (encClause encUnary) encBits :=
    bitsAppend (map hlit).bitsFlatten (const [true, false])
  exact (map hclause).bitsFlatten

/-- Compact variable names before writing unary indices, so large binary names do not
inflate the verifier input. -/
theorem frontierSourceFormulaBits_compact_computableInPolyTime :
    ComputableInPolyTime (fun φ => frontierSourceFormulaBits φ.compact)
      (encCNFOver encNat) encBits :=
  frontierSourceFormulaBits_computableInPolyTime.comp (CNF.isPolyTime_compact encNat)

theorem frontierSourceFormulaBits_tokens (φ : CNF ℕ) :
    frontierSourceFormulaBits φ =
      (frontierClauseListTokens (φ.map (List.map Prod.swap))).flatMap
        (fun t => [t.1, t.2]) := by
  have hrun (n : ℕ) :
      (List.replicate n (true, true)).flatMap (fun t => [t.1, t.2]) =
        List.replicate (2 * n) true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ]
      simp [Nat.add_comm, List.replicate_add]
  have hlit (l : Literal ℕ) : frontierSourceLiteralBits l =
      (frontierSignedLiteralTokens l.swap).flatMap (fun t => [t.1, t.2]) := by
    simp [frontierSourceLiteralBits, frontierSignedLiteralTokens, hrun]
  simp only [frontierSourceFormulaBits, frontierClauseListTokens, List.flatMap_map,
    List.flatMap_assoc, List.flatMap_append]
  congr 1
  funext c
  simp only [frontierSourceClauseBits, List.flatMap_map, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 2
  funext l
  exact hlit l

theorem frontierSourceFormulaBits_parse (φ : CNF ℕ) :
    frontierCNFParse (frontierSourceFormulaBits φ) =
      if ∀ c ∈ φ, c.length = 3 then some (φ.map (List.map Prod.swap)) else none := by
  rw [frontierSourceFormulaBits_tokens, frontierCNFParse_clauseListTokens]
  simp

open Cslib.Complexity in
theorem frontierSourceFormulaBits_mem_iff (φ : CNF ℕ) :
    frontierSourceFormulaBits φ ∈ frontierThreeSATLanguage ↔ φ ∈ ExactThreeSAT := by
  classical
  change (frontierLayoutCNF (frontierSourceFormulaBits φ)).Satisfiable ↔ _
  unfold frontierLayoutCNF frontierLayoutClauses ExactThreeSAT
  rw [frontierSourceFormulaBits_parse]
  by_cases h : ∀ c ∈ φ, c.length = 3
  · simp only [if_pos h, Option.elim_some, List.map_cons, List.map_map, Function.comp_def,
      Prod.swap_swap, List.map_id_fun, List.map_id]
    simp [CNF.Satisfiable, CNF.eval, Clause.eval, Literal.eval, h]
    exact fun _ _ => h
  · simp only [if_neg h, Option.elim_none]
    simp [CNF.Satisfiable, CNF.eval, Clause.eval, Literal.eval, h, Bool.and_comm]

open Cslib.Complexity in
/-- Frontier's exact ThreeSAT reduces to the verifier's source bit language. -/
theorem exactThreeSAT_reduces_frontierThreeSATLanguage :
    PolyTimeReducible encCNF encBits ExactThreeSAT frontierThreeSATLanguage := by
  refine ⟨fun φ => frontierSourceFormulaBits φ.compact,
    frontierSourceFormulaBits_compact_computableInPolyTime, fun φ => ?_⟩
  rw [frontierSourceFormulaBits_mem_iff]
  unfold ExactThreeSAT
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr ?_ (CNF.satisfiable_compact φ).symm
  simp [CNF.compact, CNF.relabel, Clause.relabel]

open Cslib.Complexity in
theorem frontierThreeSATLanguage_npHard : NPHard encBits frontierThreeSATLanguage :=
  ExactThreeSAT_npHard.trans exactThreeSAT_reduces_frontierThreeSATLanguage

open Cslib.Complexity in
theorem threeSAT_reduces_frontierThreeSATLanguage :
    PolyTimeReducible encCNF encBits ThreeSAT frontierThreeSATLanguage :=
  polyTimeReducible_ThreeSAT_ExactThreeSAT.trans exactThreeSAT_reduces_frontierThreeSATLanguage

open Cslib.Complexity in
/-- The source bit language is NP-complete under Frontier's encodings. -/
theorem frontierThreeSATLanguage_npComplete : NPComplete encBits frontierThreeSATLanguage := by
  have hLit : ComputableInPolyTime (id : Literal ℕ → Literal ℕ)
      (encPair encUnary encBool) (encPair encNat encBool) :=
    (unary_to_binary.comp (fst encUnary encBool)).prod (snd encUnary encBool)
  have hCNF : ComputableInPolyTime (id : CNF ℕ → CNF ℕ) (encCNFOver encUnary) encCNF := by
    simpa only [encCNF, List.map_id_fun] using map (map hLit)
  have hred : PolyTimeReducible encBits encCNF frontierThreeSATLanguage SAT :=
    ⟨frontierLayoutCNF, hCNF.comp frontierLayoutCNF_computableInPolyTime, fun _ => Iff.rfl⟩
  exact ⟨hred.mem_NP SAT.mem_NP, frontierThreeSATLanguage_npHard⟩

end PCP.HarshaSudan
