import PCP.Verifier.ThreeSAT
import PCP.HarshaSudan.Encoded.FrontierCNFParser

/-! # Decode Frontier's sign-first exact-3-CNF format for the DHK verifier. -/

namespace PCP.DHK
section

namespace EncodedThreeSAT
open Games

/-- A tautological clause on variable `0` keeps the decoded clause list nonempty. -/
def tautology (n : ℕ) : Clause (n + 1) :=
  ⟨⟨0, true⟩, ⟨0, false⟩, ⟨0, true⟩⟩

/-- A fixed unsatisfiable instance: the unit clauses `x₀` and `¬x₀`, each repeated to width
three. -/
def rejection : ThreeSAT where
  numVars := 1
  clauses := [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩,
    ⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩]
  clauses_nonempty := by decide

theorem rejection_not_satisfiable : ¬ ThreeSAT.IsSatisfiable rejection := by
  rintro ⟨a, ha⟩
  change Fin 1 → Bool at a
  have hpos := ha rejection.clauses[0] (List.getElem_mem (by decide))
  have hneg := ha rejection.clauses[1] (List.getElem_mem (by decide))
  change a 0 = true ∨ a 0 = true ∨ a 0 = true at hpos
  change (!a 0) = true ∨ (!a 0) = true ∨ (!a 0) = true at hneg
  cases hv : a 0 <;> simp [hv] at hpos hneg

/-- Build a dependent 3SAT clause from the parser's sign-first literals. -/
def parsedClause (n : ℕ) (c : PCP.HarshaSudan.FrontierCNFClause) : Clause (n + 1) :=
  let convert (l : Bool × ℕ) : Literal (n + 1) :=
    ⟨⟨l.2 % (n + 1), Nat.mod_lt _ (by omega)⟩, l.1⟩
  ⟨convert (c[0]?.getD (true, 0)), convert (c[1]?.getD (true, 0)),
    convert (c[2]?.getD (true, 0))⟩

/-- Construct the source formula with the leading layout tautology. -/
def parsedFormula (clauses : List PCP.HarshaSudan.FrontierCNFClause) : ThreeSAT :=
  let n := ((clauses.map (List.map Prod.snd)).flatten).foldl max 0
  ⟨n + 1, tautology n :: clauses.map (parsedClause n), by simp⟩

/-- Total translation of encoded 3SAT, using the unsatisfiable formula `rejection` for every
malformed word. -/
def decode (bits : List Bool) : ThreeSAT :=
  match PCP.HarshaSudan.frontierCNFParse bits with
  | none => rejection
  | some clauses => parsedFormula clauses

open PCP.HarshaSudan in
/-- The decoded formula has size at most `2 · |bits| + 3`. -/
theorem decode_size_le (bits : List Bool) :
    threeSATSize (decode bits) ≤ 2 * bits.length + 3 := by
  cases hd : frontierCNFParse bits with
  | none =>
      rw [decode, hd]
      change 3 ≤ 2 * bits.length + 3
      omega
  | some clauses =>
      obtain ⟨he, ht, _⟩ := frontierCNFParse_token_spec hd
      have htokens : (frontierClauseListTokens clauses).length ≤ bits.length := by
        have hlen (ts : List (Bool × Bool)) :
            ts.length ≤ (ts.flatMap fun t => [t.1, t.2]).length := by
          induction ts with
          | nil => simp
          | cons t ts ih => simp; omega
        calc
          _ ≤ _ := hlen (frontierClauseListTokens clauses)
          _ = bits.length := by rw [ht, frontierCNFTokens_reassemble bits he]
      have hcount (cs : List FrontierCNFClause) : cs.length ≤
          (frontierClauseListTokens cs).length := by
        induction cs with
        | nil => simp
        | cons c cs ih =>
          simp only [frontierClauseListTokens, List.flatMap_cons, List.length_cons,
            List.length_append, List.length_nil] at ih ⊢
          omega
      have hclause (c : FrontierCNFClause) (seed : ℕ) :
          (c.map Prod.snd).foldl max seed ≤ max seed (c.flatMap frontierSignedLiteralTokens).length := by
        induction c generalizing seed with
        | nil => simp
        | cons l c ih =>
          simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, List.length_append]
          refine (ih (max seed l.2)).trans ?_
          have hl : l.2 ≤ (frontierSignedLiteralTokens l).length := by
            simp [frontierSignedLiteralTokens]
            omega
          omega
      have hmax (cs : List FrontierCNFClause) (seed : ℕ) :
          ((cs.map (List.map Prod.snd)).flatten).foldl max seed ≤
            max seed (frontierClauseListTokens cs).length := by
        induction cs generalizing seed with
        | nil => simp [frontierClauseListTokens]
        | cons c cs ih =>
          simp only [List.map_cons, List.flatten_cons, List.foldl_append,
            frontierClauseListTokens, List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil] at ih ⊢
          exact (ih _).trans (by have hc := hclause c seed; omega)
      have hn := hcount clauses
      have hv := hmax clauses 0
      rw [decode, hd]
      simp at hv
      simp only [parsedFormula, threeSATSize, List.length_cons, List.length_map]
      omega

/-- The decoded formula as a `SizedThreeSAT` instance, indexed by its own size. -/
def sized (bits : List Bool) : SizedThreeSAT (threeSATSize (decode bits)) :=
  ⟨decode bits, rfl⟩

end EncodedThreeSAT

end
end PCP.DHK

namespace PCP.HarshaSudan

theorem frontierTotalSourceSize_eq_decode (w : List Bool) :
    frontierTotalSourceSize w = PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode w) := by
  cases hp : frontierCNFParse w with
  | none =>
    rw [PCP.DHK.EncodedThreeSAT.decode, hp]
    unfold frontierTotalSourceSize frontierCNFSourceSize
    rw [hp]
    rfl
  | some clauses =>
    rw [PCP.DHK.EncodedThreeSAT.decode, hp]
    unfold frontierTotalSourceSize frontierCNFSourceSize
    rw [hp]
    simp only [Option.map_some, Option.getD_some, PCP.DHK.EncodedThreeSAT.parsedFormula,
      frontierSourceSize, PCP.threeSATSize, List.length_cons, List.length_map]
    let n := ((clauses.map (List.map Prod.snd)).flatten).foldl max 0
    change n + clauses.length + 2 = n + 1 + (clauses.length + 1)
    omega

@[simp] theorem sourceSizeRuler_length (z : List Bool) :
    (sourceSizeRuler z).length =
      PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z) := by
  rw [sourceSizeRuler, List.length_replicate, frontierTotalSourceSize_eq_decode]


end PCP.HarshaSudan
