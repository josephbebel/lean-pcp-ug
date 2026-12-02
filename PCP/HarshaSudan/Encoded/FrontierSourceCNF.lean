import PCP.DHK.FrontierThreeSAT
import PCP.HarshaSudan.AP.FrontierCNFColor

/-! # Layout and color-table semantics for Frontier's encoded 3-SAT source -/

namespace PCP.HarshaSudan

theorem frontierLayoutCNF_eq_threeSATToFrontierCNF (w : List Bool) :
    frontierLayoutCNF w = threeSATToFrontierCNF (PCP.DHK.EncodedThreeSAT.decode w) := by
  unfold frontierLayoutCNF frontierLayoutClauses PCP.DHK.EncodedThreeSAT.decode
  cases hp : frontierCNFParse w with
  | none => rfl
  | some clauses =>
    obtain ⟨_, _, hthree⟩ := frontierCNFParse_token_spec hp
    let vars := ((clauses.map (List.map Prod.snd)).flatten)
    let n := vars.foldl max 0
    have hseed (ns : List ℕ) (s : ℕ) : s ≤ ns.foldl max s := by
      induction ns generalizing s with
      | nil => exact le_rfl
      | cons a ns ih => exact (le_max_left s a).trans (ih _)
    have hmem (ns : List ℕ) (s v : ℕ) (hv : v ∈ ns) : v ≤ ns.foldl max s := by
      induction ns generalizing s with
      | nil => simp at hv
      | cons a ns ih =>
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (le_max_right s v).trans (hseed _ _)
        · exact ih _ hv
    have hvar (c : FrontierCNFClause) (hc : c ∈ clauses) (l : Bool × ℕ) (hl : l ∈ c) :
        l.2 < n + 1 := by
      apply Nat.lt_succ_of_le
      apply hmem vars
      exact List.mem_flatten.mpr
        ⟨c.map Prod.snd, List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
    simp only [Option.elim_some, PCP.DHK.EncodedThreeSAT.parsedFormula,
      threeSATToFrontierCNF, List.map_cons, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hlen := hthree c hc
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, tail⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hlen
    all_goals try omega
    have ht : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    have ha := hvar [a, b, d] hc a (by simp)
    have hb := hvar [a, b, d] hc b (by simp)
    have hd := hvar [a, b, d] hc d (by simp)
    simp [PCP.DHK.EncodedThreeSAT.parsedClause]
    change a.swap = (a.2 % (n + 1), a.1) ∧ b.swap = (b.2 % (n + 1), b.1) ∧
      d.swap = (d.2 % (n + 1), d.1)
    simp [Prod.swap, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd]

open PCP.BenSassonSudan in
theorem frontierEncodedCNF_layoutBound (source : List Bool) :
    cnfLayoutBound (frontierLayoutCNF source) ≤ 40 * frontierTotalSourceSize source := by
  rw [frontierLayoutCNF_eq_threeSATToFrontierCNF, frontierTotalSourceSize_eq_decode]
  exact cnfLayoutBound_threeSATToFrontierCNF_le
    ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩

open PCP.BenSassonSudan in
theorem frontierEncodedCNF_colorTable_iff (source : List Bool) (k : ℕ) [NeZero k]
    (hcapacity : 40 * frontierTotalSourceSize source ≤ 2 ^ k) :
    let hk := (frontierEncodedCNF_layoutBound source).trans hcapacity
    booleanRuleColorProblem.Accepts
      (fun v => ruleTheoremColor (cnfExactDepthRule (frontierLayoutCNF source) k hk)
        ((wrappedVertexEquiv k).symm v).2 ((wrappedVertexEquiv k).symm v).1) ↔
      source ∈ frontierThreeSATLanguage :=
  accepts_frontierCNFRuleTable_iff _ k _

theorem mem_frontierThreeSATLanguage_iff_decode (w : List Bool) :
    w ∈ frontierThreeSATLanguage ↔ Games.ThreeSAT.IsSatisfiable (PCP.DHK.EncodedThreeSAT.decode w) := by
  change (frontierLayoutCNF w).Satisfiable ↔ _
  rw [frontierLayoutCNF_eq_threeSATToFrontierCNF]
  exact satisfiable_threeSATToFrontierCNF _

end PCP.HarshaSudan
