import PCP.HarshaSudan.AP.DeBruijn

/-! The de Bruijn coloring reduction for Frontier CNF. -/

namespace PCP.HarshaSudan

open Games in
/-- Read a typed three-literal formula as a Frontier CNF over natural-numbered variables. -/
def threeSATToFrontierCNF (φ : ThreeSAT) : Cslib.Logic.PL.CNF ℕ :=
  φ.clauses.map fun c =>
    [(c.lit1.var.val, c.lit1.polarity), (c.lit2.var.val, c.lit2.polarity),
      (c.lit3.var.val, c.lit3.polarity)]

open Games Cslib.Logic.PL in
theorem eval_threeSATToFrontierCNF (φ : ThreeSAT) (α : ℕ → Bool) :
    (threeSATToFrontierCNF φ).eval α = true ↔ ThreeSAT.satisfies φ (fun i => α i.val) := by
  have hlit (l : Literal φ.numVars) :
      (α l.var.val == l.polarity) = ThreeSAT.evalLiteral (fun i => α i.val) l := by
    cases h : l.polarity <;> cases ha : α l.var.val <;> simp [ThreeSAT.evalLiteral, h, ha]
  simp [threeSATToFrontierCNF, CNF.eval, Clause.eval, Literal.eval,
    ThreeSAT.satisfies, ThreeSAT.satisfiesClause, hlit]

open Games in
theorem satisfiable_threeSATToFrontierCNF (φ : ThreeSAT) :
    (threeSATToFrontierCNF φ).Satisfiable ↔ ThreeSAT.IsSatisfiable φ := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨fun i => α i.val, (eval_threeSATToFrontierCNF φ α).mp hα⟩
  · rintro ⟨a, ha⟩
    let α (i : ℕ) := if h : i < φ.numVars then a ⟨i, h⟩ else false
    refine ⟨α, (eval_threeSATToFrontierCNF φ α).mpr ?_⟩
    have heq : (fun i : Fin φ.numVars => α i.val) = a := by
      funext i
      simp [α, i.isLt]
    exact heq.symm ▸ ha

open Games Cslib.Logic.PL PCP.BenSassonSudan in
theorem cnfLayoutBound_threeSATToFrontierCNF_le {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    cnfLayoutBound (threeSATToFrontierCNF φ.1) ≤ 40 * n := by
  have hmax : (threeSATToFrontierCNF φ.1).maxVar ≤ φ.1.numVars := by
    unfold CNF.maxVar
    apply Finset.sup_le
    intro i hi
    simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten,
      threeSATToFrontierCNF] at hi
    obtain ⟨lit, ⟨clause, ⟨c, _, rfl⟩, hmem⟩, rfl⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact Nat.le_of_lt (Fin.isLt _)
  have hcount : ((threeSATToFrontierCNF φ.1).map List.length).sum =
      3 * φ.1.clauses.length := by
    simp [threeSATToFrontierCNF, List.map_map, Function.comp_def, List.map_const', Nat.mul_comm]
  have hs := φ.2
  have hn : 1 ≤ φ.1.clauses.length := List.length_pos_of_ne_nil φ.1.clauses_nonempty
  change LayoutLiteral.maxVar (threeSATToFrontierCNF φ.1) ≤ φ.1.numVars at hmax
  have hlength : (threeSATToFrontierCNF φ.1).length = φ.1.clauses.length := List.length_map _
  rw [cnfLayoutBound, hcount, hlength]
  simp only [PCP.threeSATSize] at hs
  omega

open PCP.BenSassonSudan in
/-- The Frontier CNF layout is satisfiable exactly when its rule table has an accepting coloring. -/
theorem accepts_frontierCNFRuleTable_iff (φ : Cslib.Logic.PL.CNF ℕ) (n : ℕ) [NeZero n]
    (hbudget : cnfLayoutBound φ ≤ 2 ^ n) :
    booleanRuleColorProblem.Accepts
        (fun v => ruleTheoremColor (cnfExactDepthRule φ n hbudget)
          ((wrappedVertexEquiv n).symm v).2 ((wrappedVertexEquiv n).symm v).1) ↔
      φ.Satisfiable := by
  obtain ⟨_, hfinal, hlayout⟩ := exists_exactDepthDeBruijnNetworkLayout_of_cnf φ n hbudget
  rw [accepts_ruleTable_iff _ hfinal]
  have heval (α : ℕ → Bool) : evalLayoutCNF α φ = φ.eval α := rfl
  constructor
  · rintro ⟨c, hc⟩
    let α := fun j => c (cnfExactDepthPlace φ n hbudget j, 0)
    refine ⟨α, ?_⟩
    rw [← heval]
    exact (hlayout α).mpr ⟨fun i u => c (u, i), hc, fun _ _ => rfl⟩
  · rintro ⟨α, hα⟩
    rw [← heval] at hα
    obtain ⟨c, hc, _⟩ := (hlayout α).mp hα
    exact ⟨fun v => c v.2 v.1, fun i u => hc i u⟩

open PCP.BenSassonSudan in
/-- The 3SAT rule table at the caller-selected de Bruijn dimension. -/
def frontierThreeSATColorTable {n : ℕ} (φ : PCP.SizedThreeSAT n) (k : ℕ) [NeZero k]
    (hcapacity : 40 * n ≤ 2 ^ k) :
    WrappedDeBruijnVertex k → booleanRuleColorProblem.C₁ :=
  let hk := (cnfLayoutBound_threeSATToFrontierCNF_le φ).trans hcapacity
  fun v => ruleTheoremColor (cnfExactDepthRule (threeSATToFrontierCNF φ.1) k hk)
    ((wrappedVertexEquiv k).symm v).2 ((wrappedVertexEquiv k).symm v).1

/-- Proposition 17's acceptance equivalence for the Frontier rule table. -/
theorem accepts_frontierThreeSATColorTable_iff {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (k : ℕ) [NeZero k] (hcapacity : 40 * n ≤ 2 ^ k) :
    booleanRuleColorProblem.Accepts (frontierThreeSATColorTable φ k hcapacity) ↔
      PCP.sizedThreeSATSatisfiable φ :=
  (accepts_frontierCNFRuleTable_iff _ _ _).trans (satisfiable_threeSATToFrontierCNF φ.1)

open PCP.BenSassonSudan in
theorem frontierThreeSATColorTable_lastLayer {n : ℕ} (φ : PCP.SizedThreeSAT n)
    (k : ℕ) [NeZero k] (hcapacity : 40 * n ≤ 2 ^ k) (u : Fin k → Bool)
    (a b c b' c' : BooleanRuleProofColor) :
    let t := frontierThreeSATColorTable φ k hcapacity (wrappedVertexEquiv k (u, lastRouterLayer k))
    booleanRuleColorProblem.varphi t a b c = 0 ↔
      booleanRuleColorProblem.varphi t a b' c' = 0 := by
  have hl : (lastRouterLayer k).val + 1 = 5 * k := by
    have hk := NeZero.pos k
    simp only [lastRouterLayer, Fin.val_mk]
    omega
  dsimp only [frontierThreeSATColorTable]
  rw [(wrappedVertexEquiv k).symm_apply_apply]
  simp only [ruleTheoremColor, ite_eq_left hl]
  constructor <;> intro h
  · exact (booleanRuleColorProblem_varphi_eq_zero_iff _ _ _ _).mpr
      ((booleanRuleColorProblem_varphi_eq_zero_iff _ _ _ _).mp h)
  · exact (booleanRuleColorProblem_varphi_eq_zero_iff _ _ _ _).mpr
      ((booleanRuleColorProblem_varphi_eq_zero_iff _ _ _ _).mp h)

end PCP.HarshaSudan
