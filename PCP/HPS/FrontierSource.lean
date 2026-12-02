import PCP.HPS.ThreeSATReduction
import PCP.HPS.CircuitEncoding
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Normalize typed SAT input to a short-clause formula with polynomially bounded unary indices. -/

namespace PCP.HPS.QuadEq.EncodedReduction

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev HPSCNFSource := ℕ × CNF ℕ

abbrev encHPSCNFSource : HPSCNFSource ↪ List Bool :=
  encPair encUnary (encCNFOver encUnary)

/-- Split long clauses and compact variable names by their occurrence positions. The unary
variable bound includes one spare variable, so a dummy literal may always use index zero. -/
def hpsCNFSource (φ : CNF ℕ) : HPSCNFSource :=
  (φ.to3CNF.vars.length + 1, φ.to3CNF.compact)

theorem hpsCNFSource_computableInPolyTime :
    ComputableInPolyTime hpsCNFSource Cslib.Complexity.encCNF encHPSCNFSource := by
  have hsplit := CNF.isPolyTime_to3CNF encNat
  have hsize := CNF.computableInPolyTime_vars_length hsplit
  have hcompact := (CNF.isPolyTime_compact (encSum encNat (encPair encUnary encUnary))).comp hsplit
  exact (unary_add' hsize (const 1)).prod hcompact

theorem hpsCNFSource_satisfiable_iff (φ : CNF ℕ) :
    (hpsCNFSource φ).2.Satisfiable ↔ φ.Satisfiable :=
  (CNF.satisfiable_compact _).trans (CNF.satisfiable_to3CNF _)

theorem hpsCNFSource_variable_lt (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (hpsCNFSource φ).2.vars) : v < (hpsCNFSource φ).1 := by
  exact (CNF.mem_vars_compact_lt _ hv).trans (Nat.lt_succ_self _)

theorem hpsCNFSource_clause_length (φ : CNF ℕ) {c : Clause ℕ}
    (hc : c ∈ (hpsCNFSource φ).2) : c.length ≤ 3 := by
  have hlen : c.length ∈ (hpsCNFSource φ).2.map List.length := List.mem_map_of_mem hc
  rw [hpsCNFSource, CNF.map_length_compact] at hlen
  obtain ⟨d, hd, hlength⟩ := List.mem_map.mp hlen
  exact hlength ▸ CNF.length_le_three_of_mem_to3CNF hd

/-- Repeat the first literal to fill a short clause. An empty clause remains empty. -/
def hpsPadClause (c : Clause ℕ) : Clause ℕ :=
  if c = [] then []
  else
    let first := c.getD 0 (0, false)
    [first, c.getD 1 first, c.getD 2 first]

theorem hpsPadClause_eval (σ : ℕ → Bool) (c : Clause ℕ) (hlen : c.length ≤ 3) :
    (hpsPadClause c).eval σ = c.eval σ := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩
  · rfl
  · simp [hpsPadClause, Clause.eval]
  · cases ha : a.eval σ <;> simp [hpsPadClause, Clause.eval, ha]
  · rfl
  · simp only [List.length_cons] at hlen
    omega

theorem hpsPadClause_computableInPolyTime :
    ComputableInPolyTime hpsPadClause (encClause encUnary) (encClause encUnary) := by
  let literal := encPair encUnary encBool
  have hc := id' (encIn := encClause encUnary)
  have ha := (listGetD (encA := literal) (0, false)).comp (hc.prod (const 0))
  have hb := optionGetDWithInput (getElem? hc (const 1)) ha
  have hd := optionGetDWithInput (getElem? hc (const 2)) ha
  apply (ite' (decide_eq' hc (const [])) (const [])
    (cons' ha (cons' hb (cons' hd (const []))))).of_enc_eq
  intro c
  simp [hpsPadClause, Function.comp_apply]
  rfl

/-- Preserve the compact variable bound and pad each nonempty clause. -/
def hpsPaddedCNFSource (φ : CNF ℕ) : HPSCNFSource :=
  let source := hpsCNFSource φ
  (source.1, source.2.map hpsPadClause)

theorem hpsPaddedCNFSource_computableInPolyTime :
    ComputableInPolyTime hpsPaddedCNFSource Cslib.Complexity.encCNF encHPSCNFSource :=
  hpsCNFSource_computableInPolyTime.fst'.prod
    (hpsPadClause_computableInPolyTime.map.comp hpsCNFSource_computableInPolyTime.snd')

theorem hpsPaddedCNFSource_satisfiable_iff (φ : CNF ℕ) :
    (hpsPaddedCNFSource φ).2.Satisfiable ↔ φ.Satisfiable := by
  rw [← hpsCNFSource_satisfiable_iff φ]
  have heval (σ : ℕ → Bool) :
      (hpsPaddedCNFSource φ).2.eval σ = true ↔ (hpsCNFSource φ).2.eval σ = true := by
    simp only [hpsPaddedCNFSource, CNF.eval, List.all_map, List.all_eq_true, Function.comp_apply]
    exact forall_congr' fun c => forall_congr' fun hc => by
      rw [hpsPadClause_eval σ c (hpsCNFSource_clause_length φ hc)]
  change (∃ σ, (hpsPaddedCNFSource φ).2.eval σ = true) ↔
    ∃ σ, (hpsCNFSource φ).2.eval σ = true
  simp only [heval]

theorem hpsPadClause_length (c : Clause ℕ) (hne : c ≠ []) :
    (hpsPadClause c).length = 3 := by
  simp [hpsPadClause, hne]

theorem hpsPadClause_subset (c : Clause ℕ) (hlen : c.length ≤ 3) :
    hpsPadClause c ⊆ c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩
  · exact List.Subset.refl _
  · simp [hpsPadClause, List.subset_def]
  · simp [hpsPadClause, List.subset_def]
  · exact List.Subset.refl _
  · simp only [List.length_cons] at hlen
    omega

/-- Read a padded clause as three typed literals. -/
def hpsTypedClause (n : ℕ) (hn : 0 < n) (c : Clause ℕ) : Games.Clause n :=
  let literal := fun l : Literal ℕ => (⟨⟨l.1 % n, Nat.mod_lt _ hn⟩, l.2⟩ : Games.Literal n)
  ⟨literal (c.getD 0 (0, false)), literal (c.getD 1 (0, false)),
    literal (c.getD 2 (0, false))⟩

/-- Use the existing ordered 3SAT compiler's input representation. -/
def hpsTypedFormula (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) : Games.ThreeSAT where
  numVars := n
  clauses := φ.map (hpsTypedClause n hn)
  clauses_nonempty := by simpa using hne

theorem hpsTypedClause_satisfied_iff (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ [])
    (σ : ℕ → Bool) (a : Fin n → Bool) (ha : ∀ i, a i = σ i.val)
    (c : Clause ℕ) (hc : c.length = 3) (hvars : ∀ l ∈ c, l.1 < n) :
    Games.ThreeSAT.satisfiesClause (φ := hpsTypedFormula n hn φ hne) a
      (hpsTypedClause n hn c) ↔ c.eval σ = true := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := List.length_eq_three.mp hc
  have h₁ := Nat.mod_eq_of_lt (hvars l₁ (by simp))
  have h₂ := Nat.mod_eq_of_lt (hvars l₂ (by simp))
  have h₃ := Nat.mod_eq_of_lt (hvars l₃ (by simp))
  simp [Games.ThreeSAT.satisfiesClause, Games.ThreeSAT.evalLiteral, hpsTypedClause,
    Clause.eval, Literal.eval, ha, h₁, h₂, h₃]
  cases l₁.2 <;> cases l₂.2 <;> cases l₃.2 <;> simp

theorem hpsTypedFormula_satisfiable_iff (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ [])
    (hlen : ∀ c ∈ φ, c.length = 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    (hpsTypedFormula n hn φ hne).IsSatisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    let σ (i : ℕ) := if h : i < n then a ⟨i, h⟩ else false
    refine ⟨σ, List.all_eq_true.mpr ?_⟩
    intro c hc
    apply (hpsTypedClause_satisfied_iff n hn φ hne σ a
      (fun i => by simp only [σ, dite_eq_left i.isLt]; rfl) c (hlen c hc) (hvars c hc)).mp
    exact ha _ (List.mem_map_of_mem hc)
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ i.val, ?_⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (hpsTypedClause_satisfied_iff n hn φ hne σ _ (fun _ => rfl)
      d (hlen d hd) (hvars d hd)).mpr (List.all_eq_true.mp hσ d hd)

/-- The normalized formula's circuit encoding has a QS₃ root exactly when the
original formula is satisfiable, on the branch with at least one clause and no empty clause. -/
theorem hpsPaddedCircuit_mem_iff (φ : CNF ℕ) (hne : (hpsCNFSource φ).2 ≠ [])
    (hempty : ∀ c ∈ (hpsCNFSource φ).2, c ≠ []) :
    hpsEncodeCircuit (PCP.HPS.ThreeSATReduction.circuit
      (hpsTypedFormula (hpsPaddedCNFSource φ).1 (by simp [hpsPaddedCNFSource, hpsCNFSource])
        (hpsPaddedCNFSource φ).2 (by simpa [hpsPaddedCNFSource] using hne))) ∈
      encodedQS3Language ↔ φ.Satisfiable := by
  rw [hpsEncodeCircuit_mem_iff, PCP.HPS.ThreeSATReduction.qSystem_fullySat_iff]
  refine (hpsTypedFormula_satisfiable_iff _ _ _ _ ?_ ?_).trans
    (hpsPaddedCNFSource_satisfiable_iff φ)
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hpsPadClause_length d (hempty d hd)
  · intro c hc l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hin := hpsPadClause_subset d (hpsCNFSource_clause_length φ hd) hl
    exact hpsCNFSource_variable_lt φ (CNF.mem_vars.mpr ⟨d, hd, l.2, hin⟩)

/-- Compile all typed CNFs, including empty formulas and formulas with empty clauses. -/
def hpsFrontierSATToQS3 (φ : CNF ℕ) : List Bool :=
  if hne : (hpsCNFSource φ).2 ≠ [] then
    if (hpsCNFSource φ).2.any (fun c => decide (c = [])) then rejectingEncoding
    else hpsEncodeCircuit (PCP.HPS.ThreeSATReduction.circuit
      (hpsTypedFormula (hpsPaddedCNFSource φ).1 (by simp [hpsPaddedCNFSource, hpsCNFSource])
        (hpsPaddedCNFSource φ).2 (by simpa [hpsPaddedCNFSource] using hne)))
  else emptyFormulaEncoding

theorem hpsFrontierSATToQS3_mem_iff (φ : CNF ℕ) :
    hpsFrontierSATToQS3 φ ∈ encodedQS3Language ↔ φ.Satisfiable := by
  by_cases hne : (hpsCNFSource φ).2 ≠ []
  · simp only [hpsFrontierSATToQS3, dite_eq_left hne]
    split
    · rename_i hempty
      have hbad : ¬ φ.Satisfiable := by
        intro hs
        obtain ⟨σ, hσ⟩ := (hpsCNFSource_satisfiable_iff φ).mpr hs
        obtain ⟨c, hc, hnil⟩ := List.any_eq_true.mp hempty
        have hcempty : c = [] := of_decide_eq_true hnil
        simpa [hcempty, Clause.eval] using List.all_eq_true.mp hσ c hc
      exact iff_of_false rejectingEncoding_not_mem hbad
    · rename_i hnone
      exact hpsPaddedCircuit_mem_iff φ hne fun c hc hnil =>
        hnone (List.any_eq_true.mpr ⟨c, hc, decide_eq_true hnil⟩)
  · rw [hpsFrontierSATToQS3, dite_eq_right hne]
    have hnil : (hpsCNFSource φ).2 = [] := of_not_not hne
    have hsat : φ.Satisfiable :=
      (hpsCNFSource_satisfiable_iff φ).mp ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
    exact iff_of_true emptyFormulaEncoding_mem hsat

def hpsRawGateOperands : PCP.RawGate ↪ ℕ ⊕ (ℕ × ℕ) :=
  ⟨fun g => match g with
    | .not a => .inl a
    | .and a b => .inr (a, b),
    by intro g h he; cases g <;> cases h <;> simp_all⟩

/-- A NOT instruction carries one address and an AND instruction carries two. -/
def encHPSRawGate : PCP.RawGate ↪ List Bool :=
  hpsRawGateOperands.trans (encSum encUnary (encPair encUnary encUnary))

theorem rawGateNot_computableInPolyTime :
    ComputableInPolyTime PCP.RawGate.not encUnary encHPSRawGate :=
  (sumInl encUnary (encPair encUnary encUnary)).of_enc_eq fun _ => rfl

theorem rawGateAnd_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => PCP.RawGate.and p.1 p.2)
      (encPair encUnary encUnary) encHPSRawGate :=
  (sumInr encUnary (encPair encUnary encUnary)).of_enc_eq fun _ => rfl

/-- The nine gates of a clause, given its three literal wire addresses. -/
def hpsClauseGateBlock (b accumulator a₁ a₂ a₃ : ℕ) : List PCP.RawGate :=
  [.not a₁, .not a₂, .and b (b + 1), .not (b + 2), .not (b + 3),
    .not a₃, .and (b + 4) (b + 5), .not (b + 6), .and accumulator (b + 7)]

theorem hpsClauseGateBlock_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {base accumulator a₁ a₂ a₃ : α → ℕ}
    (hb : ComputableInPolyTime base enc encUnary)
    (hacc : ComputableInPolyTime accumulator enc encUnary)
    (h₁ : ComputableInPolyTime a₁ enc encUnary)
    (h₂ : ComputableInPolyTime a₂ enc encUnary)
    (h₃ : ComputableInPolyTime a₃ enc encUnary) :
    ComputableInPolyTime (fun x => hpsClauseGateBlock (base x) (accumulator x)
      (a₁ x) (a₂ x) (a₃ x)) enc (encList encHPSRawGate) := by
  let shift := fun k => unary_add' hb (const k)
  let hnot := fun {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) =>
    rawGateNot_computableInPolyTime.comp hf
  let hand := fun {f g : α → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) =>
    rawGateAnd_computableInPolyTime.comp (hf.prod hg)
  exact cons' (hnot h₁) (cons' (hnot h₂) (cons' (hand hb (shift 1))
    (cons' (hnot (shift 2)) (cons' (hnot (shift 3)) (cons' (hnot h₃)
      (cons' (hand (shift 4) (shift 5)) (cons' (hnot (shift 6))
        (cons' (hand hacc (shift 7)) (const [])))))))))

open PCP.HPS.ThreeSATReduction in
theorem hpsClauseGateBlock_getD (φ : Games.ThreeSAT) (r j : ℕ) (hj : j < 9) :
    let c := clauseAt φ r
    (hpsClauseGateBlock (blockBase φ.numVars r) (accumulator φ.numVars r)
      (literalRef c.lit1) (literalRef c.lit2) (literalRef c.lit3)).getD j (.not 0) =
      clauseGate φ r j := by
  interval_cases j <;> rfl

/-- Read an instruction from the padded formula. The first instructions negate
the inputs and build the Boolean constants. Each later block reads one clause. -/
def hpsPaddedGateAt (source : HPSCNFSource) (index : ℕ) : PCP.RawGate :=
  let n := source.1
  if index < n then .not index
  else if index = n then .and 0 n
  else if index = n + 1 then .not (2 * n)
  else
    let offset := index - (n + 2)
    let row := offset / 9
    let clause := source.2.getD row []
    let ref := fun k =>
      let literal := clause.getD k (0, false)
      let v := literal.1 % n
      if literal.2 then v else n + v
    (hpsClauseGateBlock (2 * n + 2 + 9 * row) (2 * n + 1 + 9 * row)
      (ref 0) (ref 1) (ref 2)).getD (offset % 9) (.not 0)

theorem hpsPaddedGateAt_computableInPolyTime :
    ComputableInPolyTime (fun p : HPSCNFSource × ℕ => hpsPaddedGateAt p.1 p.2)
      (encPair encHPSCNFSource encUnary) encHPSRawGate := by
  have hs := fst encHPSCNFSource encUnary
  have hn := hs.fst'
  have hi := snd encHPSCNFSource encUnary
  have hn1 := unary_add' hn (const 1)
  have hdouble := unary_mul' (const 2) hn
  have hoffset := unary_sub' hi (unary_add' hn (const 2))
  have hrow := unary_div.comp (hoffset.prod (const 9))
  have hslot := unary_mod.comp (hoffset.prod (const 9))
  have hclause := listGetDWithInput hs.snd' hrow []
  let href := fun k : ℕ =>
    let hl := listGetDWithInput hclause (const k) (0, false)
    let hv := unary_mod.comp (hl.fst'.prod hn)
    ite' hl.snd' hv (unary_add' hn hv)
  have hstride := unary_mul' (const 9) hrow
  have hblock := hpsClauseGateBlock_computableInPolyTime
    (unary_add' (unary_add' hdouble (const 2)) hstride)
    (unary_add' (unary_add' hdouble (const 1)) hstride) (href 0) (href 1) (href 2)
  have hbody := listGetDWithInput hblock hslot (.not 0)
  have h := ite' (unary_lt' hi hn) (rawGateNot_computableInPolyTime.comp hi)
    (ite' (decide_eq' hi hn) (rawGateAnd_computableInPolyTime.comp ((const 0).prod hn))
      (ite' (decide_eq' hi hn1) (rawGateNot_computableInPolyTime.comp hdouble) hbody))
  apply h.of_enc_eq
  intro p
  simp only [hpsPaddedGateAt, Function.comp_apply, decide_eq_true_eq]

open PCP.HPS.ThreeSATReduction in
theorem hpsPaddedGateAt_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ [])
    (t : ℕ) (ht : t < gateCount (hpsTypedFormula n hn φ hne)) :
    hpsPaddedGateAt (n, φ) t = gateAt (hpsTypedFormula n hn φ hne) t := by
  have ht' : t < n + 2 + 9 * φ.length := by
    simpa [gateCount, hpsTypedFormula] using ht
  by_cases h₁ : t < n
  · simp [hpsPaddedGateAt, gateAt, hpsTypedFormula, h₁]
  by_cases h₂ : t = n
  · simp [hpsPaddedGateAt, gateAt, hpsTypedFormula, h₂]
  by_cases h₃ : t = n + 1
  · simp [hpsPaddedGateAt, gateAt, hpsTypedFormula, h₃]
  let r := (t - (n + 2)) / 9
  have hr : r < φ.length := by
    dsimp [r]
    omega
  have htyped : clauseAt (hpsTypedFormula n hn φ hne) r = hpsTypedClause n hn φ[r] := by
    simp [clauseAt, hpsTypedFormula, hr]
  have hclause : φ.getD r [] = φ[r] := List.getD_eq_getElem _ _ hr
  rw [show gateAt (hpsTypedFormula n hn φ hne) t =
    clauseGate (hpsTypedFormula n hn φ hne) r ((t - (n + 2)) % 9) by
      simp [gateAt, hpsTypedFormula, h₁, h₂, h₃, r]]
  rw [← hpsClauseGateBlock_getD _ r _ (Nat.mod_lt _ (by decide)), htyped]
  simp only [hpsPaddedGateAt, ite_eq_right h₁, ite_eq_right h₂,
    ite_eq_right h₃, ← show r = (t - (n + 2)) / 9 from rfl, hclause]
  rfl

abbrev encHPSEquationAddresses : (ℕ × Option ℕ × Option ℕ) ↪ List Bool :=
  encPair encUnary (encPair (encOption encUnary) (encOption encUnary))

/-- Convert a gate to the three signed coefficient addresses of its equation. -/
def hpsGateEquationAddresses (width output : ℕ) (gate : PCP.RawGate) :
    ℕ × Option ℕ × Option ℕ :=
  match gate with
  | .not a => (1 + output, some (1 + a), some 0)
  | .and a b => (1 + output, none, hpsProductAddressAt width a b)

theorem hpsGateEquationAddresses_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PCP.RawGate => hpsGateEquationAddresses p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encHPSRawGate) encHPSEquationAddresses := by
  let header := encPair (encPair encUnary encUnary) encHPSRawGate
  have hOperands : ComputableInPolyTime hpsRawGateOperands encHPSRawGate
      (encSum encUnary (encPair encUnary encUnary)) := .of_eq fun _ => rfl
  have hgate := hOperands.comp (snd (encPair encUnary encUnary) encHPSRawGate)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × PCP.RawGate) × ℕ => (1 + p.1.1.2, some (1 + p.2), some 0))
      (encPair header encUnary) encHPSEquationAddresses := by
    have hout := (fst header encUnary).fst'.snd'
    exact (unary_add' (const 1) hout).prod
      (((optionSome encUnary).comp (unary_add' (const 1) (snd header encUnary))).prod
        (const (some 0)))
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × PCP.RawGate) × (ℕ × ℕ) =>
        (1 + p.1.1.2, none, hpsProductAddressAt p.1.1.1 p.2.1 p.2.2))
      (encPair header (encPair encUnary encUnary)) encHPSEquationAddresses := by
    have h := (fst header (encPair encUnary encUnary)).fst'
    have hproduct := hpsProductAddressAt_computableInPolyTime.comp
      (h.fst'.prod (snd header (encPair encUnary encUnary)))
    exact (unary_add' (const 1) h.snd').prod ((const none).prod hproduct)
  apply (sumElimWithInput
    (left := fun p a => (1 + p.1.2, some (1 + a), some 0))
    (right := fun p ab => (1 + p.1.2, none, hpsProductAddressAt p.1.1 ab.1 ab.2))
    hgate hn ha).of_enc_eq
  rintro ⟨⟨width, output⟩, gate⟩
  cases gate <;> rfl

/-- Select the signed coefficient addresses of any equation of the padded circuit. -/
def hpsPaddedEquationAddresses (source : HPSCNFSource) (row : ℕ) :
    ℕ × Option ℕ × Option ℕ :=
  let gates := source.1 + 2 + 9 * source.2.length
  let m := source.1 + gates
  if row < gates then
    hpsGateEquationAddresses (2 * m) (source.1 + row) (hpsPaddedGateAt source row)
  else if row = gates then (m, none, some 0)
  else if row < gates + 1 + m then
    let i := row - (gates + 1)
    (1 + (m + i), none, some (1 + i))
  else
    let i := row - (gates + 1 + m)
    (1 + i, none, hpsProductAddressAt (2 * m) i (m + i))

theorem hpsPaddedEquationAddresses_computableInPolyTime :
    ComputableInPolyTime (fun p : HPSCNFSource × ℕ => hpsPaddedEquationAddresses p.1 p.2)
      (encPair encHPSCNFSource encUnary) encHPSEquationAddresses := by
  have hs := fst encHPSCNFSource encUnary
  have hn := hs.fst'
  have hr := snd encHPSCNFSource encUnary
  have hc := (length (encClause encUnary)).comp hs.snd'
  have hg := unary_add' (unary_add' hn (const 2)) (unary_mul' (const 9) hc)
  have hm := unary_add' hn hg
  have hwidth := unary_mul' (const 2) hm
  have hgate := hpsGateEquationAddresses_computableInPolyTime.comp
    ((hwidth.prod (unary_add' hn hr)).prod hpsPaddedGateAt_computableInPolyTime)
  have hnone := const (encIn := encPair encHPSCNFSource encUnary)
    (encOut := encOption encUnary) none
  have hzero := const (encIn := encPair encHPSCNFSource encUnary)
    (encOut := encOption encUnary) (some 0)
  have houtput := hm.prod (hnone.prod hzero)
  have hend := unary_add' (unary_add' hg (const 1)) hm
  have hz := unary_sub' hr (unary_add' hg (const 1))
  have hzeq := (unary_add' (const 1) (unary_add' hm hz)).prod
    (hnone.prod ((optionSome encUnary).comp (unary_add' (const 1) hz)))
  have hi := unary_sub' hr hend
  have hp := hpsProductAddressAt_computableInPolyTime.comp
    (hwidth.prod (hi.prod (unary_add' hm hi)))
  have hone := (unary_add' (const 1) hi).prod (hnone.prod hp)
  have h := ite' (unary_lt' hr hg) hgate
    (ite' (decide_eq' hr hg) houtput (ite' (unary_lt' hr hend) hzeq hone))
  apply h.of_enc_eq
  intro p
  simp only [hpsPaddedEquationAddresses, Function.comp_apply, decide_eq_true_eq]

/-- Serialize the padded circuit by scanning its coefficient addresses. -/
def hpsPaddedCircuitEncoding (source : HPSCNFSource) : List Bool :=
  let gates := fun x : HPSCNFSource => x.1 + 2 + 9 * x.2.length
  let width := fun x : HPSCNFSource => 2 * (x.1 + gates x)
  encodeQS3Rows width (fun x => gates x + 1 + width x)
    (fun x r k => hpsAddressCoefficient (hpsPaddedEquationAddresses x r) k) source

theorem hpsPaddedCircuitEncoding_computableInPolyTime :
    ComputableInPolyTime hpsPaddedCircuitEncoding encHPSCNFSource encBits := by
  have hn := fst encUnary (encCNFOver encUnary)
  have hc := (length (encClause encUnary)).comp (snd encUnary (encCNFOver encUnary))
  have hg := unary_add' (unary_add' hn (const 2)) (unary_mul' (const 9) hc)
  have hw := unary_mul' (const 2) (unary_add' hn hg)
  have he := unary_add' (unary_add' hg (const 1)) hw
  have haddr := hpsPaddedEquationAddresses_computableInPolyTime.comp
    (fst (encPair encHPSCNFSource encUnary) encUnary)
  have hcoeff := hpsAddressCoefficient_computableInPolyTime.comp
    (haddr.prod (snd (encPair encHPSCNFSource encUnary) encUnary))
  exact encodeQS3Rows_computableInPolyTime hw he hcoeff

open PCP.HPS.ThreeSATReduction in
theorem hpsPaddedEquationAddresses_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ [])
    (index : GadgetIndex (circuit (hpsTypedFormula n hn φ hne))) :
    let C := circuit (hpsTypedFormula n hn φ hne)
    hpsPaddedEquationAddresses (n, φ) (C.gadgetIndexEquiv index).val =
      hpsEquationAddresses C index := by
  let F := hpsTypedFormula n hn φ hne
  let C := circuit F
  let g := gateCount F
  have hg : g = n + 2 + 9 * φ.length := by simp [g, gateCount, F, hpsTypedFormula]
  have hm : C.m = n + g := rfl
  have hout : C.output.val + 1 = C.m := by
    change accumulator F.numVars F.clauses.length + 1 = n + g
    rw [hg]
    simp [accumulator, F, hpsTypedFormula]
    omega
  change hpsPaddedEquationAddresses (n, φ) (C.gadgetIndexEquiv index).val =
    hpsEquationAddresses C index
  have hdispatch (row : ℕ) :
      hpsPaddedEquationAddresses (n, φ) row =
        if row < g then hpsGateEquationAddresses (2 * C.m) (n + row)
          (hpsPaddedGateAt (n, φ) row)
        else if row = g then (C.m, none, some 0)
        else if row < g + 1 + C.m then
          let i := row - (g + 1)
          (1 + (C.m + i), none, some (1 + i))
        else
          let i := row - (g + 1 + C.m)
          (1 + i, none, hpsProductAddressAt (2 * C.m) i (C.m + i)) := by
    rw [hm, hg]
    rfl
  have hgateCount : C.numVars - F.numVars = g := by
    change C.m - n = g
    rw [hm]
    omega
  cases index with
  | gate t =>
    have ht : t.val < g := hgateCount ▸ t.isLt
    rw [PCP.Circuit.gadgetIndexEquiv_gate_val, hdispatch, ite_eq_left ht]
    rw [hpsPaddedGateAt_eq n hn φ hne t.val ht]
    have hoff : (C.gateOut t).val = n + t.val := rfl
    have hraw : C.gate t = (gateAt F t.val).toGate C.m (Nat.zero_lt_of_lt C.output.isLt) := rfl
    have hmax : (gateAt F t.val).maxRef < C.m := (program F).maxRef_lt t.val ht
    rw [show hpsEquationAddresses C (.gate t) =
      (match C.gate t with
        | .notGate a => (1 + (C.gateOut t).val, some (1 + a.val), some 0)
        | .andGate a b => (1 + (C.gateOut t).val, none,
          hpsProductAddressAt (2 * C.m) a.val b.val)) by
            cases hgate : C.gate t <;> simp [hpsEquationAddresses, hgate, QS3Slot.flatOffset,
              PCP.Circuit.xVar, hpsProductAddress], hraw, hoff]
    cases h : gateAt F t.val with
    | not a =>
      have ha : a < C.m := by simpa [h, PCP.RawGate.maxRef] using hmax
      simp [hpsGateEquationAddresses, PCP.RawGate.toGate, Nat.mod_eq_of_lt ha, F]
    | and a b =>
      have hh : max a b < C.m := by simpa [h, PCP.RawGate.maxRef] using hmax
      have ha := lt_of_le_of_lt (le_max_left a b) hh
      have hb := lt_of_le_of_lt (le_max_right a b) hh
      simp [hpsGateEquationAddresses, PCP.RawGate.toGate, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb, F]
  | output =>
    rw [PCP.Circuit.gadgetIndexEquiv_output_val, hgateCount, hdispatch]
    simp [hpsEquationAddresses, QS3Slot.flatOffset, PCP.Circuit.xVar, Nat.add_comm 1, hout]
  | zeq i =>
    rw [PCP.Circuit.gadgetIndexEquiv_zeq_val, hgateCount, hdispatch]
    have hi : i.val < C.m := i.isLt
    simp [show ¬ g + 1 + i.val < g by omega, show g + 1 + i.val ≠ g by omega,
      show g + 1 + i.val < g + 1 + C.m by omega, hpsEquationAddresses, QS3Slot.flatOffset,
      PCP.Circuit.xVar, PCP.Circuit.zVar]
  | oneeq i =>
    rw [PCP.Circuit.gadgetIndexEquiv_oneeq_val, hgateCount, hdispatch]
    simp [show ¬ g + 1 + C.m + i.val < g by omega, show g + 1 + C.m + i.val ≠ g by omega,
      hpsEquationAddresses, hpsProductAddress, QS3Slot.flatOffset,
      PCP.Circuit.xVar, PCP.Circuit.zVar]

open PCP.HPS.ThreeSATReduction in
theorem hpsPaddedCircuitEncoding_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) :
    hpsPaddedCircuitEncoding (n, φ) =
      hpsEncodeCircuit (circuit (hpsTypedFormula n hn φ hne)) := by
  let F := hpsTypedFormula n hn φ hne
  let C := circuit F
  let g := n + 2 + 9 * φ.length
  have hm : C.m = n + g := by
    simp [C, circuit_numVars, F, hpsTypedFormula, g]
    omega
  have he : C.numEqs = g + 1 + 2 * (n + g) := by
    rw [C.numEqs_eq]
    change C.m - n + 1 + 2 * C.m = _
    rw [hm]
    omega
  change hpsPaddedCircuitEncoding (n, φ) = hpsEncodeCircuit C
  rw [← encodeQS3Rows_circuit_eq C]
  have hcoeff (r k : ℕ) (hr : r < C.numEqs) (hk : k < qs3RowWidth (2 * C.m)) :
      hpsAddressCoefficient (hpsPaddedEquationAddresses (n, φ) r) k =
        hpsRowCoefficient C r k := by
    let row : Fin C.numEqs := ⟨r, hr⟩
    have ha := hpsPaddedEquationAddresses_eq n hn φ hne (C.gadgetIndexEquiv.symm row)
    change hpsPaddedEquationAddresses (n, φ)
      (C.gadgetIndexEquiv (C.gadgetIndexEquiv.symm row)).val = _ at ha
    rw [C.gadgetIndexEquiv.apply_symm_apply] at ha
    change hpsPaddedEquationAddresses (n, φ) r = _ at ha
    rw [ha, hpsRowCoefficient, dite_eq_left hr, hpsCircuitCoefficient_eq]
    exact hpsAddressCoefficient_column C row k hk
  unfold hpsPaddedCircuitEncoding encodeQS3Rows
  have hw : 2 * (n + g) = 2 * C.m := congrArg (2 * ·) hm.symm
  change encodeQS3Fields (2 * (n + g), g + 1 + 2 * (n + g),
    (List.range (g + 1 + 2 * (n + g))).flatMap fun r =>
      (List.range (qs3RowWidth (2 * (n + g)))).map fun k =>
        hpsAddressCoefficient (hpsPaddedEquationAddresses (n, φ) r) k) =
    encodeQS3Fields (2 * C.m, C.numEqs, _)
  rw [← he, hw]
  congr 3
  apply List.flatMap_congr
  intro r hr
  apply List.map_congr_left
  intro k hk
  exact hcoeff r k (List.mem_range.mp hr) (List.mem_range.mp hk)

theorem hpsFrontierSATToQS3_computableInPolyTime :
    ComputableInPolyTime hpsFrontierSATToQS3 Cslib.Complexity.encCNF encBits := by
  let input := Cslib.Complexity.encCNF
  let clause := encClause encUnary
  have hf := hpsCNFSource_computableInPolyTime.snd'
  have he := decide_eq' hf (const [])
  have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2 = []))
      (encPair input clause) encBool := decide_eq' (snd input clause) (const [])
  have hbad := anyWithInput (test := fun _ c => decide (c = [])) hf htest
  have hmain := hpsPaddedCircuitEncoding_computableInPolyTime.comp
    hpsPaddedCNFSource_computableInPolyTime
  apply (ite' he (const emptyFormulaEncoding)
    (ite' hbad (const rejectingEncoding) hmain)).of_enc_eq
  intro φ
  by_cases hne : (hpsCNFSource φ).2 = []
  · simp [hpsFrontierSATToQS3, hne]
  · have htyped : (hpsPaddedCNFSource φ).2 ≠ [] := by simpa [hpsPaddedCNFSource] using hne
    have hp := hpsPaddedCircuitEncoding_eq (hpsPaddedCNFSource φ).1
      (by simp [hpsPaddedCNFSource, hpsCNFSource]) (hpsPaddedCNFSource φ).2 htyped
    rw [show ((hpsPaddedCNFSource φ).1, (hpsPaddedCNFSource φ).2) =
      hpsPaddedCNFSource φ from Prod.eta _] at hp
    simp [hpsFrontierSATToQS3, Function.comp_apply, hne, hp]

theorem encodedQS3Language_frontierNPComplete :
    Cslib.Complexity.NPComplete encBits encodedQS3Language :=
  ⟨encodedQS3Language_mem_frontierNP, Cslib.Complexity.CookLevin.SAT_npHard.trans
    ⟨hpsFrontierSATToQS3, hpsFrontierSATToQS3_computableInPolyTime,
      fun φ => (hpsFrontierSATToQS3_mem_iff φ).symm⟩⟩

end PCP.HPS.QuadEq.EncodedReduction
