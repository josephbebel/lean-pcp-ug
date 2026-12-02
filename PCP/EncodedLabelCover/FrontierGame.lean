import PCP.EncodedLabelCover.ThreeSATGame
import PCP.HPS.FrontierSource
import PCP.Dinur.GameMembership.Basic

/-! Frontier writers for the dense tables of the bundled 3SAT game. -/

namespace PCP.EncodedLabelCoverGame

open Cslib.Logic.PL PCP.HPS.QuadEq.EncodedReduction
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The incidence bit at a flat address in the variable–clause table. -/
def frontierIncidenceBit (source : HPSCNFSource) (address : ℕ) : Bool :=
  let v := address / source.2.length
  let c := source.2.getD (address % source.2.length) []
  let occurs := fun i => decide ((c.getD i (0, false)).1 % source.1 = v)
  (occurs 0 || occurs 1) || occurs 2

theorem frontierIncidenceBit_computableInPolyTime :
    ComputableInPolyTime (fun p : HPSCNFSource × ℕ => frontierIncidenceBit p.1 p.2)
      (encPair encHPSCNFSource encUnary) encBool := by
  have hs := fst encHPSCNFSource encUnary
  have hn := hs.fst'
  have ha := snd encHPSCNFSource encUnary
  have hf := hs.snd'
  have hc := (length (encClause encUnary)).comp hf
  have hv := unary_div.comp (ha.prod hc)
  have hj := unary_mod.comp (ha.prod hc)
  have hclause := listGetDWithInput hf hj []
  let occurs := fun i : ℕ =>
    let hl := listGetDWithInput hclause (const i) (0, false)
    decide_eq' (unary_mod.comp (hl.fst'.prod hn)) hv
  exact bool_or.comp ((bool_or.comp ((occurs 0).prod (occurs 1))).prod (occurs 2))

def frontierIncidenceTable (source : HPSCNFSource) : List Bool :=
  (List.range (source.1 * source.2.length)).map (frontierIncidenceBit source)

theorem frontierIncidenceTable_computableInPolyTime :
    ComputableInPolyTime frontierIncidenceTable encHPSCNFSource encBits :=
  mapToBitsWithInput
    (unary_range' (unary_mul' (fst encUnary (encCNFOver encUnary))
      ((length (encClause encUnary)).comp (snd encUnary (encCNFOver encUnary)))))
    frontierIncidenceBit_computableInPolyTime

theorem frontierIncidenceTable_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) :
    frontierIncidenceTable (n, φ) =
      (bundledThreeSATGame (hpsTypedFormula n hn φ hne)
        (by simpa [hpsTypedFormula] using List.length_pos_iff.mpr hne) hn).edgeBits := by
  apply List.ext_getElem
  · simp [frontierIncidenceTable, UniqueGames.DKKMS.BundledGame.edgeBits,
      bundledThreeSATGame, hpsTypedFormula]
  · intro i hi hj
    let F := hpsTypedFormula n hn φ hne
    have hbound : i < F.numVars * F.clauses.length := by
      simpa [F, hpsTypedFormula, frontierIncidenceTable] using hi
    have hclause : i % φ.length < φ.length := Nat.mod_lt _ (List.length_pos_iff.mpr hne)
    simp only [frontierIncidenceTable, List.getElem_map, List.getElem_range,
      UniqueGames.DKKMS.BundledGame.edgeBits, List.getElem_ofFn]
    let q := finProdFinEquiv.symm (⟨i, hbound⟩ : Fin (F.numVars * F.clauses.length))
    change frontierIncidenceBit (n, φ) i = decide (q ∈ Games.ThreeSATReduction.edges F)
    have hmem : q ∈ Games.ThreeSATReduction.edges F ↔
        Games.ThreeSATReduction.appearsIn F q.1 (Games.ThreeSATReduction.getClause F q.2) := by
      simp [Games.ThreeSATReduction.edges]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hmem]
    have hleft : q.1.val = i / φ.length := by
      change i / F.clauses.length = _
      simp [F, hpsTypedFormula]
    have hright : q.2.val = i % φ.length := by
      change i % F.clauses.length = _
      simp [F, hpsTypedFormula]
    have hget : Games.ThreeSATReduction.getClause F q.2 = hpsTypedClause n hn φ[i % φ.length] := by
      simp [Games.ThreeSATReduction.getClause, F, hpsTypedFormula, hright]
    rw [hget]
    simp [frontierIncidenceBit, Games.ThreeSATReduction.appearsIn, hpsTypedClause,
      List.getElem?_eq_getElem hclause, Bool.or_assoc]
    have hq (a : Fin n) : a = q.1 ↔ a.val = i / φ.length := by
      constructor
      · intro h
        exact (congrArg Fin.val h).trans hleft
      · intro h
        exact Fin.ext (h.trans hleft.symm)
    let c := hpsTypedClause n hn φ[i % φ.length]
    exact ((hq c.lit1.var).or ((hq c.lit2.var).or (hq c.lit3.var))).symm

/-- Test a label pair at one flat address, including constraints at nonedges. -/
def frontierConstraintBit (source : HPSCNFSource) (address : ℕ) : Bool :=
  let row := address / 16
  let v := row / source.2.length
  let c := source.2.getD (row % source.2.length) []
  let b := decide (8 ≤ address % 16)
  let x := decide (4 ≤ address % 8)
  let y := decide (2 ≤ address % 4)
  let z := decide (1 ≤ address % 2)
  let l₁ := c.getD 0 (0, false)
  let l₂ := c.getD 1 (0, false)
  let l₃ := c.getD 2 (0, false)
  let agrees := fun (l : Literal ℕ) (a : Bool) => !decide (l.1 % source.1 = v) || (a == b)
  (((x == l₁.2) || (y == l₂.2)) || (z == l₃.2)) &&
    ((agrees l₁ x && agrees l₂ y) && agrees l₃ z)

theorem frontierConstraintBit_computableInPolyTime :
    ComputableInPolyTime (fun p : HPSCNFSource × ℕ => frontierConstraintBit p.1 p.2)
      (encPair encHPSCNFSource encUnary) encBool := by
  have hs := fst encHPSCNFSource encUnary
  have hn := hs.fst'
  have ha := snd encHPSCNFSource encUnary
  have hf := hs.snd'
  have hc := (length (encClause encUnary)).comp hf
  have hrow := unary_div.comp (ha.prod (const 16))
  have hv := unary_div.comp (hrow.prod hc)
  have hj := unary_mod.comp (hrow.prod hc)
  have hclause := listGetDWithInput hf hj []
  let literal := fun i : ℕ => listGetDWithInput hclause (const i) (0, false)
  let label := fun width half : ℕ => unary_le' (const half) (unary_mod.comp (ha.prod (const width)))
  have hb := label 16 8
  have hx := label 8 4
  have hy := label 4 2
  have hz := label 2 1
  have hsat := bool_or.comp
    ((bool_or.comp ((decide_eq' hx (literal 0).snd').prod (decide_eq' hy (literal 1).snd'))).prod
      (decide_eq' hz (literal 2).snd'))
  let agrees := fun i width half : ℕ =>
    bool_or.comp
      ((bool_not.comp (decide_eq' (unary_mod.comp ((literal i).fst'.prod hn)) hv)).prod
        (decide_eq' (label width half) hb))
  have h := bool_and' hsat (bool_and' (bool_and' (agrees 0 8 4) (agrees 1 4 2)) (agrees 2 2 1))
  apply h.of_enc_eq
  intro p
  simp only [frontierConstraintBit, Function.comp_apply]
  rfl

def frontierConstraintTable (source : HPSCNFSource) : List Bool :=
  (List.range (source.1 * source.2.length * 16)).map (frontierConstraintBit source)

theorem frontierConstraintTable_computableInPolyTime :
    ComputableInPolyTime frontierConstraintTable encHPSCNFSource encBits := by
  have hn := fst encUnary (encCNFOver encUnary)
  have hc := (length (encClause encUnary)).comp (snd encUnary (encCNFOver encUnary))
  exact mapToBitsWithInput (unary_range' (unary_mul' (unary_mul' hn hc) (const 16)))
    frontierConstraintBit_computableInPolyTime

theorem frontierConstraintBit_cell (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ [])
    (v : Fin n) (j : Fin φ.length) (b x y z : Bool) :
    let F := hpsTypedFormula n hn φ hne
    let j' : Fin F.clauses.length := ⟨j.val, by simp [F, hpsTypedFormula]⟩
    frontierConstraintBit (n, φ)
      (16 * (v.val * φ.length + j.val) + 8 * (if b then 1 else 0) +
        4 * (if x then 1 else 0) + 2 * (if y then 1 else 0) + (if z then 1 else 0)) =
      decide ((b, (x, y, z)) ∈ Games.ThreeSATReduction.edgeConstraint F v j') := by
  dsimp only
  let F := hpsTypedFormula n hn φ hne
  let j' : Fin F.clauses.length := ⟨j.val, by simp [F, hpsTypedFormula]⟩
  change _ = decide ((b, (x, y, z)) ∈ Games.ThreeSATReduction.edgeConstraint F v j')
  let row := v.val * φ.length + j.val
  let k := 16 * row + 8 * (if b then 1 else 0) + 4 * (if x then 1 else 0) +
    2 * (if y then 1 else 0) + (if z then 1 else 0)
  change frontierConstraintBit (n, φ) k = _
  have hrow : k / 16 = row := by cases b <;> cases x <;> cases y <;> cases z <;> dsimp [k] <;> omega
  have hleft : row / φ.length = v.val := by
    dsimp [row]
    rw [Nat.mul_comm, Nat.mul_add_div (List.length_pos_iff.mpr hne),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hright : row % φ.length = j.val := by
    dsimp [row]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hb : decide (8 ≤ k % 16) = b := by
    cases b <;> cases x <;> cases y <;> cases z <;> simp [k] <;> omega
  have hx : decide (4 ≤ k % 8) = x := by
    cases b <;> cases x <;> cases y <;> cases z <;> simp [k] <;> omega
  have hy : decide (2 ≤ k % 4) = y := by
    cases b <;> cases x <;> cases y <;> cases z <;> simp [k] <;> omega
  have hz : decide (1 ≤ k % 2) = z := by
    cases b <;> cases x <;> cases y <;> cases z <;> simp [k] <;> omega
  have hclause : φ.getD j.val [] = φ[j.val] := List.getD_eq_getElem _ _ j.isLt
  have hget : Games.ThreeSATReduction.getClause F j' = hpsTypedClause n hn φ[j.val] := by
    simp [Games.ThreeSATReduction.getClause, F, j', hpsTypedFormula]
  simp only [frontierConstraintBit, hrow, hleft, hright, hb, hx, hy, hz, hclause]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Games.ThreeSATReduction.edgeConstraint, hget, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hagree (a : Fin n) (label : Bool) :
      (if a = v then label == b else true) = true ↔
        (¬(a.val = v.val) ∨ (label == b) = true) := by
    rw [← Fin.ext_iff]
    by_cases h : a = v <;> simp [h]
  have heval (label polarity : Bool) :
      (label == polarity) = true ↔ (if polarity then label else !label) = true := by
    cases label <;> cases polarity <;> decide
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.or_assoc,
    Games.ThreeSATReduction.satisfiesRaw, Games.ThreeSATReduction.allPositionsMatch]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
  let c := hpsTypedClause n hn φ[j.val]
  exact ((heval x c.lit1.polarity).or
    ((heval y c.lit2.polarity).or (heval z c.lit3.polarity))).and
    ((hagree c.lit1.var x).symm.and
      ((hagree c.lit2.var y).symm.and (hagree c.lit3.var z).symm))

theorem frontierConstraintTable_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) :
    frontierConstraintTable (n, φ) =
      (bundledThreeSATGame (hpsTypedFormula n hn φ hne)
        (by simpa [hpsTypedFormula] using List.length_pos_iff.mpr hne) hn).constraintBits := by
  let F := hpsTypedFormula n hn φ hne
  have hpos : 0 < F.clauses.length := by
    simpa [F, hpsTypedFormula] using List.length_pos_iff.mpr hne
  let G := bundledThreeSATGame F hpos hn
  change frontierConstraintTable (n, φ) = G.constraintBits
  apply List.ext_getElem
  · simp [frontierConstraintTable, UniqueGames.DKKMS.BundledGame.constraintBits,
      G, bundledThreeSATGame, F, hpsTypedFormula]
  · intro i hi hj
    have hi' : i < (n * φ.length) * (2 * 8) := by
      simpa [frontierConstraintTable] using hi
    let a : Fin ((n * φ.length) * (2 * 8)) := ⟨i, hi'⟩
    obtain ⟨⟨row, labels⟩, ha⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨v, j⟩, hrow⟩ := finProdFinEquiv.surjective row
    obtain ⟨⟨left, right⟩, hlabels⟩ := finProdFinEquiv.surjective labels
    obtain ⟨b, rfl⟩ := boolFin2Equiv.surjective left
    obtain ⟨⟨x, y, z⟩, rfl⟩ := boolTripleFin8Equiv.surjective right
    have hindex := congrArg Fin.val ha
    rw [← hrow, ← hlabels, constraintTableIndex_value] at hindex
    change _ = i at hindex
    have hcell := frontierConstraintBit_cell n hn φ hne v j b x y z
    dsimp only at hcell
    rw [hindex] at hcell
    let v' : Fin F.numVars := v
    let j' : Fin F.clauses.length := ⟨j.val, by simp [F, hpsTypedFormula]⟩
    have hv : 0 < F.numVars := hn
    have hbit := bundled_constraintBit_cell F hpos hv v' j' b x y z
    dsimp only at hbit
    have haddr := (constraintTableIndex_value v' j' b x y z).trans
      (show _ = i by simpa [v', j', F, hpsTypedFormula] using hindex)
    rw [haddr] at hbit
    change UniqueGames.DKKMS.bitAt G.constraintBits i = _ at hbit
    simpa [frontierConstraintTable, UniqueGames.DKKMS.bitAt, List.getElem?_eq_getElem hj]
      using hcell.trans hbit.symm

open UniqueGames.DKKMS in
/-- Serialize the 3SAT game directly from the normalized CNF source. -/
def frontierGamePacket (source : HPSCNFSource) : List Bool :=
  wirePair (unary source.1) (wirePair (unary source.2.length)
    (wirePair (unary 2) (wirePair (unary 8)
      (wirePair (frontierIncidenceTable source) (frontierConstraintTable source)))))

open UniqueGames.DKKMS in
theorem frontierGamePacket_computableInPolyTime :
    ComputableInPolyTime frontierGamePacket encHPSCNFSource encBits := by
  have hu : ComputableInPolyTime unary encUnary encBits :=
    of_eq (fun _ => by simp [unary])
  have hn := fst encUnary (encCNFOver encUnary)
  have hc := (length (encClause encUnary)).comp (snd encUnary (encCNFOver encUnary))
  have pair {f g : HPSCNFSource → List Bool}
      (hf : ComputableInPolyTime f encHPSCNFSource encBits)
      (hg : ComputableInPolyTime g encHPSCNFSource encBits) :
      ComputableInPolyTime (fun source => wirePair (f source) (g source))
        encHPSCNFSource encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact pair (hu.comp hn) (pair (hu.comp hc) (pair (const (unary 2)) (pair (const (unary 8))
    (pair frontierIncidenceTable_computableInPolyTime
      frontierConstraintTable_computableInPolyTime))))

theorem frontierGamePacket_eq (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) :
    frontierGamePacket (n, φ) =
      (bundledThreeSATGame (hpsTypedFormula n hn φ hne)
        (by simpa [hpsTypedFormula] using List.length_pos_iff.mpr hne) hn).encode := by
  rw [frontierGamePacket, frontierIncidenceTable_eq n hn φ hne,
    frontierConstraintTable_eq n hn φ hne]
  simp only [UniqueGames.DKKMS.BundledGame.encode, bundledThreeSATGame, hpsTypedFormula,
    List.length_map]

open PCP.Dinur UniqueGames.DKKMS in
theorem frontierGamePacket_mem_iff (n : ℕ) (hn : 0 < n) (φ : CNF ℕ) (hne : φ ≠ []) :
    frontierGamePacket (n, φ) ∈ gameEncodedYesLanguage ↔
      (hpsTypedFormula n hn φ hne).IsSatisfiable := by
  rw [frontierGamePacket_eq n hn φ hne]
  let F := hpsTypedFormula n hn φ hne
  have hc : 0 < F.clauses.length := by
    simpa [F, hpsTypedFormula] using List.length_pos_iff.mpr hne
  have hv : 0 < F.numVars := hn
  let G := bundledThreeSATGame F hc hv
  change (∃ H : BundledGame, H.encode = G.encode ∧ H.Yes 1) ↔ F.IsSatisfiable
  rw [← bundledThreeSATGame_yes_one_iff F hc hv]
  constructor
  · rintro ⟨H, h, hy⟩
    have he := congrArg BundledGame.decode? h
    rw [BundledGame.decode?_encode, BundledGame.decode?_encode] at he
    cases Option.some.inj he
    exact hy
  · exact fun h => ⟨G, rfl, h⟩

def frontierSATToGame (φ : CNF ℕ) : List Bool :=
  if (hpsCNFSource φ).2 = [] then
    frontierGamePacket (1, [[(0, true), (0, true), (0, true)]])
  else if (hpsCNFSource φ).2.any (fun c => decide (c = [])) then []
  else frontierGamePacket (hpsPaddedCNFSource φ)

theorem frontierSATToGame_computableInPolyTime :
    ComputableInPolyTime frontierSATToGame Cslib.Complexity.encCNF encBits := by
  let input := Cslib.Complexity.encCNF
  let clause := encClause encUnary
  have hf := hpsCNFSource_computableInPolyTime.snd'
  have he := decide_eq' hf (const [])
  have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2 = []))
      (encPair input clause) encBool := decide_eq' (snd input clause) (const [])
  have hbad := anyWithInput (test := fun _ c => decide (c = [])) hf htest
  exact (ite' he (const (frontierGamePacket (1, [[(0, true), (0, true), (0, true)]])))
    (ite' hbad (const [])
      (frontierGamePacket_computableInPolyTime.comp hpsPaddedCNFSource_computableInPolyTime))).of_enc_eq
    (fun φ => by simp [frontierSATToGame, Function.comp_apply])

open PCP.Dinur UniqueGames.DKKMS in
theorem frontierSATToGame_mem_iff (φ : CNF ℕ) :
    frontierSATToGame φ ∈ gameEncodedYesLanguage ↔ φ.Satisfiable := by
  by_cases hnil : (hpsCNFSource φ).2 = []
  · rw [frontierSATToGame, ite_eq_left hnil, frontierGamePacket_mem_iff 1 (by decide) _ (by decide)]
    have hsat := (hpsCNFSource_satisfiable_iff φ).mp
      ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
    apply iff_of_true _ hsat
    apply (hpsTypedFormula_satisfiable_iff _ _ _ _ ?_ ?_).mpr
    · exact ⟨fun _ => true, by decide⟩
    · intro c hc
      simp at hc
      subst c
      decide
    · intro c hc l hl
      simp at hc
      subst c
      simp at hl
      subst l
      decide
  · rw [frontierSATToGame, ite_eq_right hnil]
    split
    · rename_i hempty
      apply iff_of_false
      · rintro ⟨G, hG, _⟩
        simp [BundledGame.encode, wirePair] at hG
      · intro hs
        obtain ⟨σ, hσ⟩ := (hpsCNFSource_satisfiable_iff φ).mpr hs
        obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hempty
        have hcempty : c = [] := of_decide_eq_true he
        simpa [hcempty, Clause.eval] using List.all_eq_true.mp hσ c hc
    · rename_i hnone
      have hempty : ∀ c ∈ (hpsCNFSource φ).2, c ≠ [] := fun c hc he =>
        hnone (List.any_eq_true.mpr ⟨c, hc, decide_eq_true he⟩)
      have hn : 0 < (hpsPaddedCNFSource φ).1 := by simp [hpsPaddedCNFSource, hpsCNFSource]
      have hc : (hpsPaddedCNFSource φ).2 ≠ [] := by simpa [hpsPaddedCNFSource] using hnil
      rw [← Prod.eta (hpsPaddedCNFSource φ), frontierGamePacket_mem_iff _ hn _ hc]
      refine (hpsTypedFormula_satisfiable_iff _ _ _ _ ?_ ?_).trans
        (hpsPaddedCNFSource_satisfiable_iff φ)
      · intro c h
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
        exact hpsPadClause_length d (hempty d hd)
      · intro c h l hl
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
        have hin := hpsPadClause_subset d (hpsCNFSource_clause_length φ hd) hl
        exact hpsCNFSource_variable_lt φ (CNF.mem_vars.mpr ⟨d, hd, l.2, hin⟩)

open PCP.Dinur in
theorem gameEncodedYesLanguage_frontierNPComplete :
    Cslib.Complexity.NPComplete encBits gameEncodedYesLanguage :=
  ⟨gameEncodedYesLanguage_mem_frontierNP, Cslib.Complexity.CookLevin.SAT_npHard.trans
    ⟨frontierSATToGame, frontierSATToGame_computableInPolyTime,
      fun φ => (frontierSATToGame_mem_iff φ).symm⟩⟩

end PCP.EncodedLabelCoverGame
