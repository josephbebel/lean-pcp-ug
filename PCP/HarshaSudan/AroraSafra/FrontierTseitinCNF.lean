import PCP.HarshaSudan.AroraSafra.ThreeCNF
import CslibFrontier.Computability.Circuit.Boolean.Tseitin

namespace PCP.HarshaSudan.AroraSafra

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-- The clauses of the native circuit encoding, with its designated output asserted. -/
def frontierCircuitCNF {n : ℕ} (c : Cslib.Circuits.Circuit signature n 1) :=
  tseitinSatCNF [] n c.code.1 (c.outputs 0).toNat

theorem frontierCircuitCNF_length {n : ℕ} (c : Cslib.Circuits.Circuit signature n 1) :
    (frontierCircuitCNF c).length = 3 * c.code.1.length + 1 := by
  simp [frontierCircuitCNF, length_tseitinSatCNF, Nat.add_comm]

theorem frontierCircuitCube_capacity {n k u s : ℕ} (hk : 0 < k)
    (c : Cslib.Circuits.Circuit signature n 1) (hsize : c.code.1.length ≤ s)
    (hgrid : tseitinBound n s ≤ k ^ u) :
    n + c.code.1.length ≤ k ^ u ∧ (frontierCircuitCNF c).length ≤ k ^ (u + 1) := by
  rw [frontierCircuitCNF_length]
  have hroom : k ^ u ≤ k ^ (u + 1) := Nat.pow_le_pow_right hk (Nat.le_succ u)
  unfold tseitinBound at hgrid
  omega

/-- Read a literal at a valid clause index in the native circuit formula. -/
def frontierCircuitCNFLiteral {n : ℕ} (c : Cslib.Circuits.Circuit signature n 1)
    (cl : Fin (frontierCircuitCNF c).length) (j : Fin 3) : ℕ × Bool :=
  (frontierCircuitCNF c)[cl.val][j.val]'(by
    rw [length_of_mem_tseitinSatCNF (List.getElem_mem cl.isLt)]
    exact j.isLt)

/-- Cycle through the native Tseitin clauses when the cube has more points than clauses. -/
def frontierCircuitCNFClauseAtRank {n : ℕ} (c : Cslib.Circuits.Circuit signature n 1)
    (rank : ℕ) : Fin (frontierCircuitCNF c).length :=
  ⟨rank % (frontierCircuitCNF c).length, Nat.mod_lt _ (by
    rw [frontierCircuitCNF_length]
    omega)⟩

theorem frontierCircuitCNFClauseAtRank_val {n : ℕ}
    (c : Cslib.Circuits.Circuit signature n 1) (rank : ℕ) :
    (frontierCircuitCNFClauseAtRank c rank).val = rank % (3 * c.code.1.length + 1) := by
  simp only [frontierCircuitCNFClauseAtRank, frontierCircuitCNF_length]

theorem frontierCircuitCNFClauseAtRank_surjective {n : ℕ}
    (c : Cslib.Circuits.Circuit signature n 1) :
    Function.Surjective (frontierCircuitCNFClauseAtRank c) := by
  intro cl
  exact ⟨cl.val, Fin.ext (Nat.mod_eq_of_lt cl.isLt)⟩

/-- Read the literal selected by a cube rank from the complete native clause list. -/
def frontierCodeLiteralAtRankFromCNF (n : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (rank : ℕ) (j : Fin 3) : ℕ × Bool :=
  let clauses := tseitinSatCNF [] n code.1 (code.2.headD 0)
  ((clauses[rank % clauses.length]?).getD [])[j.val]?.getD (0, false)

theorem getElem?_flatMap_three {α β : Type} (f : α → List β)
    (hlen : ∀ a, (f a).length = 3) (xs : List α) (i : ℕ) (k : Fin 3) :
    (xs.flatMap f)[3 * i + k.val]? = xs[i]?.bind (fun a => (f a)[k.val]?) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a xs =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem?_cons_zero,
        Option.bind]
      rw [List.getElem?_append_left (by rw [hlen]; exact k.isLt)]
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      rw [show 3 * (i + 1) + k.val - 3 = 3 * i + k.val by omega]
      exact ih xs

/-- Read a literal from the selected gate, or from the designated output clause. -/
def frontierCodeLiteralAtRank (n : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (rank : ℕ) (j : Fin 3) : ℕ × Bool :=
  let selected := rank % (3 * code.1.length + 1)
  if selected = 0 then (code.2.headD 0, true)
  else
    let i := (selected - 1) / 3
    let k : Fin 3 := ⟨(selected - 1) % 3, Nat.mod_lt _ (by decide)⟩
    let gate := code.1[i]?.getD (.const false, [])
    (tseitinClause gate.1 (n + i) (gate.2.getD 0 0) (gate.2.getD 1 0) k)[j.val]?.getD (0, false)

theorem frontierCodeLiteralAtRank_spec {n : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (rank : ℕ) (j : Fin 3) :
    frontierCodeLiteralAtRank n code rank j = frontierCodeLiteralAtRankFromCNF n code rank j := by
  symm
  simp only [frontierCodeLiteralAtRank, frontierCodeLiteralAtRankFromCNF,
    length_tseitinSatCNF, List.length_nil, Nat.zero_add,
    Nat.add_comm 1]
  let selected := rank % (3 * code.1.length + 1)
  have hs : selected < 3 * code.1.length + 1 := Nat.mod_lt _ (by omega)
  change (((unitClause (code.2.headD 0, true) :: tseitinCNF n code.1)[selected]?).getD
    [])[j.val]?.getD (0, false) = _
  change _ = if selected = 0 then _ else _
  split
  · rename_i hz
    rw [hz]
    fin_cases j <;> rfl
  · rename_i hz
    let i := (selected - 1) / 3
    let k : Fin 3 := ⟨(selected - 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hi : i < code.1.length := by dsimp [i]; omega
    have hindex : selected = (3 * i + k.val) + 1 := by
      dsimp [i, k]
      omega
    have hcl : (tseitinCNF n code.1)[3 * i + k.val]? =
        some (tseitinClause code.1[i].1 (n+i) (code.1[i].2.getD 0 0)
          (code.1[i].2.getD 1 0) k) := by
      unfold tseitinCNF
      rw [getElem?_flatMap_three _ (fun g => by simp [gateClauses])]
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      generalize hk : k = pos
      fin_cases pos <;> simp [gateClauses]
    have hread : (unitClause (code.2.headD 0, true) :: tseitinCNF n code.1)[selected]? =
        (tseitinCNF n code.1)[3 * i + k.val]? := by
      rw [hindex, List.getElem?_cons_succ]
    rw [hread, hcl]
    change _ = (tseitinClause (code.1[i]?.getD _).1 (n+i)
      ((code.1[i]?.getD _).2.getD 0 0) ((code.1[i]?.getD _).2.getD 1 0) k)[j.val]?.getD _
    rw [List.getElem?_eq_getElem hi]
    rfl

theorem frontierCodeLiteralAtRank_code {n : ℕ}
    (c : Cslib.Circuits.Circuit signature n 1) (rank : ℕ) (j : Fin 3) :
    frontierCodeLiteralAtRank n c.code rank j =
      frontierCircuitCNFLiteral c (frontierCircuitCNFClauseAtRank c rank) j := by
  have hout : c.code.2.headD 0 = (c.outputs 0).toNat := by
    simp [Cslib.Circuits.Circuit.code, List.ofFn_succ]
  simp only [frontierCodeLiteralAtRank_spec, frontierCodeLiteralAtRankFromCNF, hout]
  let cl := frontierCircuitCNFClauseAtRank c rank
  change (((frontierCircuitCNF c)[cl.val]?).getD [])[j.val]?.getD (0, false) =
    frontierCircuitCNFLiteral c cl j
  have hj : j.val < ((frontierCircuitCNF c)[cl.val]'cl.isLt).length := by
    rw [length_of_mem_tseitinSatCNF (List.getElem_mem cl.isLt)]
    exact j.isLt
  simp only [List.getElem?_eq_getElem cl.isLt, Option.getD_some, List.getElem?_eq_getElem hj,
    frontierCircuitCNFLiteral]

theorem frontierCircuitCNFLiteral_wire_lt {n : ℕ} [NeZero n]
    (c : Cslib.Circuits.Circuit signature n 1)
    (cl : Fin (frontierCircuitCNF c).length) (j : Fin 3) :
    (frontierCircuitCNFLiteral c cl j).1 < n + c.code.1.length := by
  let l := frontierCircuitCNFLiteral c cl j
  change l.1 < n + c.code.1.length
  have hl : l ∈ (frontierCircuitCNF c)[cl.val] := List.getElem_mem _
  have hc := List.getElem_mem cl.isLt
  have hv := (Cslib.Circuits.Circuit.isSome_ofCode_iff
    (n := n) (m := 1) (code := c.code)).mp (by simp)
  change _ ∈ unitClause ((c.outputs 0).toNat, true) :: tseitinCNF n c.code.1 at hc
  simp only [List.mem_cons, tseitinCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with hout | ⟨g, hg⟩
  · rw [hout] at hl
    have he : l = ((c.outputs 0).toNat, true) := by simpa [unitClause] using hl
    rw [he]
    exact hv.2.2 _ (by simp [Cslib.Circuits.Circuit.code])
  · simp only [gateClauses, List.mem_ofFn] at hg
    obtain ⟨k, hk⟩ := hg
    rw [← hk] at hl
    obtain ⟨_, hargs⟩ := hv.1.getElem g.val g.isLt
    have harg (i : ℕ) : (c.code.1[g.val].2.getD i 0) < n + g.val := by
      by_cases hi : i < c.code.1[g.val].2.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hargs _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        have := NeZero.pos n
        omega
    have hw := mem_tseitinClause (v := l.1) (s := l.2) hl
    have hglt := g.isLt
    rcases hw with hw | hw | hw
    · omega
    · exact (hw ▸ harg 0).trans (Nat.add_lt_add_left hglt n)
    · exact (hw ▸ harg 1).trans (Nat.add_lt_add_left hglt n)

/-- The native Tseitin formula with variables bounded by the circuit's wire count. -/
def frontierCircuitThreeCNF {n : ℕ} [NeZero n]
    (c : Cslib.Circuits.Circuit signature n 1) :
    ThreeCNF (Fin (n + c.code.1.length)) :=
  ⟨Fin (frontierCircuitCNF c).length, inferInstance,
    fun j cl => ⟨(frontierCircuitCNFLiteral c cl j).1, frontierCircuitCNFLiteral_wire_lt c cl j⟩,
    fun j cl => (frontierCircuitCNFLiteral c cl j).2⟩

/-- Native Tseitin satisfaction is equivalent to acceptance with the same input wires. -/
theorem frontierCircuitThreeCNF_correct {n : ℕ} [NeZero n]
    (c : Cslib.Circuits.Circuit signature n 1) :
    let W := n + c.code.1.length
    let inp := Fin.castAdd c.code.1.length (n := n)
    let Φ := frontierCircuitThreeCNF c
    (∀ α : Fin W → Bool, Φ.Sat α → c.eval interpretation (fun i => α (inp i)) 0 = true) ∧
    (∀ x : Fin n → Bool, c.eval interpretation x 0 = true →
      ∃ α : Fin W → Bool, (∀ i, α (inp i) = x i) ∧ Φ.Sat α) := by
  classical
  let gates := c.code.1
  let W := n + gates.length
  have hn : 0 < n := NeZero.pos n
  have hW : 0 < W := by dsimp [W]; omega
  have hvalid := (Cslib.Circuits.Circuit.isSome_ofCode_iff
    (n := n) (m := 1) (code := c.code)).mp (by simp)
  have hcode : Program.IsCodeFrom signature n 0 gates := hvalid.1
  let o := (c.outputs 0).toNat
  have ho : o < W := by
    simpa [W, gates, o] using hvalid.2.2 _ (by simp [Cslib.Circuits.Circuit.code])
  let formula := frontierCircuitCNF c
  have hlength (cl : Fin formula.length) : formula[cl.val].length = 3 :=
    length_of_mem_tseitinSatCNF (List.getElem_mem cl.isLt)
  let literal (j : Fin 3) (cl : Fin formula.length) : ℕ × Bool :=
    frontierCircuitCNFLiteral c cl j
  let atWire (i : ℕ) : Fin W := ⟨i % W, Nat.mod_lt _ hW⟩
  have hatWire {i : ℕ} (hi : i < W) : (atWire i).val = i := Nat.mod_eq_of_lt hi
  let Φ : ThreeCNF (Fin W) := frontierCircuitThreeCNF c
  have hlitWire (cl : Fin formula.length) (j : Fin 3) :
      atWire (literal j cl).1 = Φ.lit j cl :=
    Fin.ext (Nat.mod_eq_of_lt (frontierCircuitCNFLiteral_wire_lt c cl j))
  let inp : Fin n → Fin W := fun i => ⟨i, by dsimp [W]; omega⟩
  have hin (i : Fin n) : atWire i.val = inp i := Fin.ext (hatWire (inp i).isLt)
  have hsat (α : Fin W → Bool) :
      Φ.Sat α ↔ formula.eval (fun i => α (atWire i)) = true := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h clause hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨j, hj⟩ := h ⟨i, hi⟩
      rw [Clause.eval_eq_true_iff]
      refine ⟨literal j ⟨i, hi⟩, List.getElem_mem _, ?_⟩
      change α (atWire (literal j ⟨i, hi⟩).1) = (literal j ⟨i, hi⟩).2
      rwa [hlitWire]
    · intro h i
      change Fin formula.length at i
      have heval := h _ (List.getElem_mem i.isLt)
      rw [Clause.eval_eq_true_iff] at heval
      obtain ⟨l, hl, he⟩ := heval
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      let pos : Fin 3 := ⟨j, by rwa [hlength i] at hj⟩
      refine ⟨pos, ?_⟩
      change α (Φ.lit pos i) = (literal pos i).2
      exact (congrArg α (hlitWire i pos)).symm.trans he
  refine ⟨?_, ?_⟩
  · intro α h
    obtain ⟨hout, _, hgate⟩ := (eval_tseitinSatCNF_eq_true_iff [] n gates o _).mp ((hsat α).mp h)
    have he := (eval_tseitinCNF_eq_true_iff_evalCode hcode _).mp hgate o ho
    simp only [hin] at he
    rw [c.eval_eq_getD interpretation false]
    exact he.symm.trans hout
  · intro x hx
    let values := evalCode interpretation false (List.ofFn x) gates
    let α : Fin W → Bool := fun i => values.getD i.val false
    have hinput (i : Fin n) : α (inp i) = x i := by
      obtain ⟨tail, htail⟩ := prefix_evalCode interpretation false (List.ofFn x) gates
      have hi : i.val < (List.ofFn x).length := by simpa using i.isLt
      change values.getD i.val false = x i
      rw [show values = List.ofFn x ++ tail from htail.symm,
        List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
      simp
    refine ⟨α, hinput, (hsat α).mpr ?_⟩
    apply (eval_tseitinSatCNF_eq_true_iff [] n gates o _).mpr
    refine ⟨?_, by simp, ?_⟩
    · rw [show α (atWire o) = values.getD o false from congrArg (values.getD · false) (hatWire ho)]
      exact (c.eval_eq_getD interpretation false x 0).symm.trans hx
    · apply (eval_tseitinCNF_eq_true_iff_evalCode hcode _).mpr
      have hbits : (List.ofFn fun i : Fin n => α (atWire i.val)) = List.ofFn x :=
        congrArg List.ofFn (funext fun i => (congrArg α (hin i)).trans (hinput i))
      intro i hi
      rw [hbits]
      exact congrArg (values.getD · false) (hatWire hi)

/-- A Frontier circuit supplies the bounded 3CNF used by the cube proof. -/
theorem exists_threeCNF_of_frontierCircuit {n : ℕ} [NeZero n]
    (c : Cslib.Circuits.Circuit signature n 1) (s : ℕ) (hc : c.size ≤ s) :
    ∃ (W : ℕ) (Φ : ThreeCNF (Fin W)) (_ : Nonempty Φ.Clause) (inp : Fin n → Fin W),
      W ≤ tseitinBound n s ∧ Fintype.card Φ.Clause ≤ tseitinBound n s ∧
      Function.Injective inp ∧
      (∀ α : Fin W → Bool, Φ.Sat α → c.eval interpretation (fun i => α (inp i)) 0 = true) ∧
      (∀ x : Fin n → Bool, c.eval interpretation x 0 = true →
        ∃ α : Fin W → Bool, (∀ i, α (inp i) = x i) ∧ Φ.Sat α) := by
  have hg := c.length_code_fst.trans_le hc
  have hcl := frontierCircuitCNF_length c
  let inp := Fin.castAdd c.code.1.length (n := n)
  refine ⟨_, frontierCircuitThreeCNF c, ⟨⟨0, by
    change 0 < (frontierCircuitCNF c).length
    omega⟩⟩, inp, by unfold tseitinBound; omega, ?_, ?_, frontierCircuitThreeCNF_correct c⟩
  · change Fintype.card (Fin (frontierCircuitCNF c).length) ≤ _
    rw [Fintype.card_fin]
    unfold tseitinBound
    omega
  · intro i j h
    exact Fin.ext (congrArg (fun w : Fin (n + c.code.1.length) => w.val) h)

end PCP.HarshaSudan.AroraSafra
