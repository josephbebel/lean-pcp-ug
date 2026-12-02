import UniqueGames.DKKMS.GameEncoding
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Data.Set.Finite.List

/-! The bit encoding of bundled regular 3-Lin instances. -/

namespace UniqueGames.DKKMS

open scoped BigOperators

/-! ## §1  A concrete encoding of `BundledThreeLin`

The layout mirrors `UniqueGames.DKKMS.BundledGame.encode`: the two sizes in unary, then the
`m * n` incidence table of the variable sets, then the `m`-bit right-hand side vector, everything
separated by `wirePair`.  The decoder re-checks the three regularity conditions — all
decidable over `Fin` — and fails if they do not hold, so `decode?` really is a parser for the *type*
`BundledThreeLin` and not merely for its data fields. -/

namespace BundledThreeLin

/-- The `m * n`-bit incidence table of the variable sets: bit `finProdFinEquiv (e, i)` says
whether variable `i` occurs in equation `e`. -/
def varsBits (I : BundledThreeLin) : List Bool :=
  List.ofFn fun p : Fin (I.m * I.n) =>
    decide ((finProdFinEquiv.symm p).2 ∈ I.inst.vars (finProdFinEquiv.symm p).1)

/-- The `m`-bit table of right-hand sides. -/
def rhsBits (I : BundledThreeLin) : List Bool :=
  List.ofFn fun e : Fin I.m => decide (I.inst.rhs e = 1)

/-- The bit-string encoding of a regular `3`-Lin instance. -/
def encode (I : BundledThreeLin) : List Bool :=
  wirePair (unary I.n) (wirePair (unary I.m) (wirePair I.varsBits I.rhsBits))

/-- Read an incidence cell from the wire encoding. -/
def encodedIncidence (w : List Bool) (e i : ℕ) : Bool :=
  let n := (wirePairPrefix w).length
  let table := wirePairPrefix (wirePairSuffix (wirePairSuffix w))
  table.getD (e * n + i) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedIncidence_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedIncidence (w a) (e a) (i a)) input encBool := by
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have htail := wirePairSuffix_computableInPolyTime.comp
    (wirePairSuffix_computableInPolyTime.comp hw)
  exact bitsGetDWithInput (wirePairPrefix_computableInPolyTime.comp htail)
    (unary_add' (unary_mul' he hn) hi) false

@[simp] theorem encodedIncidence_encode (I : BundledThreeLin) (e : Fin I.m) (i : Fin I.n) :
    encodedIncidence I.encode e i = decide (i ∈ I.inst.vars e) := by
  let k := finProdFinEquiv (e, i)
  have hk : e.val * I.n + i.val = k.val := by
    simp only [k, finProdFinEquiv_apply_val]
    ring
  simp only [encodedIncidence, encode, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    unary, List.length_replicate, hk]
  rw [List.getD_eq_getElem _ _ (by simpa [varsBits] using k.isLt)]
  simp only [varsBits, List.getElem_ofFn]
  have heq : finProdFinEquiv.symm k = (e, i) := Equiv.symm_apply_apply _ _
  exact congrArg (fun p : Fin I.m × Fin I.n => decide (p.2 ∈ I.inst.vars p.1)) heq

/-- Enumerate the variables in an encoded equation in ascending order. -/
def encodedEquationVars (w : List Bool) (e : ℕ) : List ℕ :=
  (List.range (wirePairPrefix w).length).filter (encodedIncidence w e)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedEquationVars_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => encodedEquationVars (w a) (e a)) input (encList encUnary) := by
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have hp := fst input encUnary
  exact filterWithInput (range.comp hn)
    (encodedIncidence_computableInPolyTime (hw.comp hp) (he.comp hp) (snd input encUnary))

theorem encodedEquationVars_encode (I : BundledThreeLin) (e : Fin I.m) :
    encodedEquationVars I.encode e = ((I.inst.vars e).sort (· ≤ ·)).map Fin.val := by
  let indices := (List.finRange I.n).filter fun i => decide (i ∈ I.inst.vars e)
  have hset : indices.toFinset = I.inst.vars e := by
    ext i
    simp [indices]
  have hpair := (Finset.pairwise_sort (Finset.univ : Finset (Fin I.n)) (· ≤ ·))
  rw [Fin.sort_univ] at hpair
  have hsorted : (I.inst.vars e).sort (· ≤ ·) = indices := by
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr (hpair.filter _)
  have hrange : (List.finRange I.n).map Fin.val = List.range I.n := by
    apply List.ext_getElem <;> simp
  simp only [encodedEquationVars, encode, wirePairPrefix_wirePair, unary, List.length_replicate]
  rw [← hrange, hsorted, List.filter_map]
  unfold indices
  congr 1
  apply List.filter_congr
  intro i _
  exact encodedIncidence_encode I e i

/-- Check that the two encoded equations share no variables. -/
def encodedVarsDisjoint (w : List Bool) (e f : ℕ) : Bool :=
  (encodedEquationVars w e).all fun i => !encodedIncidence w f i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedVarsDisjoint_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e f : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => encodedVarsDisjoint (w a) (e a) (f a)) input encBool := by
  have hp := fst input encUnary
  have htest := bool_not.comp
    (encodedIncidence_computableInPolyTime (hw.comp hp) (hf.comp hp) (snd input encUnary))
  exact allWith htest id' (encodedEquationVars_computableInPolyTime hw he)

theorem encodedVarsDisjoint_encode (I : BundledThreeLin) (e f : Fin I.m) :
    encodedVarsDisjoint I.encode e f = true ↔ Disjoint (I.inst.vars e) (I.inst.vars f) := by
  simp only [encodedVarsDisjoint, encodedEquationVars_encode, List.all_eq_true, List.mem_map,
    Finset.mem_sort, forall_exists_index, and_imp, Finset.disjoint_left]
  constructor
  · intro h i hi
    have hf := h i.val i hi rfl
    simpa using hf
  · intro h _ i hi heq
    subst heq
    simpa using h hi

/-- Read the number of equations from the unary header. -/
def encodedEquationCount (w : List Bool) : ℕ :=
  (wirePairPrefix (wirePairSuffix w)).length

@[simp] theorem encodedEquationCount_encode (I : BundledThreeLin) :
    encodedEquationCount I.encode = I.m := by
  simp [encodedEquationCount, encode, unary]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedEquationCount_computableInPolyTime :
    ComputableInPolyTime encodedEquationCount encBits encUnary :=
  length_bits.comp (wirePairPrefix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime)

/-- Test that no equation meets both of the two variable sets. -/
def encodedNoLink (w : List Bool) (e f : ℕ) : Bool :=
  (List.range (encodedEquationCount w)).all fun g =>
    encodedVarsDisjoint w e g || encodedVarsDisjoint w f g

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedNoLink_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e f : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => encodedNoLink (w a) (e a) (f a)) input encBool := by
  have hp := fst input encUnary
  have hg := snd input encUnary
  exact allWith (bool_or'
    (encodedVarsDisjoint_computableInPolyTime (hw.comp hp) (he.comp hp) hg)
    (encodedVarsDisjoint_computableInPolyTime (hw.comp hp) (hf.comp hp) hg))
    id' (range.comp (encodedEquationCount_computableInPolyTime.comp hw))

theorem encodedNoLink_encode (I : BundledThreeLin) (e f : Fin I.m) :
    encodedNoLink I.encode e f = true ↔
      ∀ x ∈ I.inst.vars e, ∀ y ∈ I.inst.vars f, ∀ g : Fin I.m,
        x ∈ I.inst.vars g → y ∈ I.inst.vars g → False := by
  classical
  simp only [encodedNoLink, encodedEquationCount_encode, List.all_eq_true, List.mem_range]
  constructor
  · intro h x hx y hy g hxg hyg
    have hg := h g.val g.isLt
    rw [Bool.or_eq_true, encodedVarsDisjoint_encode, encodedVarsDisjoint_encode] at hg
    exact hg.elim (fun hd => Finset.disjoint_left.mp hd hx hxg)
      (fun hd => Finset.disjoint_left.mp hd hy hyg)
  · intro h g hg
    let j : Fin I.m := ⟨g, hg⟩
    change (encodedVarsDisjoint I.encode e j || encodedVarsDisjoint I.encode f j) = true
    rw [Bool.or_eq_true, encodedVarsDisjoint_encode, encodedVarsDisjoint_encode]
    by_cases he : Disjoint (I.inst.vars e) (I.inst.vars j)
    · exact Or.inl he
    · right
      simp only [Finset.disjoint_left, not_forall, not_not] at he
      obtain ⟨x, hx, hxj⟩ := he
      apply Finset.disjoint_left.mpr
      intro y hy hyj
      exact h x hx y hy j hxj hyj

/-- Enumerate increasing tuples by prepending a smaller equation to each shorter tuple. -/
def increasingEquationTuples (count : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (increasingEquationTuples count k).flatMap fun tail =>
      (List.range (tail.head?.getD count)).map fun e => e :: tail

theorem mem_increasingEquationTuples (count k : ℕ) (es : List ℕ) :
    es ∈ increasingEquationTuples count k ↔
      es.length = k ∧ es.Pairwise (· < ·) ∧ ∀ e ∈ es, e < count := by
  induction k generalizing es with
  | zero =>
    cases es <;> simp [increasingEquationTuples]
  | succ k ih =>
    cases es with
    | nil => simp [increasingEquationTuples]
    | cons e es =>
      simp only [increasingEquationTuples, List.mem_flatMap, List.mem_map, List.mem_range,
        List.cons.injEq, exists_eq_right, List.length_cons, Nat.succ.injEq,
        List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨tail, ht, j, hj, rfl, rfl⟩
        obtain ⟨hlen, hsorted, hbound⟩ := (ih tail).mp ht
        refine ⟨hlen, ⟨?_, hsorted⟩, ?_, hbound⟩
        · cases tail with
          | nil => simp
          | cons x xs =>
            intro y hy
            have hjx : j < x := hj
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hjx
            · exact hjx.trans ((List.pairwise_cons.mp hsorted).1 _ hy)
        · cases tail with
          | nil => exact hj
          | cons x xs => exact (show j < x from hj).trans (hbound x (by simp))
      · rintro ⟨hlen, ⟨hfirst, hsorted⟩, he, hbound⟩
        refine ⟨es, (ih es).mpr ⟨hlen, hsorted, hbound⟩, e, ?_, rfl, rfl⟩
        cases es with
        | nil => exact he
        | cons x xs => exact hfirst x (by simp)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem increasingEquationTuples_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun count => increasingEquationTuples count k) encUnary
      (encList (encList encUnary)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let tuple := encList encUnary
    let input := encPair encUnary tuple
    have ht := snd encUnary tuple
    have hhead := optionGetDWithInput ((head? encUnary).comp ht) (fst encUnary tuple)
    have hcons := (cons encUnary).comp
      ((snd input encUnary).prod (ht.comp (fst input encUnary)))
    exact flatMapWithInput ih (mapWithInput (range.comp hhead) hcons)

theorem increasingEquationTuples_nodup (count k : ℕ) :
    (increasingEquationTuples count k).Nodup := by
  induction k with
  | zero => simp [increasingEquationTuples]
  | succ k ih =>
    rw [increasingEquationTuples, List.nodup_flatMap]
    refine ⟨fun tail _ => (List.nodup_range).map (fun _ _ h => (List.cons.inj h).1), ?_⟩
    refine ih.imp fun {xs ys} hne row hx hy => ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hy
    exact hne (List.cons.inj hy).2.symm

/-- Check both legitimacy conditions for a tuple of encoded equations. -/
def encodedLegitTuple (w : List Bool) (es : List ℕ) : Bool :=
  es.all fun e => es.all fun f =>
    (e == f) || (encodedVarsDisjoint w e f && encodedNoLink w e f)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedLegitTuple_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List ℕ => encodedLegitTuple p.1 p.2)
      (encPair encBits (encList encUnary)) encBool := by
  let input := encPair encBits (encList encUnary)
  let row := encPair input encUnary
  have hp := fst input encUnary
  have hrow := fst row encUnary
  have hw := (fst encBits (encList encUnary)).comp (hp.comp hrow)
  have he := (snd input encUnary).comp hrow
  have hf := snd row encUnary
  have htest := bool_or' (unary_beq' he hf) (bool_and'
    (encodedVarsDisjoint_computableInPolyTime hw he hf)
    (encodedNoLink_computableInPolyTime hw he hf))
  have hes := snd encBits (encList encUnary)
  exact allWith (allWith htest id' (hes.comp hp)) id' hes

/-- Enumerate the legitimate tuples used to form the reduction's left vertices. -/
def encodedLegitTuples (k : ℕ) (w : List Bool) : List (List ℕ) :=
  (increasingEquationTuples (encodedEquationCount w) k).filter (encodedLegitTuple w)

theorem encodedLegitTuples_nodup (k : ℕ) (w : List Bool) :
    (encodedLegitTuples k w).Nodup :=
  (increasingEquationTuples_nodup (encodedEquationCount w) k).filter _

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedLegitTuples_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (encodedLegitTuples k) encBits (encList (encList encUnary)) :=
  filterWithInput
    ((increasingEquationTuples_computableInPolyTime k).comp encodedEquationCount_computableInPolyTime)
    encodedLegitTuple_computableInPolyTime

/-- Read a left-vertex tuple from its row index. -/
def encodedLegitTupleAt (k : ℕ) (w : List Bool) (i : ℕ) : List ℕ :=
  (encodedLegitTuples k w).getD i []

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedLegitTupleAt_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k : ℕ) {w : A → List Bool} {i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedLegitTupleAt k (w a) (i a)) input
      (encList encUnary) :=
  optionGetDWithInput (getElem? (encA := encList encUnary)
    ((encodedLegitTuples_computableInPolyTime k).comp hw) hi) (const [])

/-- List the support variables of a tuple in ascending order. -/
def encodedTupleSupport (w : List Bool) (es : List ℕ) : List ℕ :=
  (List.range (wirePairPrefix w).length).filter fun i => es.any fun e => encodedIncidence w e i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedTupleSupport_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {es : A → List ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hes : ComputableInPolyTime es input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedTupleSupport (w a) (es a)) input (encList encUnary) := by
  let row := encPair input encUnary
  have hp := fst input encUnary
  have hr := fst row encUnary
  have htest := encodedIncidence_computableInPolyTime (hw.comp (hp.comp hr))
    (snd row encUnary) ((snd input encUnary).comp hr)
  have hsome := anyWith htest id' (hes.comp hp)
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  exact filterWithInput (range.comp hn) hsome

theorem mem_encodedTupleSupport_encode (I : BundledThreeLin) (U : Finset (Fin I.m))
    (i : Fin I.n) :
    i.val ∈ encodedTupleSupport I.encode ((U.sort (· ≤ ·)).map Fin.val) ↔
      ∃ e ∈ U, i ∈ I.inst.vars e := by
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  simp [encodedTupleSupport, hn, i.isLt, List.any_map, List.any_eq_true, Finset.mem_sort]

/-- Enumerate the equations containing a variable in ascending equation order. -/
def encodedIncidentEquations (w : List Bool) (i : ℕ) : List ℕ :=
  (List.range (encodedEquationCount w)).filter fun e => encodedIncidence w e i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedIncidentEquations_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedIncidentEquations (w a) (i a)) input
      (encList encUnary) := by
  have hp := fst input encUnary
  exact filterWithInput (range.comp (encodedEquationCount_computableInPolyTime.comp hw))
    (encodedIncidence_computableInPolyTime (hw.comp hp) (snd input encUnary) (hi.comp hp))

theorem encodedIncidentEquations_encode (I : BundledThreeLin) (i : Fin I.n) :
    encodedIncidentEquations I.encode i =
      (((Finset.univ : Finset (Fin I.m)).filter fun e => i ∈ I.inst.vars e).sort (· ≤ ·)).map
        Fin.val := by
  let indices := (List.finRange I.m).filter fun e => decide (i ∈ I.inst.vars e)
  have hset : indices.toFinset = Finset.univ.filter (fun e => i ∈ I.inst.vars e) := by
    ext e
    simp [indices]
  have hpair := (Finset.pairwise_sort (Finset.univ : Finset (Fin I.m)) (· ≤ ·))
  rw [Fin.sort_univ] at hpair
  have hsorted : (Finset.univ.filter fun e => i ∈ I.inst.vars e).sort (· ≤ ·) = indices := by
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr (hpair.filter _)
  have hrange : (List.finRange I.m).map Fin.val = List.range I.m := by
    apply List.ext_getElem <;> simp
  simp only [encodedIncidentEquations, encodedEquationCount_encode]
  rw [← hrange, hsorted, List.filter_map]
  unfold indices
  congr 1
  apply List.filter_congr
  intro e _
  exact encodedIncidence_encode I e i

/-- Read the right-hand-side bit of an equation. -/
def encodedRhs (w : List Bool) (e : ℕ) : Bool :=
  (wirePairSuffix (wirePairSuffix (wirePairSuffix w))).getD e false

@[simp] theorem encodedRhs_encode (I : BundledThreeLin) (e : Fin I.m) :
    encodedRhs I.encode e = decide (I.inst.rhs e = 1) := by
  simp only [encodedRhs, encode, wirePairSuffix_wirePair]
  rw [List.getD_eq_getElem _ _ (by simp [rhsBits])]
  simp [rhsBits]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodedRhs_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => encodedRhs (w a) (e a)) input encBool := by
  have hs := wirePairSuffix_computableInPolyTime
  exact bitsGetDWithInput (hs.comp (hs.comp (hs.comp hw))) he false

/-- The variable sets read back out of a bit table. -/
def decodeVars (n m : ℕ) (vb : List Bool) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => bitAt vb (finProdFinEquiv (e, i)) = true

/-- The right-hand sides read back out of a bit table. -/
def decodeRhs (m : ℕ) (rb : List Bool) (e : Fin m) : Boolean.F2 :=
  if bitAt rb (e : ℕ) = true then 1 else 0

/-- Two bundled instances with the same sizes and the same two tables are equal: the remaining
fields are proofs. -/
theorem ext' {n m : ℕ} {v₁ v₂ : Fin m → Finset (Fin n)} {r₁ r₂ : Fin m → Boolean.F2}
    {c₁ : ∀ e, (v₁ e).card = 3} {c₂ : ∀ e, (v₂ e).card = 3}
    {g₁ : ThreeLin.IsRegular (⟨v₁, c₁, r₁⟩ : ThreeLin (Fin n) (Fin m))}
    {g₂ : ThreeLin.IsRegular (⟨v₂, c₂, r₂⟩ : ThreeLin (Fin n) (Fin m))}
    (hv : v₁ = v₂) (hr : r₁ = r₂) :
    (⟨n, m, ⟨v₁, c₁, r₁⟩, g₁⟩ : BundledThreeLin) = ⟨n, m, ⟨v₂, c₂, r₂⟩, g₂⟩ := by
  subst hv; subst hr; rfl

/-- Reassemble an instance from decoded sizes and tables.  Fails unless the decoded tables really
present a regular instance: every equation on exactly three variables, two distinct equations
sharing at most one, every variable in exactly five. -/
def build (n m : ℕ) (vb rb : List Bool) : Option BundledThreeLin :=
  if h : (∀ e : Fin m, (decodeVars n m vb e).card = 3) ∧
      (∀ e e' : Fin m, e ≠ e' → (decodeVars n m vb e ∩ decodeVars n m vb e').card ≤ 1) ∧
      (∀ i : Fin n, (Finset.univ.filter fun e : Fin m => i ∈ decodeVars n m vb e).card = 5) then
    some
      { n := n, m := m
        inst := { vars := decodeVars n m vb, card_vars := h.1, rhs := decodeRhs m rb }
        regular := ⟨h.2.1, h.2.2⟩ }
  else none

/-- The decoder: parse the three `wirePair`s, then `build`. -/
def decode? (l : List Bool) : Option BundledThreeLin :=
  match decodeWirePair? l with
  | none => none
  | some (a, r₁) =>
    match decodeWirePair? r₁ with
    | none => none
    | some (b, r₂) =>
      match decodeWirePair? r₂ with
      | none => none
      | some (vb, rb) => build a.length b.length vb rb

theorem decodeVars_varsBits (I : BundledThreeLin) :
    decodeVars I.n I.m I.varsBits = I.inst.vars := by
  funext e
  ext i
  simp only [decodeVars, varsBits, Finset.mem_filter, Finset.mem_univ, true_and, bitAt_ofFn,
    Equiv.symm_apply_apply, decide_eq_true_eq]

theorem decodeRhs_rhsBits (I : BundledThreeLin) :
    decodeRhs I.m I.rhsBits = I.inst.rhs := by
  funext e
  have hbit : bitAt I.rhsBits (e : ℕ) = decide (I.inst.rhs e = 1) := by
    exact bitAt_ofFn (fun e : Fin I.m => decide (I.inst.rhs e = 1)) e
  rw [decodeRhs, hbit]
  have h : ∀ a : Boolean.F2, (if decide (a = 1) = true then (1 : Boolean.F2) else 0)
      = a := by decide
  exact h _

theorem build_encode (I : BundledThreeLin) :
    build I.n I.m I.varsBits I.rhsBits = some I := by
  have hv := decodeVars_varsBits I
  have hr := decodeRhs_rhsBits I
  have hcond : (∀ e : Fin I.m, (decodeVars I.n I.m I.varsBits e).card = 3) ∧
      (∀ e e' : Fin I.m, e ≠ e' →
        (decodeVars I.n I.m I.varsBits e ∩ decodeVars I.n I.m I.varsBits e').card ≤ 1) ∧
      (∀ i : Fin I.n,
        (Finset.univ.filter fun e : Fin I.m => i ∈ decodeVars I.n I.m I.varsBits e).card = 5) := by
    rw [hv]
    exact ⟨I.inst.card_vars, I.regular.thin, I.regular.degree⟩
  rw [build, dite_eq_left hcond]
  exact congrArg some (ext' hv hr)

/-- **Round trip.** -/
theorem decode?_encode (I : BundledThreeLin) : decode? I.encode = some I := by
  have h : decode? I.encode = build I.n I.m I.varsBits I.rhsBits := by
    simp [decode?, encode]
  rw [h, build_encode]

end BundledThreeLin

/-- **The concrete instance encoding of `BundledThreeLin`.**  Theorem B has to be stated at a
*specific* encoding. -/
def bundledThreeLinEncoding : InstanceEncoding BundledThreeLin where
  encode := BundledThreeLin.encode
  decode? := BundledThreeLin.decode?
  decode?_encode := BundledThreeLin.decode?_encode

/-! ## Encoding sizes -/

/-- **The exact length of an encoded instance.**  A proved size formula, not an `O(·)`: the input
length of the machine Theorem B has to build is `2n + 3m + 2mn + 6`.

`wirePair` costs `2·|x| + 2 + |y|` (`wirePair_length`), the two sizes are unary, the incidence
table is `m·n` bits and the right-hand sides `m`. -/
theorem BundledThreeLin.encode_length (I : BundledThreeLin) :
    I.encode.length = 2 * I.n + 3 * I.m + 2 * (I.m * I.n) + 6 := by
  simp only [BundledThreeLin.encode, wirePair_length, length_unary, BundledThreeLin.varsBits,
    BundledThreeLin.rhsBits, List.length_ofFn]
  ring

/-- **Regularity forces `3m = 5n`.**  Counting variable–equation incidences two ways: every
equation has exactly three variables and every variable lies in exactly five equations.

Consequences for the reduction.  The equation count of a regular instance is *determined* by its
variable count, so `BundledThreeLin.encode_length` is a function of `n` alone, and the size-failure
part of the degenerate branch — where `I.n < k ^ 3` — meets only instances of bounded encoded
length, hence (`encode` being injective) only **finitely many** instances at fixed `k`.  That
matters because `Complexity.ite_mem_finset_mem_FP` puts every function supported on a finite set
of strings in `Complexity.FP`. -/
theorem three_mul_m_eq_five_mul_n (I : BundledThreeLin) : 3 * I.m = 5 * I.n := by
  classical
  have key : ∑ e : Fin I.m, (I.inst.vars e).card
      = ∑ i : Fin I.n, (Finset.univ.filter fun e : Fin I.m => i ∈ I.inst.vars e).card := by
    have hL : ∀ e : Fin I.m, (I.inst.vars e).card
        = ∑ i : Fin I.n, if i ∈ I.inst.vars e then 1 else 0 := by
      intro e
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
    have hR : ∀ i : Fin I.n, (Finset.univ.filter fun e : Fin I.m => i ∈ I.inst.vars e).card
        = ∑ e : Fin I.m, if i ∈ I.inst.vars e then 1 else 0 := by
      intro i
      rw [Finset.card_filter]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun e _ => I.inst.card_vars e),
    Finset.sum_congr rfl (fun i _ => I.regular.degree i)] at key
  simpa [mul_comm] using key

/-- Regularity turns a bound on the variable count into a bound on the encoded length. -/
theorem BundledThreeLin.encode_length_le (I : BundledThreeLin) {N : ℕ} (hn : I.n < N) :
    I.encode.length ≤ 8 * N + 4 * (N * N) + 6 := by
  have h3 := three_mul_m_eq_five_mul_n I
  have hm : I.m ≤ 2 * N := by omega
  have hmn : I.m * I.n ≤ 2 * (N * N) := by
    calc I.m * I.n ≤ (2 * N) * N := Nat.mul_le_mul hm hn.le
      _ = 2 * (N * N) := by ring
  rw [BundledThreeLin.encode_length]
  omega

/-- **Only finitely many regular instances have fewer than `N` variables.**

`3m = 5n` bounds the equation count, hence the encoded length, and `encode` is injective, so the
set injects into the finite set of bit strings of bounded length.

This is what makes the *degenerate* branch of the reduction affordable.  That branch (in
`UniqueGames.DKKMS.TheoremB.RationalWeights`) reads
`if NonDegenerate k I then … else if Gap3LinYes ε₀ I then … else …`, so the map **decides the
source promise**, a `2 ^ n` search.  `NonDegenerate k I` fails only when `I.n < k ^ 3` or no
legitimate `k`-tuple exists; on the first of those the search is over at most `2 ^ (k ^ 3)`
assignments, a constant, and the whole branch touches finitely many instances — which is exactly
the hypothesis of `Complexity.ite_mem_finset_mem_FP`.

Section §4.1 proves that `241*k ≤ I.m` supplies a legitimate tuple. For `13 ≤ k`,
regularity and `k^3 ≤ I.n` imply this inequality, so failure of `NonDegenerate`
is equivalent to `I.n < k^3` and the entire degenerate branch is finite. -/
theorem finite_setOf_n_lt (N : ℕ) : {I : BundledThreeLin | I.n < N}.Finite := by
  refine Set.Finite.of_finite_image ?_
    (fun I _ J _ h => bundledThreeLinEncoding.encode_injective h)
  refine Set.Finite.subset (List.finite_length_le Bool (8 * N + 4 * (N * N) + 6)) ?_
  rintro l ⟨I, hI, rfl⟩
  exact BundledThreeLin.encode_length_le I hI

end UniqueGames.DKKMS
