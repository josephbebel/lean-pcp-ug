import UniqueGames.DKKMS.ThreeLinEncoding
import UniqueGames.DKKMS.Reduction.Vertices
import UniqueGames.DKKMS.Reduction.Weight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

namespace UniqueGames.DKKMS.TheoremB

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open BundledThreeLin

/-- Enumerate right vertices as increasing variable lists of size at most `3k`. -/
def encodedRightVertices (k : ℕ) (w : List Bool) : List (List ℕ) :=
  (List.range (3 * k + 1)).flatMap fun size =>
    increasingEquationTuples (wirePairPrefix w).length size

theorem encodedRightVertices_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (encodedRightVertices k) encBits (encList (encList encUnary)) := by
  have hn := length_bits.comp wirePairPrefix_computableInPolyTime
  exact flatMapConst (List.range (3 * k + 1)) fun size _ =>
    (increasingEquationTuples_computableInPolyTime size).comp hn

theorem mem_encodedRightVertices (I : BundledThreeLin) (k : ℕ) (vs : List ℕ) :
    vs ∈ encodedRightVertices k I.encode ↔
      vs.length ≤ 3 * k ∧ vs.Pairwise (· < ·) ∧ ∀ v ∈ vs, v < I.n := by
  simp [encodedRightVertices, encode, unary, List.mem_flatMap,
    mem_increasingEquationTuples]

theorem mem_encodedRightVertices_sort (I : BundledThreeLin) (k : ℕ) (V : Finset (Fin I.n)) :
    (V.sort (· ≤ ·)).map Fin.val ∈ encodedRightVertices k I.encode ↔
      V ∈ ThreeLin.varSets (Fin I.n) k := by
  rw [mem_encodedRightVertices, ThreeLin.mem_varSets, List.length_map, Finset.length_sort]
  have hsorted : ((V.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (Finset.sortedLT_sort V).pairwise
  simp [hsorted]

theorem mem_encodedRightVertices_iff (I : BundledThreeLin) (k : ℕ) (vs : List ℕ) :
    vs ∈ encodedRightVertices k I.encode ↔
      ∃ V ∈ ThreeLin.varSets (Fin I.n) k, vs = (V.sort (· ≤ ·)).map Fin.val := by
  constructor
  · intro h
    obtain ⟨_, hpair, hbound⟩ := (mem_encodedRightVertices I k vs).mp h
    let indices := vs.pmap (fun i hi => (⟨i, hi⟩ : Fin I.n)) hbound
    have hmap : indices.map Fin.val = vs := by
      simp [indices, List.map_pmap, List.pmap_eq_map]
    have hvals : (indices.map Fin.val).Pairwise (· < ·) := hmap.symm ▸ hpair
    have hp : indices.Pairwise (· < ·) :=
      (List.pairwise_map (f := Fin.val) (R := (· < ·))).mp hvals
    have hs : indices.toFinset.sort (· ≤ ·) = indices :=
      (List.toFinset_sort (· ≤ ·) (hp.imp ne_of_lt)).mpr (hp.imp le_of_lt)
    have he : vs = (indices.toFinset.sort (· ≤ ·)).map Fin.val := by rw [hs, hmap]
    exact ⟨_, (mem_encodedRightVertices_sort I k _).mp (he ▸ h), he⟩
  · rintro ⟨V, hv, rfl⟩
    exact (mem_encodedRightVertices_sort I k V).mpr hv

theorem encodedRightVertices_nodup (k : ℕ) (w : List Bool) :
    (encodedRightVertices k w).Nodup := by
  unfold encodedRightVertices
  rw [List.nodup_flatMap]
  refine ⟨fun size _ => increasingEquationTuples_nodup _ size, ?_⟩
  refine List.nodup_range.imp fun {a b} hne vs ha hb => ?_
  have hla := ((mem_increasingEquationTuples _ a vs).mp ha).1
  have hlb := ((mem_increasingEquationTuples _ b vs).mp hb).1
  exact hne (hla.symm.trans hlb)

/-- Read the variable set assigned to a right-vertex index. -/
def encodedRightVertexAt (k : ℕ) (w : List Bool) (i : ℕ) : List ℕ :=
  (encodedRightVertices k w).getD i []

theorem encodedRightVertexAt_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k : ℕ) {w : A → List Bool} {i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedRightVertexAt k (w a) (i a))
      input (encList encUnary) :=
  optionGetDWithInput (getElem? (encA := encList encUnary)
    ((encodedRightVertices_computableInPolyTime k).comp hw) hi) (const [])

/-- The right-vertex numbering induced by the Frontier table. -/
noncomputable def encodedRightVertexNumbering (I : BundledThreeLin) (k : ℕ) :
    {f : ↥(ThreeLin.varSets (Fin I.n) k) ≃ Fin (encodedRightVertices k I.encode).length //
      ∀ V, encodedRightVertexAt k I.encode (f V) = (V.val.sort (· ≤ ·)).map Fin.val} := by
  let rows := encodedRightVertices k I.encode
  let toRow : ↥(ThreeLin.varSets (Fin I.n) k) → {vs // vs ∈ rows} :=
    fun V => ⟨(V.val.sort (· ≤ ·)).map Fin.val, (mem_encodedRightVertices_sort I k V).mpr V.prop⟩
  have hto : Function.Bijective toRow := by
    constructor
    · intro U V h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      change (U.val.sort (· ≤ ·)).map Fin.val = (V.val.sort (· ≤ ·)).map Fin.val at he
      have hs := List.map_injective_iff.mpr Fin.val_injective he
      ext i
      rw [← Finset.mem_sort (· ≤ ·), hs, Finset.mem_sort]
    · intro vs
      obtain ⟨V, hV, he⟩ := (mem_encodedRightVertices_iff I k vs).mp vs.prop
      exact ⟨⟨V, hV⟩, Subtype.ext he.symm⟩
  let getRow : Fin rows.length → {vs // vs ∈ rows} :=
    fun i => ⟨rows.get i, List.get_mem _ _⟩
  have hget : Function.Bijective getRow := by
    constructor
    · intro i j h
      exact (encodedRightVertices_nodup k I.encode).injective_get (congrArg Subtype.val h)
    · intro vs
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp vs.prop
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective getRow hget
  refine ⟨(Equiv.ofBijective toRow hto).trans e.symm, fun V => ?_⟩
  change rows.getD (e.symm (toRow V)).val [] = (toRow V).val
  rw [List.getD_eq_getElem _ _ (e.symm (toRow V)).isLt]
  exact congrArg Subtype.val (e.apply_symm_apply (toRow V))

noncomputable def encodedRightVertexEquiv (I : BundledThreeLin) (k : ℕ) :
    ↥(ThreeLin.varSets (Fin I.n) k) ≃ Fin (encodedRightVertices k I.encode).length :=
  (encodedRightVertexNumbering I k).val

/-- Decode one restriction digit, with zero keeping the entire equation. -/
def encodedKeptVariables (w : List Bool) (e choice : ℕ) : List ℕ :=
  let vars := encodedEquationVars w e
  if choice == 0 then vars
  else (vars[choice - 1]?).toList

theorem encodedKeptVariables_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {e choice : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encUnary)
    (hc : ComputableInPolyTime choice input encUnary) :
    ComputableInPolyTime (fun a => encodedKeptVariables (w a) (e a) (choice a))
      input (encList encUnary) := by
  have hv := encodedEquationVars_computableInPolyTime hw he
  have hlookup := getElem? (encA := encUnary) hv (unary_sub' hc (const 1))
  have hlist := (ComputableInDegree.optionToList encUnary).computableInPolyTime.comp hlookup
  exact (unary_beq' hc (const 0)).ite' hv hlist

@[simp] theorem encodedKeptVariables_zero (I : BundledThreeLin) (e : Fin I.m) :
    encodedKeptVariables I.encode e 0 = ((I.inst.vars e).sort (· ≤ ·)).map Fin.val := by
  simp [encodedKeptVariables, encodedEquationVars_encode]

theorem encodedKeptVariables_succ (I : BundledThreeLin) (e : Fin I.m)
    (i : Fin (I.inst.vars e).card) :
    encodedKeptVariables I.encode e (i.val + 1) =
      [(I.inst.vars e).orderEmbOfFin rfl i |>.val] := by
  have hi : i.val < (encodedEquationVars I.encode e).length := by
    simp [encodedEquationVars_encode]
  have hchoice : (i.val + 1 == 0) = false := by simp
  simp only [encodedKeptVariables, hchoice, Bool.false_eq_true, ite_false, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hi, Option.toList_some]
  simp [encodedEquationVars_encode, Finset.orderEmbOfFin_apply]

/-- Decode a base-four choice in the restriction's mathematical representation. -/
def restrictionChoice (I : BundledThreeLin) (e : Fin I.m) (d : Fin 4) : Option (Fin I.n) :=
  if h : d.val = 0 then none
  else some ((I.inst.vars e).orderEmbOfFin rfl ⟨d.val - 1, by
    rw [I.inst.card_vars]
    have := d.isLt
    omega⟩)

theorem restrictionChoice_valid (I : BundledThreeLin) (e : Fin I.m) (d : Fin 4)
    (v : Fin I.n) (h : restrictionChoice I e d = some v) : v ∈ I.inst.vars e := by
  unfold restrictionChoice at h
  split at h
  · contradiction
  · injection h with hv
    rw [← hv]
    exact Finset.orderEmbOfFin_mem _ _ _

theorem mem_encodedKeptVariables_encode (I : BundledThreeLin) (e : Fin I.m) (d : Fin 4)
    (v : Fin I.n) :
    v.val ∈ encodedKeptVariables I.encode e d ↔
      v ∈ ThreeLin.keptVars I.inst (fun _ => restrictionChoice I e d) e := by
  unfold restrictionChoice
  split
  · rename_i hd
    simp [hd, Finset.mem_sort, Fin.val_inj]
  · rename_i hd
    have hi : d.val - 1 < (I.inst.vars e).card := by
      rw [I.inst.card_vars]
      have := d.isLt
      omega
    let j : Fin (I.inst.vars e).card := ⟨d.val - 1, hi⟩
    have hj : d.val = j.val + 1 := by
      dsimp [j]
      omega
    conv_lhs => rw [hj, encodedKeptVariables_succ I e j]
    simp [j, Fin.val_inj]

/-- Form the sorted right vertex of a restricted equation tuple. -/
def encodedRestrictedVariables (w : List Bool) (es choices : List ℕ) : List ℕ :=
  let kept := (es.zip choices).flatMap fun p => encodedKeptVariables w p.1 p.2
  (List.range (wirePairPrefix w).length).filter fun i => kept.any (· == i)

theorem encodedRestrictedVariables_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {es choices : A → List ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary))
    (hc : ComputableInPolyTime choices input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedRestrictedVariables (w a) (es a) (choices a))
      input (encList encUnary) := by
  let digit := encPair encUnary encUnary
  have hz := (zip encUnary encUnary).comp (he.prod hc)
  have hp := fst input digit
  have hd := snd input digit
  have hkept := flatMapWithInput (f := fun a (p : ℕ × ℕ) => encodedKeptVariables (w a) p.1 p.2) hz
    (encodedKeptVariables_computableInPolyTime (hw.comp hp) hd.fst' hd.snd')
  let cell := encPair input encUnary
  have hi := (snd input encUnary).comp (fst cell encUnary)
  have htest := unary_beq' (snd cell encUnary) hi
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  exact filterWithInput (range.comp hn)
    (anyWith htest id' (hkept.comp (fst input encUnary)))

theorem mem_encodedRestrictedVariables (w : List Bool) (es choices : List ℕ) (i : ℕ) :
    i ∈ encodedRestrictedVariables w es choices ↔
      i < (wirePairPrefix w).length ∧
        ∃ p ∈ es.zip choices, i ∈ encodedKeptVariables w p.1 p.2 := by
  simp [encodedRestrictedVariables, List.any_eq_true]

theorem encodedRestrictedVariables_encode (I : BundledThreeLin) (U : Finset (Fin I.m))
    (digits : Fin I.m → Fin 4) :
    encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val)
        ((U.sort (· ≤ ·)).map fun e => (digits e).val) =
      ((ThreeLin.restrictVars I.inst U fun e => restrictionChoice I e (digits e)).sort
        (· ≤ ·)).map Fin.val := by
  let V := ThreeLin.restrictVars I.inst U fun e => restrictionChoice I e (digits e)
  change _ = (V.sort (· ≤ ·)).map Fin.val
  have hleft : (encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val)
        ((U.sort (· ≤ ·)).map fun e => (digits e).val)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hright : ((V.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (Finset.sortedLT_sort V).pairwise
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hleft.imp le_of_lt) (hright.imp le_of_lt) ?_
  apply (List.perm_ext_iff_of_nodup (hleft.imp ne_of_lt) (hright.imp ne_of_lt)).mpr
  intro i
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  rw [mem_encodedRestrictedVariables, hn, List.zip_map']
  by_cases hi : i < I.n
  · let v : Fin I.n := ⟨i, hi⟩
    change (v.val < I.n ∧ _) ↔ v.val ∈ _
    simp only [v.isLt, true_and, Finset.mem_sort, List.mem_map, Fin.val_inj, exists_eq_right]
    change _ ↔ v ∈ ThreeLin.restrictVars I.inst U _
    rw [ThreeLin.mem_restrictVars]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
      exact ⟨e, he, (mem_encodedKeptVariables_encode I e (digits e) v).mp hv⟩
    · rintro ⟨e, he, hv⟩
      exact ⟨_, ⟨e, he, rfl⟩, (mem_encodedKeptVariables_encode I e (digits e) v).mpr hv⟩
  · simp only [hi, false_and, List.mem_map, Finset.mem_sort, false_iff]
    rintro ⟨v, _, rfl⟩
    exact hi v.isLt

/-- Find the index of a sorted right-vertex row, with the table length as the missing value. -/
def encodedRightVertexIndex (k : ℕ) (w : List Bool) (vs : List ℕ) : ℕ :=
  let rows := encodedRightVertices k w
  (((rows.zipIdx.find? fun row => row.1 == vs)).getD ([], rows.length)).2

theorem encodedRightVertexIndex_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k : ℕ) {w : A → List Bool} {vs : A → List ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hv : ComputableInPolyTime vs input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedRightVertexIndex k (w a) (vs a)) input encUnary := by
  let row := encList encUnary
  let entry := encPair row encUnary
  have hrows := (encodedRightVertices_computableInPolyTime k).comp hw
  have hp := fst input entry
  have htest := (snd input entry).fst'.beq (hv.comp hp)
  have hfind := findWith htest id' ((zipIdx row).comp hrows)
  have hdefault := (const (encOut := row) []).prod ((length_list row).comp hrows)
  exact (optionGetDWithInput hfind hdefault).snd'

theorem encodedRightVertexIndex_at (k : ℕ) (w : List Bool)
    (i : Fin (encodedRightVertices k w).length) :
    encodedRightVertexIndex k w (encodedRightVertexAt k w i) = i.val := by
  let rows := encodedRightVertices k w
  rw [encodedRightVertexAt, List.getD_eq_getElem _ _ i.isLt]
  have hmem : (rows[i.val], i.val) ∈ rows.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  let test (r : List ℕ × ℕ) := r.1 == rows[i.val]
  have hf : ∃ p, rows.zipIdx.find? test = some p := by
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp [test]⟩)
  obtain ⟨⟨p, j⟩, hj⟩ := hf
  obtain ⟨hjl, hrow⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some hj)
  have heq : p = rows[i.val] := by
    simpa [test] using List.find?_some hj
  have hji : (⟨j, hjl⟩ : Fin rows.length) = i :=
    (encodedRightVertices_nodup k w).injective_get (hrow.symm.trans heq)
  change ((rows.zipIdx.find? test).getD ([], rows.length)).2 = _
  rw [hj]
  exact congrArg Fin.val hji

theorem encodedRightVertexAt_equiv (I : BundledThreeLin) (k : ℕ)
    (V : ↥(ThreeLin.varSets (Fin I.n) k)) :
    encodedRightVertexAt k I.encode (encodedRightVertexEquiv I k V) =
      (V.val.sort (· ≤ ·)).map Fin.val :=
  (encodedRightVertexNumbering I k).prop V

theorem encodedRightVertexIndex_sort (I : BundledThreeLin) (k : ℕ)
    (V : ↥(ThreeLin.varSets (Fin I.n) k)) :
    encodedRightVertexIndex k I.encode ((V.val.sort (· ≤ ·)).map Fin.val) =
      (encodedRightVertexEquiv I k V).val := by
  rw [← encodedRightVertexAt_equiv I k V, encodedRightVertexIndex_at]

/-- The integer factor for one restriction choice at `β = num / den`,
with the common denominator `3 * den`. -/
def restrictionFactor (num den digit : ℕ) : ℕ :=
  if digit == 0 then 3 * (den - num) else num

/-- Multiply the restriction factors before the uniform subspace weights are applied. -/
def restrictionNumerator (num den : ℕ) (digits : List ℕ) : ℕ :=
  (digits.map (restrictionFactor num den)).prod

theorem restrictionNumerator_computableInPolyTime (num den : ℕ) :
    ComputableInPolyTime (restrictionNumerator num den) (encList encUnary) encNat := by
  let input := encList encUnary
  have hdigit := snd input encUnary
  have hfactor := (unary_beq' hdigit (const 0)).ite'
    (const (encOut := encNat) (3 * (den - num))) (const num)
  exact binary_prod.comp (mapWithInput (id' (encIn := input)) hfactor)

theorem restrictionFactor_div (num den digit : ℕ) (hd : 0 < den) (hnum : num ≤ den) :
    (restrictionFactor num den digit : ℝ) / (3 * den) =
      if digit = 0 then 1 - (num : ℝ) / den else ((num : ℝ) / den) / 3 := by
  have hden : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  by_cases h : digit = 0
  · simp only [restrictionFactor, h, beq_self_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hnum]
    field_simp
  · have hb : (digit == 0) = false := by simpa
    simp only [restrictionFactor, hb, Bool.false_eq_true, ite_false, h]
    ring

theorem restrictionNumerator_div (num den : ℕ) (hd : 0 < den) (hnum : num ≤ den)
    (digits : List ℕ) :
    (restrictionNumerator num den digits : ℝ) / (3 * den) ^ digits.length =
      (digits.map fun digit =>
        if digit = 0 then 1 - (num : ℝ) / den else ((num : ℝ) / den) / 3).prod := by
  induction digits with
  | nil => simp [restrictionNumerator]
  | cons digit digits ih =>
    change ((restrictionFactor num den digit * restrictionNumerator num den digits : ℕ) : ℝ) /
      (3 * den) ^ (digits.length + 1) = _
    rw [Nat.cast_mul, pow_succ, mul_comm ((3 * den : ℝ) ^ digits.length), mul_div_mul_comm,
      restrictionFactor_div num den digit hd hnum, ih]
    rfl

open scoped BigOperators in
theorem restrictionNumerator_div_eq_weight (I : BundledThreeLin) (U : Finset (Fin I.m))
    (digits : Fin I.m → Fin 4) (num den : ℕ) (hd : 0 < den) (hnum : num ≤ den) :
    (restrictionNumerator num den ((U.sort (· ≤ ·)).map fun e => (digits e).val) : ℝ) /
        (3 * den) ^ U.card =
      ThreeLin.restrictionWeight I.inst ((num : ℝ) / den) U
        (fun e _ => restrictionChoice I e (digits e)) := by
  let weight (e : Fin I.m) :=
    ThreeLin.stepWeight I.inst ((num : ℝ) / den) e (restrictionChoice I e (digits e))
  have hweight (e : Fin I.m) :
      (if (digits e).val = 0 then 1 - (num : ℝ) / den else ((num : ℝ) / den) / 3) =
        weight e := by
    dsimp only [weight]
    by_cases h : (digits e).val = 0
    · simp [restrictionChoice, h]
    · have hc := restrictionChoice_valid I e (digits e)
      unfold restrictionChoice at hc ⊢
      simp only [h] at hc
      simp only [h, ite_false]
      exact (ite_eq_left (hc _ rfl)).symm
  rw [← Finset.length_sort (· ≤ ·), ← List.length_map (f := fun e => (digits e).val),
    restrictionNumerator_div num den hd hnum, List.map_map]
  simp only [Function.comp_def, hweight]
  change ((U.sort (· ≤ ·)).map weight).prod = ∏ e ∈ U.attach, weight e.val
  rw [Finset.prod_attach, ← List.prod_toFinset weight (U.sort_nodup (· ≤ ·)),
    U.sort_toFinset]

/-- List all choices of keeping an equation or choosing one of its three variables. -/
def restrictionDigits : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (restrictionDigits k).flatMap fun tail => [0 :: tail, 1 :: tail, 2 :: tail, 3 :: tail]

theorem mem_restrictionDigits (k : ℕ) (digits : List ℕ) :
    digits ∈ restrictionDigits k ↔ digits.length = k ∧ ∀ d ∈ digits, d < 4 := by
  induction k generalizing digits with
  | zero => cases digits <;> simp [restrictionDigits]
  | succ k ih =>
    cases digits with
    | nil => simp [restrictionDigits]
    | cons d ds =>
      have hd : d < 4 ↔ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      simp only [restrictionDigits, List.mem_flatMap, ih, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq, List.length_cons, Nat.succ.injEq, forall_eq_or_imp, hd]
      aesop

/-- For each restriction of the tuple, return its right endpoint and weight numerator. -/
def encodedRestrictionEndpoints (k num den : ℕ) (w : List Bool) (es : List ℕ) :
    List (ℕ × ℕ) :=
  (restrictionDigits k).map fun digits =>
    (encodedRightVertexIndex k w (encodedRestrictedVariables w es digits),
      restrictionNumerator num den digits)

theorem encodedRestrictionEndpoints_computableInPolyTime (k num den : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List ℕ => encodedRestrictionEndpoints k num den p.1 p.2)
      (encPair encBits (encList encUnary)) (encList (encPair encUnary encNat)) := by
  let tuple := encList encUnary
  let input := encPair encBits tuple
  let hp := fst input tuple
  have hw := (fst encBits tuple).comp hp
  have hes := (snd encBits tuple).comp hp
  have hd := snd input tuple
  have hvs := encodedRestrictedVariables_computableInPolyTime hw hes hd
  have hi := encodedRightVertexIndex_computableInPolyTime k hw hvs
  have hnum := (restrictionNumerator_computableInPolyTime num den).comp hd
  exact mapWithInput (const (encOut := encList tuple) (restrictionDigits k)) (hi.prod hnum)

theorem encodedRestrictionEndpoints_mem (I : BundledThreeLin) (k num den : ℕ)
    (U : Finset (Fin I.m)) (hU : U.card = k) (digits : Fin I.m → Fin 4) :
    ∃ V : ↥(ThreeLin.varSets (Fin I.n) k),
      V.val = ThreeLin.restrictVars I.inst U (fun e => restrictionChoice I e (digits e)) ∧
      ((encodedRightVertexEquiv I k V).val,
        restrictionNumerator num den ((U.sort (· ≤ ·)).map fun e => (digits e).val)) ∈
        encodedRestrictionEndpoints k num den I.encode ((U.sort (· ≤ ·)).map Fin.val) := by
  let c := fun e => restrictionChoice I e (digits e)
  let V : ↥(ThreeLin.varSets (Fin I.n) k) :=
    ⟨ThreeLin.restrictVars I.inst U c, ThreeLin.mem_varSets.mpr (hU ▸
      ThreeLin.card_restrictVars_le (inst := I.inst) U c)⟩
  refine ⟨V, rfl, List.mem_map.mpr ⟨(U.sort (· ≤ ·)).map (fun e => (digits e).val), ?_, ?_⟩⟩
  · apply (mem_restrictionDigits k _).mpr
    refine ⟨by simpa, ?_⟩
    intro d hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    exact (digits e).isLt
  · rw [encodedRestrictedVariables_encode]
    exact congrArg (fun index => (index, _)) (encodedRightVertexIndex_sort I k V)

end UniqueGames.DKKMS.TheoremB
